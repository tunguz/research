#include "kernel.hpp"
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
using namespace transport;
using std::vector;
using std::string;

struct Numbers {
    std::ifstream stream;
    explicit Numbers(const string& file):stream(file,std::ios::binary){
        if(!stream) throw std::runtime_error("cannot open "+file);
    }
    void take(double* p,size_t count){
        demand(bool(stream.read(reinterpret_cast<char*>(p),count*sizeof(double))),"short input");
    }
    double num(){
        double x;take(&x,1);demand(x>=0&&std::isfinite(x),"bad price");return x;
    }
    void finish(){demand(stream.peek()==EOF && stream.eof()&&!stream.bad(),"extra bytes");}
};

struct Record {
    std::ofstream out;
    Record(string name):out(name,std::ios::binary){out.exceptions(std::ios::failbit|std::ios::badbit);}
    void put(double x){
        demand(std::isfinite(x),"nonfinite report");
        out.write(reinterpret_cast<char*>(&x),sizeof(x));
    }
    void put(I x){put(x.low());put(x.top);}
    void put(Upper x){put(x.z);put(x.m);}
    void close(){out.close();}
};

// An independent test is applied to the exact dyadic endpoints in Python.
inline void edge(I k,I q,I w){
    int knot[]={0,470,490,500,510,520};
    int floor[]={0,124,150,165,180},cap[]={202,178,169,162,155};
    demand(k.low()>=0 && k.top*1000<520 && q.mag()*1000<=340,"edge global cap");
    for(int j=0;j<5;j++)if(1000*k.top>=knot[j] && 1000*k.neg>=-knot[j+1]){
        demand((-1000)*q.minabs()<=-floor[j] && w.mag()*1000<=cap[j],"joint edge row");
    }
}

int main(int argc,char**argv){
    int slab=-1,sub=-1;
    try {
        demand(argc==8,"usage: integrate mode fields.bin plan.bin outstem slabs splits prefixStateOrDash");
        environment();
        string mode=argv[1],stem=argv[4],carry=argv[7];
        bool early=mode=="base",cut=mode=="cut",prefix=mode=="prefix",suffix=mode=="suffix";
        bool late=prefix||suffix,aux=mode=="zero"||mode=="first";
        demand(late||cut||early||aux||mode=="pred"||mode=="small","mode");
        int n=late?512:1024,o=4*n,nc=(cut||early)?3:(late||aux)?1:2;
        int count=std::stoi(argv[5]),splits=std::stoi(argv[6]);
        demand(count>0 && count<=320 && splits>0 && splits<=64 && (suffix==(carry!="-")),"grid");
        I step=I::point(suffix?4:prefix?1:2).over(500*splits);
        I damp=attenuation(step),time=I::point(1);
        Numbers fields(argv[2]),plan(argv[3]);
        Record trace(stem+".trace"),end(stem+".end");
        double fixed=plan.num();
        vector<Column> col(nc,Column(n,o));
        vector<double> weight;
        for(auto& c:col){
            weight.push_back(plan.num());
            for(auto& item:c.initial) item={plan.num(),plan.num()};
        }
        if(suffix){
            Numbers file(carry);
            double lo=file.num(),hi=file.num();
            time=I::span(lo,hi);
            for(auto& x:col[0].initial)x={file.num(),file.num()};
            file.finish();
        }
        vector<double> data(14*n);
        vector<Proposal> raw(n);
        vector<Block> matrix(offset(n));
        vector<Cover> cover(n);
        Box mid(n),box(n);
        for(slab=0;slab<count;slab++){
            Prices price;
            for(auto& x:price)x=plan.num();
            Pads extra;
            for(auto& x:extra)x=plan.num();
            double guard=fixed;
            if(late){
                guard=0x1p-33;
                for(auto u:col[0].initial) guard=max(guard,2*u.norm());
            }
            demand(guard>0&&guard<0.01,"invalid guard");
            mid.errors={};
            for(sub=0;sub<splits;sub++){
                fields.take(data.data(),data.size());
                for(int i=0;i<n;i++){
                    auto field=[&](int f){
                        int k=i*14+2*f;
                        I a=I::span(data[k],data[k+1]);
                        demand(a.valid(),"invalid proposal");
                        return a.halo(extra[f]);
                    };
                    raw[i]={field(0),field(1),field(2),field(3),field(4),field(5),field(6)};
                }
                // Jump from the previous closed face, once per slab.
                if(!sub){
                    for(int i=0;i<o;i++){
                        if(cut) col[1].initial[i].m+=price[10];
                        // A common log jump, dominated using the minimum on the whole face.
                        col[0].initial[i].m+=price[8];
                    }
                    double low=raw[0].l.low();
                    for(auto& a:raw)low=min(low,a.l.low());
                    demand(low>price[7],"log jump");
                    for(auto& v:col[0].initial)v.z+=price[7]/(-(price[7]-low));
                }
                mid.reconstruct(raw.data(),price,0);
                box.reconstruct(raw.data(),price,guard);
                col[0].forcing=mid.source;
                if(cut) std::fill(col[1].forcing.begin(),col[1].forcing.end(),Upper{0,price[9]});
                if(early) std::fill(col[2].forcing.begin(),col[2].forcing.end(),Upper{1,1});
                auto& outer=box.cell.back();
                I q=outer.r*outer.n,Q=outer.r*outer.u;
                I k=(outer.g/outer.b-I::point(1)).both(outer.r*outer.d/outer.b);
                edge(k,q,Q);
                double L=1e10,G=0,N=0,U=0,core=0,J=0;
                for(auto& a:box.cell){
                    L=min(L,a.l.low());G=max(G,a.g.top);N=max(N,a.n.mag());
                    U=max(U,a.u.mag());core=max(core,(a.r*a.u).mag());J=max(J,a.j.top);
                }
                demand(L>(late?0.05:0.21) && G<7 && N<(late?36.:13.) &&
                       U<(late?84.:30.),"regularity");
                I after=time.times_pos(damp);
                for(int i=0;i<n;i++)cover[i]=feet(n,o,i,time,after);
                jacobian(box.cell,matrix.data());
                int loops=0;
                for(int c=0;c<nc;c++){
                    col[c].bound(n,o,matrix,cover,step,damp,slab==count-1,loops);
                }
                double used=0;
                for(int i=0;i<n;i++){
                    Upper u;
                    for(int c=0;c<nc;c++) u=u+col[c].accepted[i]*weight[c];
                    used=max(used,u.norm());
                }
                if(!(used<guard)){
                    std::fprintf(stderr,"guard %a used %a\n",guard,used);
                    demand(false,"guard failed");
                }
                trace.put(guard);trace.put(used);trace.put(loops);
                trace.put(k);trace.put(q);trace.put(Q);
                trace.put(L);trace.put(G);trace.put(N);trace.put(U);trace.put(J);trace.put(core);
                trace.put(outer.r*after);
                if(aux){
                    mid.reconstruct(raw.data(),price,used);
                    for(double e:mid.errors) trace.put(e);
                }
                time=after;
                flags();
            }
        }
        fields.finish();plan.finish();
        for(auto& c:col){
            end.put(c.peak);
            for(auto x:c.terminal)end.put(x);
        }
        if(prefix){
            Record restart(stem+".state");
            restart.put(time);
            for(auto x:col.front().initial)restart.put(x);
            restart.close();
        }
        trace.close();end.close();
        flags();
    } catch(const std::exception& ex){
        std::fprintf(stderr,"slab %d substep %d: %s\n",slab,sub,ex.what());return 1;
    }
}
