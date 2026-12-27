// One signed restart to a complete terminal slab, with variable speed.
// The interval constraints and fixed-label differential are general lemmas
// implemented in the previous independent comparison, reused as primitives.
#include "../negative-independent/kernel.hpp"
#include <fstream>
#include <iostream>
#include <string>
using namespace transport;
using std::vector;
using std::string;

struct Read {
    std::ifstream file;
    Read(string path):file(path,std::ios::binary){demand(file.is_open(),"input missing");}
    void take(double* data,size_t n){
        demand(bool(file.read(reinterpret_cast<char*>(data),n*sizeof(double))),"short file");
        for(size_t i=0;i<n;i++)demand(std::isfinite(data[i]),"nonfinite input");
    }
    double nonnegative(){
        double a;take(&a,1);
        demand(a>=0,"negative input");return a;
    }
    void done(){demand(file.peek()==EOF && file.eof()&&!file.bad(),"unconsumed bytes");}
};

struct Write {
    std::ofstream file;
    Write(string path):file(path,std::ios::binary){file.exceptions(std::ios::badbit|std::ios::failbit);}
    void put(double a){
        demand(std::isfinite(a),"invalid trace");
        file.write(reinterpret_cast<char*>(&a),sizeof(a));
    }
    void put(Upper v){put(v.z);put(v.m);}
};

// Keep a single error value per closed origin interval. The right-end
// estimate is committed only after simultaneous inclusion AND guard checks.
struct Evolution {
    int n,o;
    vector<Upper> state,price,old,proposal,next;
    vector<Cover> bins;
    vector<Block> mat;
    vector<Proposal> field;
    Box nominal,domain;
    I clock;
    Evolution(int cells):n(cells),o(4*n),state(o),price(o),old(n),proposal(n),next(n),
        bins(n),mat(offset(n)),field(n),nominal(n),domain(n),clock(I::point(1)){}
    Upper maximum(int i,const vector<Upper>& v){
        auto [lo,hi]=bins[i];
        Upper a{};
        for(int j=lo;j<=hi;j++)a=a.join(v[j]);
        return a;
    }
    // The candidate includes the source on the whole time strip without damping.
    Upper test(double dt,int& passes){
        for(int i=0;i<n;i++)proposal[i]=(old[i]+nominal.source[i]*dt)*1.015625;
        for(int r=1;r<=100;r++){
            std::fill(price.begin(),price.end(),Upper{});
            for(int i=0;i<n;i++){
                Upper charge=nominal.source[i];
                auto ptr=mat.data()+offset(i);
                for(int j=0;j<=i;j++)charge=charge+ptr[j].apply(proposal[j]);
                auto [a,b]=bins[i];
                for(int j=a;j<=b;j++)price[j]=price[j].join(charge);
            }
            Upper u{};
            bool all=true;
            for(int i=0;i<n;i++){
                auto a=maximum(i,price)*dt;
                next[i]=old[i]+a;
                if(next[i].z>proposal[i].z||next[i].m>proposal[i].m){
                    all=false;
                    proposal[i]=proposal[i].join((next[i]+a*0.03125)*0x1.00001p0);
                }
                u=u.join(next[i]);
            }
            if(all){
                flags(); passes=r;
                demand(std::isfinite(u.z)&&std::isfinite(u.m),"divergent iteration");
                return u;
            }
        }
        throw std::runtime_error("no upper solution");
    }
    void strip(I dt,const Prices& e,bool first,Write& trace){
        I damp=attenuation(dt);
        I after=clock.times_pos(damp);
        demand(0<after.low() && after.valid() && after.top<=1,"clock");
        double floor=1e8;
        for(auto& a:field)floor=min(floor,a.l.low());
        if(first){
            demand(floor>e[7],"log jump");
            Upper jump{e[7]/(-(e[7]-floor)),e[8]};
            for(auto& v:state)v=v+jump;
        }
        nominal.reconstruct(field.data(),e,0);
        double scale=0;
        for(int i=0;i<n;i++){
            bins[i]=feet(n,o,i,clock,after);
            old[i]=maximum(i,state);
            scale=max(scale,(old[i]+nominal.source[i]*dt.top).norm());
        }
        double guard=max(0x1p-45,scale*1.25);
        Upper accepted{};
        int passes=0,attempt=0;
        for(;;){
            demand(++attempt<=12 && guard<.01,"large enclosure");
            domain.reconstruct(field.data(),e,guard);
            jacobian(domain.cell,mat.data());
            accepted=test(dt.top,passes);
            if(accepted.norm()<guard)break;
            guard=accepted.norm()*1.25;
        }
        // This sharper domain is used only for regularity checks.
        nominal.reconstruct(field.data(),e,accepted.norm());
        double density=1e8,U=0,N=0,G=0;
        for(auto& a:nominal.cell){
            density=min(density,a.l.low()); U=max(U,a.u.mag());
            N=max(N,a.n.mag()); G=max(G,a.g.top);
        }
        for(int j=0;j<o;j++){
            state[j]={state[j].z+dt.top*price[j].z,
                      state[j].m*damp.top+(1+damp.neg)*price[j].m};
        }
        flags();
        trace.put(guard);trace.put(accepted);trace.put(density);trace.put(U);
        trace.put(N);trace.put(G);trace.put(passes);trace.put(attempt);
        trace.put(after.low());trace.put(after.top);
        clock=after;
    }
};

int main(int argc,char** argv){
    int slab=-1,k=-1;
    try{
        demand(argc==7,"plan fields output input n slabs");
        environment();
        Read in(argv[1]),raw(argv[2]);
        string tag=argv[3],start=argv[4];
        int n=std::stoi(argv[5]),count=std::stoi(argv[6]);
        demand(n>=512&&n<=4096&&std::has_single_bit(unsigned(n))&&count>0&&count<=256,"mesh");
        Evolution sweep(n);
        I beta=I::span(0,0);
        double low=in.nonnegative(),high=in.nonnegative();
        beta=I::span(low,high);
        demand(beta.valid() && low>0 && high<4,"speed range");
        if(start=="-"){
            demand(count==240 && low==1 && high==1,"prefix clock");
            for(auto& a:sweep.state)a.m=in.nonnegative();
        }else{
            Read previous(start);
            double a=previous.nonnegative(),b=previous.nonnegative();
            sweep.clock=I::span(a,b);
            demand(a>.6 && b<.63 && a<=b,"prefix clock missing");
            for(auto& x:sweep.state){
                x.z=previous.nonnegative(); x.m=previous.nonnegative();
            }
            previous.done();
        }
        Write trace(tag+".trace");
        vector<double> data(14*n);
        for(slab=0;slab<count;slab++){
            double s=in.nonnegative();
            demand(s>=2&&s<=64 && int(s)==s,"substeps");
            I dt=beta.over(500*s);
            Prices e{};
            for(int j=0;j<9;j++)e[j]=in.nonnegative();
            for(k=0;k<int(s);k++){
                raw.take(data.data(),data.size());
                for(int i=0;i<n;i++){
                    auto value=[&](int f){
                        int pos=i*14+2*f;
                        I x=I::span(data[pos],data[pos+1]);
                        demand(x.valid(),"invalid range");
                        return x;
                    };
                    sweep.field[i]={value(0),value(1),value(2),value(3),value(4),value(5),value(6)};
                }
                sweep.strip(dt,e,k==0,trace);
            }
        }
        in.done();raw.done();trace.file.close();
        Write end(tag+".end");
        end.put(sweep.clock.low());end.put(sweep.clock.top);
        for(auto& u:sweep.state)end.put(u);
        end.file.close();
        flags();return 0;
    }catch(const std::exception& e){
        std::cerr<<"failed at "<<slab<<" substep "<<k<<" : "<<e.what()<<std::endl;return 1;
    }
}
