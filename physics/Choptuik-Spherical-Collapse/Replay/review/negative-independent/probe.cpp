// Test adapter only. Little-endian binary64 stdin/stdout, no certificate IO.
#include "kernel.hpp"
#include <cstdio>
#include <string>

using namespace transport;
namespace {
double scalar(){
    double x;
    demand(std::fread(&x,sizeof x,1,stdin)==1 && std::isfinite(x),"input");
    return x;
}
I interval(){
    double lo=scalar(),hi=scalar();
    demand(lo<=hi,"unordered");
    return I::span(lo,hi);
}
void put(double x){
    demand(std::isfinite(x) && std::fwrite(&x,sizeof x,1,stdout)==1,"output");
}
void put(I x){demand(x.valid(),"invalid interval");put(x.low());put(x.top);}
void put(Upper x){put(x.z);put(x.m);}
}

int main(int argc,char** argv){
  try {
    demand(argc==3,"expected MODE COUNT");
    std::string mode(argv[1]);
    int n=std::stoi(argv[2]);
    demand(n>0 && n<=100000,"sample count");
    environment();
    if(mode=="arithmetic"){
        for(int i=0;i<n;i++){
            I x=interval(),y=interval(),z=interval();
            double c=scalar();
            put(x+y);put(x-y);put(x*y);put(x*c);put(x.sq());put(x/z);put(x.over(z.top));
            put(x.hull(y));put(x.part());put(x.mag());put(x.minabs());put(z.inv());
        }
    } else if(mode=="moment"){
        Moment<1> a;Moment<2> b;Moment<3> c;
        for(int i=0;i<n;i++){
            auto x=interval();
            put(a(i,x));put(b(i,x));put(c(i,x));
        }
    } else if(mode=="damp"){
        for(int i=0;i<n;i++){
            auto x=interval();
            put(attenuation(x));put(lift(x.top));
        }
    } else if(mode=="feet"){
        for(int j=0;j<n;j++){
            int size=int(scalar()),o=int(scalar()),i=int(scalar());
            I first=interval(),last=interval();
            auto [l,r]=feet(size,o,i,first,last);
            put(l);put(r);
        }
    } else if(mode=="jacobian"){
        demand(n<=64,"matrix size");
        std::vector<Cell> data(n);
        for(auto& c:data)c={interval(),interval(),interval(),interval(),interval(),
                           interval(),interval(),interval(),interval(),interval()};
        std::vector<Block> matrix(offset(n));
        jacobian(data,matrix.data());
        for(auto b:matrix){put(b.zz);put(b.zm);put(b.mz);put(b.mm);}
    } else if(mode=="column"){
        demand(n<=64,"matrix size");
        int o=n*4;
        Column c(n,o);
        I step=interval();
        std::vector<Block> matrix(offset(n));
        std::vector<Cover> spans(n);
        for(auto& b:matrix)b={scalar(),scalar(),scalar(),scalar()};
        for(auto& b:spans){
            b={int(scalar()),int(scalar())};
            demand(0<=b.lo && b.lo<=b.hi && b.hi<o,"origin index");
        }
        for(auto& a:c.initial)a={scalar(),scalar()};
        for(auto& f:c.forcing)f={scalar(),scalar()};
        int loops=0;
        auto maximum=c.bound(n,o,matrix,spans,step,attenuation(step),true,loops);
        put(loops);put(maximum);
        for(auto* vec:{&c.trial,&c.accepted,&c.terminal,&c.rates,&c.initial})
            for(auto x:*vec)put(x);
    } else if(mode=="constraint"){
        demand(n<=1024 && (n&(n-1))==0,"constraint mesh");
        double radius=scalar();
        Prices errors;
        for(auto& x:errors)x=scalar();
        std::vector<Proposal> data(n);
        for(auto& a:data)a={interval(),interval(),interval(),interval(),interval(),
                            interval(),interval()};
        Box box(n);
        box.reconstruct(data.data(),errors,radius);
        for(int i=0;i<n;i++){
            auto [l,k,r,u,N,g,b,d,J,Y]=box.cell[i];
            for(auto x:{l,k,r,u,N,g,b,d,J,Y})put(x);
            put(box.source[i]);
        }
    } else demand(false,"mode");
    demand(std::getc(stdin)==EOF && !std::ferror(stdin),"input length");
    flags();
    return 0;
  } catch(const std::exception& e) {
    std::fprintf(stderr,"%s\n",e.what());
    return 1;
  }
}
