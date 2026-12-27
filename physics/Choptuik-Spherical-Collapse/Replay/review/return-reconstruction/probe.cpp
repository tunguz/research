// Independent control entry points for the interval and jet tests.
#include "bounds.hpp"
#include <iostream>

static void emit(Box x){std::cout<<x.l<<" "<<x.h<<" ";}
int main(int argc, char **argv) {
    if(argc==1){
        Int a,b,c,d,k;
        while(std::cin>>a>>b>>c>>d>>k){
            Box x(a,b),y(c,d);
            emit(x*y);emit(k*x);emit(x.sq());emit(x+y);emit(x-y);
            if(c>0)emit(x/y);
            std::cout<<'\n';
        }
        return 0;
    }
    if(std::string(argv[1])=="analytic"){
        for(int j=1;j<=8192;++j){
            emit(step_log(j));
            emit(exp_at((j-4096)*unit/512));
            auto argument=Wide(j)*unit*unit-1;
            std::cout<<ceil_root(argument)<<" "<<ceil_root(argument+1)<<"\n";
        }
        return 0;
    }
    Spectrum s(argv[1]);
    for(int i:{0,s.nt/2,s.nt}){
        const auto cone=s.slice(i).back();
        for(auto x:cone)std::cout<<x<<" ";
        std::cout<<'\n';
    }
    // Synthetic zero optical field, then n=1/(4(2-y)), with exact z jets
    // for q2=0 and q4=-1/4 and with l=log(2), invsqrt=1.
    s.nu=1;
    s.l=s.lg;
    s.invsqrt=1;
    s.clock.assign(s.nt+1,1);
    s.loss.fill(0);
    vector<Spectrum::Node> nodes(s.nr+1);
    Geometry flat(s,0,nodes,nodes);
    for(auto u:flat.cells)for(Box v:{u.n,u.m,u.w,u.p,u.w2,u.w3})
        ensure(v.l==0&&v.h==0,"zero ray");
    auto table=Measure(flat).compute();
    ensure(table.h[1]<unit/1000&&table.h[13]<unit/1000,"flat geometry");
    for(auto& node:nodes)node[5]=-unit/4;
    Geometry curve(s,0,nodes,nodes);
    for(auto u:curve.cells){
        for(Box v:{u.y,u.yz,u.n,u.m,u.w,u.p,u.w2,u.w3})emit(v);
        std::cout<<'\n';
    }
}
