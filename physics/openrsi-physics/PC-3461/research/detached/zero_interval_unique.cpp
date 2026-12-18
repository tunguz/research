// Certify one radial count on the connected slab union. See zero_interval_unique.md.
// The unused standalone driver relies on the implicit return from main.
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#endif
#define main zero_interval_cover_main
#include "zero_interval.cpp"
#undef main
#if defined(__clang__)
#pragma clang diagnostic pop
#endif

namespace witness {
using namespace orderzero;

constexpr double gc=1./8, qc=3./4, left=2273./4096, right=2275./4096;
struct Sweep : Check {
    long leaves[6]{};
    int depth=0;
    void outside(double lo,double hi,int level=0){
        I w((lo+hi)*.5,(hi-lo)*.5);
        assert(w.x-w.r==lo && w.x+w.r==hi);
        int result=test({gc,qc,w});
        if(result==BOUND || result==ESCAPE || result==NODE || result==END){
            leaves[result]++;
            depth=max(depth,level);
            return;
        }
        // A tangent test does not exclude solutions. Subdivide in that case too.
        if(level>=24){
            std::fprintf(stderr,"Unresolved w in [%.17g, %.17g]\n",lo,hi);
            std::exit(1);
        }
        outside(lo,w.x,level+1);
        outside(w.x,hi,level+1);
    }
    std::vector<double> lengths;
    void secant(bool use_radial){
        radial=use_radial;
        std::puts(radial ? "radial" : "fixed K");
        I w((left+right)*.5,(right-left)*.5);
        assert(w.x-w.r==left && w.x+w.r==right);
        X x=initial<12>({gc,qc,w});
        for(int k=0;k<100;k++){
            I s[5],d[5];
            for(int j=0;j<5;j++){
                s[j]=I(x[j].x,x[j].yr);
                double yd=x[j].d;
                for(int i=4;i<9;i++)yd+=abs(x[j].v[i])*p.s[i];
                d[j]=I(x[j].v[3],wide(yd));
            }
            auto [G,A,r,u,v]=s;
            auto [dG,dA,dr,du,dv]=d;
            if(r.hi()<=-4){
                assert(int(lengths.size())==k);
                I b=-r,db=-dr,hh(-3.5,.5);
                assert((b*A).mag()<2 && (b*b*u).mag()<3);
                I dt=-2*db/(b*b*b);
                double Z=max(dG.mag(),max(((db*A+b*dA)/8).mag(),
                                         ((2*b*db*u+b*b*du)/20).mag()));
                I hdiff=12*(I(Z)+I(9)*dt.mag())+8*I((b*b).mag())*dt.mag();
                I test=db*v+b*dv-hh*du;
                I bound=hdiff*u.mag();
                std::printf("cut after %d steps b [%.12g,%.12g] |a| <= %.12g |d| <= %.12g\n",
                    k,b.lo(),b.hi(),(b*A).mag(),(b*b*u).mag());
                std::printf("derivative upper %.12g secant cost upper %.12g\n",
                    test.hi(),bound.hi());
                assert((test+bound).hi()<0);
                return;
            }
            if(radial)lengths.push_back(.32/(1+.6*abs(r.x)+.4*abs(A.x)+.4*G.x));
            double h=lengths.at(k);
            assert(h>0 && h<1);
            x=step(x,h);
        }
        std::exit(1);
    }
};
}

int main(){
    checkEnvironment();
    orderzero::radial=true;
    witness::Sweep job;
    job.outside(0,witness::left);
    job.outside(witness::right,1);
    job.outside(1,48);
    std::printf("g 1/8 q 3/4 bracket [2273,2275]/4096\n");
    std::printf("exclusions bounds %ld G %ld v %ld cap %ld max depth %d\n",
        job.leaves[1],job.leaves[2],job.leaves[3],job.leaves[4],job.depth);
    job.secant(true);
    job.secant(false);
    std::puts("PASS at most one order-zero match on this line");
    std::puts("PASS the radial and fixed-K derivatives have the same sign here");
    return 0;
}
