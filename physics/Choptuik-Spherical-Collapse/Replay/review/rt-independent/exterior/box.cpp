// Integer a-posteriori certificates for high-frequency RT inverse columns.
// The two floating components are arbitrary proposals for each local solve.
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <stdexcept>
#include <cstdlib>

namespace {
using i64 = std::int64_t;
using Z = __int128;
using std::max;
using std::min;

void ensure(bool test) { if(!test) throw std::runtime_error("RT exterior range"); }
constexpr int T=121, ND=100+T+1;
constexpr i64 unit=i64(1)<<32, mu=722873400;
constexpr i64 mirror_scale=i64(1)<<48;
struct XY {i64 x=0,y=0;};
Z ab(Z x){return x<0?-x:x;}
Z mag(XY z){return ab(z.x)+ab(z.y);}

i64 guess(double v){
    ensure(std::isfinite(v) && std::abs(v)<0x1p47);
    return static_cast<i64>(std::round(v));
}

XY trial(i64 x,i64 y,Z real,Z imag,int denom){
    // (real+i imag)/((x+i y)denom). Rounding is immaterial.
    const double X=x, Y=y;
    const double norm=(X*X+Y*Y)*denom;
    return { guess((real*X+imag*Y)/norm), guess((imag*X-real*Y)/norm) };
}

template<int H>
Z charge(int l,int r,int p,int q,int a,const i64* line,const i64* mirror){
    constexpr i64 W= H==2?25:5;
    constexpr i64 V= H==2?16:4;
    constexpr i64 C= W-V;
    int low=-min(p,T);
    int bottom=max(-p,low-H);
    i64 B=(l+r+2*a)*(unit/4);         // imaginary midpoint diagonal
    i64 A=(r-l)*(unit/4);             // variation bound
    i64 U=mu*(q-p)/2;                 // variation bound
    i64 minB=max({0,l+a,-r-a})*(unit/2);
    XY last[H]{}, old[H]{};
    int loss[H]{};
    Z norm=0, eps=0;
    for(int b=100;b>=bottom;--b){
        const int j=(100-b)%H;
        const XY v=last[j],s=old[j];
        const int k=p+b;
        ensure(k>=0);
        XY f{};
        int fee=0;
        if(b>=low){
            const auto idx=2*(b+T);
            f={line[idx],line[idx+1]};
            fee=2;                   // two floors
            if(p>0 && k+p<=100){
                int i=2*(k+p+T);
                auto reverse=[&](i64 value){
                    return static_cast<i64>(Z(value)*mirror[p]/mirror_scale);
                };
                f.x+=reverse(line[i]);
                f.y+=reverse(line[i+1]);
                fee+=6;
            }
        }
        i64 X=mu*(p+q+2*b+2)/2;
        i64 E=X+mu*(H-2);
        // R = W*f - V*s - V*(E - i B)*v, with the 32-bit denominator cleared.
        Z rx=(Z(W)*f.x-Z(V)*s.x)*unit - V*(Z(E)*v.x+Z(B)*v.y);
        Z ry=(Z(W)*f.y-Z(V)*s.y)*unit - V*(Z(E)*v.y-Z(B)*v.x);
        XY z=b<low?XY{}:trial(X,B,rx,ry,W);
        rx-=W*(Z(X)*z.x-Z(B)*z.y);
        ry-=W*(Z(X)*z.y+Z(B)*z.x);
        // Collect coefficients of the independent parameter displacements.
        Z drift=U*(ab(Z(W)*z.x+Z(V)*v.x)+ab(Z(W)*z.y+Z(V)*v.y))
              + A*(ab(Z(W)*z.x-Z(V)*v.x)+ab(Z(W)*z.y-Z(V)*v.y));
        Z check=ab(rx)+ab(ry)+drift+(W*fee+V*loss[j])*unit;
        i64 minX=mu*(k+1);
        i64 g=W*max({minX,minB,7*(minX+minB)/10});
        ensure(g>0);
        eps+=(check+g-1)/g;
        norm+=mag(z)*(p==0&&k>0?2:1);
        last[j]=z;
        old[j]=f;
        loss[j]=fee;
    }
    // Apply a single Neumann bound on the whole line in weighted Euclidean sum,
    // then convert to the real two-coordinate sum. Return in units 1/18.
    auto bound=18*norm + (p==0?2:1)*(27*W/C)*eps;
    ensure(bound>=0 && bound<(Z(1)<<67));
    return bound;
}
}

// Each line is one nonempty (row, signed frequency displacement) pair.
extern "C" std::int64_t box(int l,int r,int p,int q,int target,int count,
              const i64* table,const i64* meta,const i64* mirror,const i64* tf){
    try {
        ensure(0<=l && l<=r && r<1600 && 0<=p && p<=q && q<4800);
        ensure(!((r-l)&1) && !((q-p)&1) && (p>T+1 || p==q));
        ensure(1<=target && target<=60 && 0<count && count<=324);
        Z cost=0;
        for(int i=0;i<count;++i){
            auto tag=meta+3*i;
            ensure(1<=tag[0] && tag[0]<=2 && -40<=tag[1] && tag[1]<=40 &&
                   1<=tag[2] && tag[2]<=60);
            int a=tag[1];
            auto line=table+2*ND*i;
            Z sum=tag[0]==2?charge<2>(l,r,p,q,a,line,mirror):charge<1>(l,r,p,q,a,line,mirror);
            cost+=sum*tag[2]*tf[40+std::abs(l+a)-l];
        }
        // source at 2^39 and temporal weight at 2^30, output at 2^36
        Z d=Z(18)*target*(Z(1)<<33);
        auto z=(cost+d-1)/d;
        ensure(z>=0 && z<(Z(1)<<62));
        return static_cast<i64>(z);
    } catch(const std::exception& e){
        std::fprintf(stderr,"%s\n",e.what());
        return -1;
    }
}
