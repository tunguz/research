#pragma once
// Closed binary64 intervals. Enter round-up mode in every worker before using.
#include <algorithm>
#include <array>
#include <cmath>
#include <cfenv>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <type_traits>
#ifdef __FAST_MATH__
#error fast math invalidates interval arithmetic
#endif
#pragma STDC FENV_ACCESS ON

inline void check(bool cond, const char *why) {
    if (!cond) throw std::runtime_error(why);
}

struct I {
    double lo,hi;
    constexpr I(double a=0):lo(a),hi(a){}
    constexpr I(double a,double b):lo(a),hi(b){}
};
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8 &&
              std::numeric_limits<double>::digits==53 && sizeof(I)==16 &&
              std::is_trivially_copyable_v<I>);
inline bool valid(I x) {return x.lo<=x.hi && std::isfinite(x.lo) && std::isfinite(x.hi);}
inline double mag(I x) {return std::max(-x.lo,x.hi);}
inline I hull(I x,I y) {return I(std::min(x.lo,y.lo),std::max(x.hi,y.hi));}
inline I meet(I x,I y) {
    I z(std::max(x.lo,y.lo),std::min(x.hi,y.hi));
    check(valid(z),"disjoint bounds");
    return z;
}
inline I operator-(I x) {return I(-x.hi,-x.lo);}
inline I operator+(I x,I y) {return I(-(-x.lo-y.lo),x.hi+y.hi);}
inline I operator-(I x,I y) {return I(-(y.hi-x.lo),x.hi-y.lo);}
inline I widen(I x,double d) {return x+I(-d,d);}
inline I operator*(I x,I y) {
    // Compute sup(x*y) and sup((-x)*y) independently.
    const double a=x.lo*y.lo,b=x.lo*y.hi,c=x.hi*y.lo,d=x.hi*y.hi;
    const double A=(-x.lo)*y.lo,B=(-x.lo)*y.hi,C=(-x.hi)*y.lo,D=(-x.hi)*y.hi;
    return I(-std::max(std::max(A,B),std::max(C,D)),
              std::max(std::max(a,b),std::max(c,d)));
}
inline I operator*(double a,I b) {
    if(a>=0) return I(-((-a)*b.lo),a*b.hi);
    return I(-((-a)*b.hi),a*b.lo);
}
inline I operator*(I a,double b){return b*a;}
inline I sq(I a) {
    double far=mag(a),near=std::max(0.,std::max(a.lo,-a.hi));
    return I(-((-near)*near),far*far);
}
inline I recip(I x) {
    check(x.lo>0 || x.hi<0,"zero in denominator");
    return I(-(-1./x.hi),1./x.lo);
}
inline I operator/(I x,I y) {return x*recip(y);}
inline I rat(int64_t a,int64_t b) {
    constexpr int64_t n=INT64_C(1)<<53;
    check(a>=-n && a<=n && b>0 && b<=n,"integer outside exact conversion domain");
    return I(-(-double(a)/double(b)),double(a)/double(b));
}
inline void start_rounding(){
    check(std::fesetround(FE_UPWARD)==0 && std::fegetround()==FE_UPWARD,"rounding unavailable");
    volatile double one=1, h=0x1p-55, tiny=0x1p-1022, half=.5;
    check(one+h==0x1.0000000000001p0 && one-h==1 && tiny*half==0x1p-1023 &&
          (tiny*half)*2==tiny && rat(1,10).lo==0x1.9999999999999p-4 &&
          rat(1,10).hi==0x1.999999999999ap-4,"binary64 rounding environment");
    std::feclearexcept(FE_ALL_EXCEPT);
}
inline void check_rounding(){
    check(std::fegetround()==FE_UPWARD &&
          !std::fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO),"unsafe FP status");
}

namespace functions4 {
// Exponential at mesh knots by a positive Taylor sum at 1/256.
// For 0<=r<1/256, degrees 0..5 suffice on each cell, with a
// remainder at most 2*(1/256)^6/720 < 2^-56.
struct ExpGrid {
    std::array<I,2561> a;
    I c2,c3,c4,c5;
    ExpGrid():c2(0.5),c3(rat(1,6)),c4(rat(1,24)),c5(rat(1,120)){
        I step=1;
        for(int n=12;n>0;--n) step=1+rat(1,256*n)*step;
        step.hi+=0x1p-104; // starting with term 13, sum <= 2*2^-104 / 13!
        a[0]=1;
        for(int i=1;i<=2560;++i) a[i]=a[i-1]*step;
    }
    I pos(double x) const {
        int i=int(x*256);
        double r=x-i*0x1p-8; // exact by Sterbenz, or i=0
        I t=c2+r*(c3+r*(c4+r*c5));
        return a[i]*(I(1,1)+r*(1+r*t)+I(0,0x1p-56));
    }
    I point(double x) const {return x>=0?pos(x):recip(pos(-x));}
};
inline const ExpGrid& grid(){static const ExpGrid g;return g;}
inline I logpoint(double x) {
    // Binary scaling to 1<=y<2, use 2*atanh((y-1)/(y+1)).
    auto unit=[](double y){
        I u=(I(y)-1)/(I(y)+1),w=sq(u),p(0);
        for(int j=24;j>=0;--j) p=rat(2,2*j+1)+w*p;
        return u*p+I(0,0x1p-80); // 2*(1/3)^51 / (51*(1-1/9))
    };
    int k=0;
    while(x>=2){++k;x*=.5;}
    while(x<1){--k;x*=2;}
    return unit(x)+k*unit(2);
}
}
inline I expi(I x) {
    check(x.lo>=-10 && x.hi<=10 && x.lo<=x.hi,"exp range");
    auto &g=functions4::grid();
    return I(g.point(x.lo).lo,g.point(x.hi).hi);
}
inline I logi(I x) {
    check(x.lo>=0x1p-20 && x.hi<=0x1p20 && x.lo<=x.hi,"log range");
    return I(functions4::logpoint(x.lo).lo,functions4::logpoint(x.hi).hi);
}
