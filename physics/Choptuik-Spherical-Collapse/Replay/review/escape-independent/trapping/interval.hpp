// Directed interval arithmetic. Call prepare before evaluating any bound.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#pragma STDC FENV_ACCESS ON
using namespace std;

inline void check(bool ok, const char* why) {
    if(!ok) throw runtime_error(why);
}
inline void prepare(){
    static_assert(numeric_limits<double>::is_iec559);
    check(fesetround(FE_UPWARD)==0 && fegetround()==FE_UPWARD,"rounding mode");
    volatile double tiny=0x1p-1074, u=1., z=0x1p-54;
    check(tiny*2==0x1p-1073 && tiny/2==tiny && (-tiny)/2==0 &&
          u+z>1 && -u-z==-1,"floating-point environment");
    feclearexcept(FE_ALL_EXCEPT);
}
inline void finish(){
    check(fegetround()==FE_UPWARD &&
          !fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW),"arithmetic exception");
    check(fesetround(FE_TONEAREST)==0,"restore rounding");
}
struct I {
    double l,h;
    I()=default;
    I(double a):l(a),h(a){}
    I(double a,double b):l(a),h(b){}
    bool valid() const{return isfinite(l)&&isfinite(h)&&l<=h;}
    double mag() const{return max(-l,h);}
    I hull(I y)const{return I(min(l,y.l),max(h,y.h));}
    I cross(I y)const{
        I z(max(l,y.l),min(h,y.h));
        check(z.valid(),"empty intersection");
        return z;
    }
    I grow(double r)const{return I(-(-l+r),h+r);}
    bool inside(I y)const{return y.l<l && h<y.h;}
};
inline I operator-(I a){return {-a.h,-a.l};}
inline I operator+(I a,I b){return {-(-a.l-b.l),a.h+b.h};}
inline I operator-(I a,I b){return {-(-a.l+b.h),a.h-b.l};}
inline I operator*(I a,I b){
    if(a.l>=0){
        if(b.l>=0) return {-(-a.l*b.l),a.h*b.h};
        if(b.h<=0) return {-(-a.h*b.l),a.l*b.h};
        return {-(-a.h*b.l),a.h*b.h};
    }
    if(a.h<=0){
        if(b.l>=0) return {-(-a.l*b.h),a.h*b.l};
        if(b.h<=0) return {-(-a.h*b.h),a.l*b.l};
        return {-(-a.l*b.h),a.l*b.l};
    }
    if(b.l>=0) return {-(-a.l*b.h),a.h*b.h};
    if(b.h<=0) return {-(-a.h*b.l),a.l*b.l};
    return {-max(-a.l*b.h,-a.h*b.l),max(a.l*b.l,a.h*b.h)};
}
inline I sq(I a){return a.l>=0||a.h<=0 ? a*a : I(0,a.mag()*a.mag());}
inline I inv(I a){
    check(a.l>0,"division by nonpositive interval");
    return {-(-1./a.h),1./a.l};
}
inline I operator/(I a,I b){return a*inv(b);}
inline I rat(int n,int d){return {-(-double(n)/d),double(n)/d};}
inline I inside_unit(I a){return a.cross(I(0,1));}
inline I pos_exp(I x){
    // x is nonnegative and at most 8, Taylor through 8 on [0,1/16].
    I y=x*I(1./128);
    I v=(I(1)*y+8)*y+56;
    v=(v*y+336)*y+1680;
    v=(v*y+6720)*y+20160;
    v=(v*y+40320)*y+40320;
    v=v/I(40320)+I(0,0x1p-53);
    for(int i=0;i<7;i++)v=sq(v);
    return v;
}
inline I exponential(I x){
    check(x.mag()<=8,"exponential range");
    if(x.l>=0) return pos_exp(x);
    if(x.h<=0) return inv(pos_exp(-x));
    return {inv(pos_exp(-x.l)).l,pos_exp(x.h).h};
}
inline I logarithm(I x){
    check(x.l>0,"logarithm domain");
    // libm only proposes endpoints. Monotonicity and exp verify both.
    double a=log(x.l)-1e-10,b=log(x.h)+1e-10;
    check(exponential(a).h<x.l && exponential(b).l>x.h,"logarithm test");
    return {a,b};
}
