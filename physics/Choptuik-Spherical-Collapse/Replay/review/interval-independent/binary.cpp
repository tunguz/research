// Arithmetic adapter only. Compile once per header to avoid shared operators.
// Requests are five 64-bit words (opcode, left pair, right pair).
// Results are three words (status, lower bits, upper bits).
#include <algorithm>
#include <bit>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <stdexcept>
#include "subject.hpp"
#pragma STDC FENV_ACCESS ON

using U = std::uint64_t;
using S = std::int64_t;
static_assert(sizeof(double)==8 && std::numeric_limits<double>::digits==53);
static_assert(std::numeric_limits<double>::is_iec559 && std::endian::native==std::endian::little);

#if TARGET == 1 // escape-independent
static I box(double a,double b) {return I(a,b);}
static double low(I x){return x.l;}
static double high(I x){return x.h;}
static void enter(){prepare();}
static void leave(){finish();}
#elif TARGET == 2 // trapping-independent
static I box(double a,double b) {return I(a,b);}
static double low(I x){return x.lo;}
static double high(I x){return x.hi;}
static void enter(){start_rounding();}
static void leave(){check_rounding();}
#elif TARGET == 3 // negative-independent
using transport::I;
static I box(double a,double b) {return I::span(a,b);}
static double low(I x){return x.low();}
static double high(I x){return x.top;}
static void enter(){transport::environment();}
static void leave(){transport::flags();}
#elif TARGET == 4 // original, compiled as a positive or negative control
static I box(double a,double b){return I{-a,b};}
static double low(I x){return -x.n;}
static double high(I x){return x.p;}
static void enter(){
    if(std::fesetround(FE_UPWARD)||std::feclearexcept(FE_ALL_EXCEPT))
        throw std::runtime_error("legacy environment");
}
static void leave(){
    if(std::fegetround()!=FE_UPWARD || std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW))
        throw std::runtime_error("legacy flags");
}
#else
#error Specify TARGET
#endif
static I point(double x){return box(x,x);}
static I eval(U op,I x,I y,S n,S d){
    (void)n; (void)d;
    switch(op) {
    case 1: return x*y;
    case 2: return x+y;
    case 3: return x-y;
    case 4: return -x;
#if TARGET != 3
    case 5: return low(y)*x;
#endif
#if TARGET != 4
    case 6: return x*low(y);
    case 7: return x/y;
#endif
#if TARGET == 1
    case 8: return inv(x);
    case 9: return sq(x);
    case 10: return x.cross(y);
    case 11: return x.hull(y);
    case 12: return x.grow(low(y));
    case 13: return point(x.mag());
    case 14: return exponential(x);
    case 15: return logarithm(x);
    case 16: return rat(int(n),int(d));
    case 17: return inside_unit(x);
    case 18: return point(x.inside(y));
    case 19: return point(x.valid());
    case 20: return rat(-1,10);
    case 21: return rat(1,10);
#elif TARGET == 2
    case 8: return recip(x);
    case 9: return sq(x);
    case 10: return meet(x,y);
    case 11: return hull(x,y);
    case 12: return widen(x,low(y));
    case 13: return point(mag(x));
    case 14: return expi(x);
    case 15: return logi(x);
    case 16: return rat(n,d);
    case 19: return point(valid(x));
    case 20: return rat(-1,10);
    case 21: return rat(1,10);
#elif TARGET == 3
    case 8: return x.inv();
    case 9: return x.sq();
    case 10: return x.both(y);
    case 11: return x.hull(y);
    case 12: return x.halo(low(y));
    case 13: return point(x.mag());
    case 19: return point(x.valid());
    case 22: return x.times_pos(y);
    case 23: return x.over(low(y));
    case 24: return x.part();
    case 25: return point(x.minabs());
    case 26: return transport::attenuation(x);
    case 27: return point(transport::lift(low(x)));
    case 29: case 30: case 31: {
        int i=int(low(y));
        I prev=point(i ? i%7-3 : 0);
        if(op==29) return transport::Moment<1>{prev}(i,x);
        if(op==30) return transport::Moment<2>{prev}(i,x);
        return transport::Moment<3>{prev}(i,x);
    }
    case 32: case 33: case 34: case 35: {
        transport::Upper a{low(x),high(x)},b{low(y),high(y)};
        transport::Block m{low(y),high(y),high(y),low(y)};
        if(op==35) return point(a.join(b).norm());
        auto u=op==32?a+b:op==33?a*low(y):m.apply(a);
        return box(u.z,u.m); // two independent upper bounds
    }
#elif TARGET == 4
    case 8: return x.inv();
    case 11: return x.hull(y);
    case 14: return lapse(x);
    case 18: return point(y.contains(x));
    case 24: return x.partial();
    case 28: return point(box(-3.5,-2.5).contains(-2.*x));
#endif
    default: std::abort();
    }
}
int main(){
    constexpr int bad=FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW;
    U in[5],out[3];
    enter();
    if(std::fegetround()!=FE_UPWARD) return 2;
    while(std::fread(in,sizeof(U),5,stdin)==5){
        auto arg=[](U a){return std::bit_cast<double>(a);};
        std::feclearexcept(FE_ALL_EXCEPT);
        U code=0;
        I z=point(0);
        try {
            if(in[0]>=90) {
                if(in[0]==90) std::fesetround(FE_TONEAREST);
                if(in[0]==91) std::feraiseexcept(FE_INVALID);
                if(in[0]==92) std::feraiseexcept(FE_DIVBYZERO);
                if(in[0]==93) std::feraiseexcept(FE_OVERFLOW);
                if(in[0]==94) std::feraiseexcept(FE_UNDERFLOW|FE_INEXACT);
                leave();
            } else if(in[0]==16) {
                z=eval(16,point(0),point(0),std::bit_cast<S>(in[1]),std::bit_cast<S>(in[2]));
            } else {
                z=eval(in[0],box(arg(in[1]),arg(in[2])),box(arg(in[3]),arg(in[4])),0,0);
            }
            if(in[0]<90 && std::fetestexcept(bad)){
                // Must also be rejected by the production exit guard.
                try {leave(); return 3;}
                catch(const std::runtime_error&){code=2;}
            }
        } catch(const std::runtime_error&) {code=1;}
        if(in[0]>=90) enter();
        if(std::fegetround()!=FE_UPWARD) return 4;
        out[0]=code;
        out[1]=std::bit_cast<U>(low(z));
        out[2]=std::bit_cast<U>(high(z));
        if(std::fwrite(out,sizeof(U),3,stdout)!=3) return 5;
    }
    std::feclearexcept(FE_ALL_EXCEPT);
    leave();
#if TARGET == 1
    if(std::fegetround()!=FE_TONEAREST) return 6;
#endif
    return (std::ferror(stdin)||std::fflush(stdout))?7:0;
}
