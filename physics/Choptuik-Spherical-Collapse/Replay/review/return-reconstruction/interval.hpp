// Closed signed intervals, one lattice spacing 2^-34. No floating point operations.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
using std::min;
using std::max;
using Int=int64_t;
using Wide=__int128;
constexpr Int unit=Int(1)<<34;
static_assert(std::endian::native==std::endian::little);
inline void ensure(bool ok,const char* why){
    if(!ok)throw std::runtime_error(why);
}
inline Int small(Wide v){
    constexpr Wide cap=Wide(1)<<62;
    ensure(-cap<v&&v<cap,"integer range");
    return Int(v);
}
inline Int lower(Wide n,Int d){
    ensure(d>0,"denominator");
    return small(n/d-Int(n%d<0));
}
inline Int upper(Wide n,Int d){return -lower(-n,d);}
struct Box {
    Int l,h;
    Box(Int a,Int b):l(a),h(b){ensure(l<=h,"empty interval");small(l);small(h);}
    Box(Int x=0):l(small(Wide(x)*unit)),h(l){}
    static Box exact(Int u){return {u,u};}
    static Box rat(Int p,Int q){return {lower(Wide(p)*unit,q),upper(Wide(p)*unit,q)};}
    Int size() const {return max(-l,h);}
    Box hull(Box r)const{return {min(l,r.l),max(h,r.h)};}
    Box meet(Box r)const{return {max(l,r.l),min(h,r.h)};}
    Box enlarge(Int r)const{ensure(r>=0,"negative radius");return {l-r,h+r};}
    Box mag()const{return {max(Int(0),max(l,-h)),size()};}
    Box operator-()const{return {-h,-l};}
    friend Box operator+(Box a,Box b){return {a.l+b.l,a.h+b.h};}
    friend Box operator-(Box a,Box b){return {a.l-b.h,a.h-b.l};}
    friend Box operator*(Box a,Box b){
        Wide v=Wide(a.l)*b.l,w=Wide(a.l)*b.h,x=Wide(a.h)*b.l,y=Wide(a.h)*b.h;
        return {lower(min(min(v,w),min(x,y)),unit),upper(max(max(v,w),max(x,y)),unit)};
    }
    friend Box operator*(Int k,Box a){
        return k<0?Box(small(Wide(k)*a.h),small(Wide(k)*a.l)):
                   Box(small(Wide(k)*a.l),small(Wide(k)*a.h));
    }
    friend Box operator/(Box a,Int n){return {lower(a.l,n),upper(a.h,n)};}
    friend Box operator/(Box a,Box b){
        ensure(b.l>0,"division through zero");
        return {lower(Wide(unit)*a.l,a.l>=0?b.h:b.l),upper(Wide(unit)*a.h,a.h>=0?b.l:b.h)};
    }
    Box sq() const {Box y=mag();return y*y;}
    Box cube()const{return sq()*(*this);}
};
// All square roots used in norm upper bounds are one sided.
inline Int ceil_root(Wide x){
    ensure(x>=0,"negative root");
    if(!x)return 0;
    uint64_t top=uint64_t(x>>64);
    int bits=top?64+std::bit_width(top):std::bit_width(uint64_t(x));
    Wide t=Wide(1)<<((bits+1)/2);
    for(;;){
        Wide n=(t+x/t)/2;
        if(n>=t)break;
        t=n;
    }
    ensure(t*t<=x&&x<(t+1)*(t+1),"integer root");
    return small(t+(t*t<x));
}
inline Box sqrt_hi(Box x){return Box::exact(ceil_root(Wide(unit)*x.h));}
inline Box exp_at(Int t){
    ensure(t>=-8*unit&&t<=8*unit,"exponent");
    Box u=Box::exact(t)/16, s=1;
    for(Int j=13;j>0;--j)s=1+u*s/j;
    // 2*(1/2)^14 / 14! < 2^-34
    s=s.enlarge(1);
    for(int i=0;i<4;i++)s=s.sq();
    ensure(s.l>0,"exponential sign");
    return s;
}
inline Box exp_box(Box x){return {exp_at(x.l).l,exp_at(x.h).h};}
inline Box step_log(Int j){
    // log((j+1)/j) = 2 atanh(1/(2j+1)), remainder < 2^-34.
    ensure(j>=1&&j<=8192,"log domain");
    Box z=Box::rat(1,2*j+1),v=z.sq(),p=0;
    for(Int k=21;k>=1;k-=2)p=Box::rat(1,k)+v*p;
    return 2*z*p+Box(0,1);
}
// An average on a growing interval, parameterized by *new* mass fraction.
inline Box mix(Box old,Box added,Box fraction){
    ensure(0<=fraction.l&&fraction.h<=unit,"mixing ratio");
    auto at=[&](Int k){
        Wide a=unit-k;
        return Box(lower(a*old.l+Wide(k)*added.l,unit),upper(a*old.h+Wide(k)*added.h,unit));
    };
    return at(fraction.l).hull(at(fraction.h));
}
inline Box portion(Box piece,Box rest){
    ensure(piece.l>0&&rest.l>=0,"mass sign");
    return {lower(Wide(piece.l)*unit,piece.l+rest.h),upper(Wide(piece.h)*unit,piece.h+rest.l)};
}
