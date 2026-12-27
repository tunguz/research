#pragma once
// All machine arithmetic in the comparison is rounded toward +infinity.
// An interval encodes the two inequalities x <= top and -x <= neg.
#include <algorithm>
#include <array>
#include <bit>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <vector>
#ifdef __FAST_MATH__
#error "no unsafe math"
#endif
#pragma STDC FENV_ACCESS ON

namespace transport {
using std::max;
using std::min;
using std::abs;
inline void demand(bool valid, const char* what){
    if (!valid) throw std::runtime_error(what);
}
inline void flags(){
    demand(std::fegetround()==FE_UPWARD &&
           !std::fetestexcept(FE_OVERFLOW|FE_DIVBYZERO|FE_INVALID),"arithmetic exception");
}
inline void environment(){
    static_assert(sizeof(double)==8 && std::numeric_limits<double>::is_iec559 &&
                  std::numeric_limits<double>::digits==53 && std::endian::native==std::endian::little);
    demand(!std::fesetround(FE_UPWARD),"round setting");
    volatile double p=1, s=0x1p-55, tiny=0x1p-1022, small=0x1p-1074;
    demand(p+s==0x1.0000000000001p0 && -p+s==-0x1.fffffffffffffp-1 &&
           p/10==0x1.999999999999ap-4 && (-p)/10==-0x1.9999999999999p-4 &&
           tiny*0.5==0x1p-1023 && small*p==0x1p-1074 &&
           small*0.5==0x1p-1074 && -small*0.5==0,"round self-test");
    std::feclearexcept(FE_ALL_EXCEPT);
}

struct I {
    double neg=0,top=0;
    static I span(double lo,double hi){ return {-lo,hi}; }
    static I point(double x){ return {-x,x}; }
    double low()const{return -neg;}
    double mag()const{return max(neg,top);}
    double minabs()const{return max(0.,-min(neg,top));}
    bool valid()const{return std::isfinite(neg)&&std::isfinite(top)&&-neg<=top;}
    I both(I b)const{
        I a{min(neg,b.neg),min(top,b.top)};
        demand(a.valid(),"empty intersection");return a;
    }
    I hull(I b)const{return {max(neg,b.neg),max(top,b.top)};}
    I part()const{return {max(0.,neg),max(0.,top)};}
    I halo(double e)const{return {neg+e,top+e};}
    I operator-()const{return {top,neg};}
    I operator+(I b)const{return {neg+b.neg,top+b.top};}
    I operator-(I b)const{return {neg+b.top,top+b.neg};}
    I operator*(double k)const{
        return k>=0 ? I{neg*k,top*k}:I{top*(-k),neg*(-k)};
    }
    // Multiply by an interval known to be nonnegative.
    I times_pos(I b)const{
        return {neg*(neg>0?b.top:-b.neg),top*(top>0?b.top:-b.neg)};
    }
    I operator*(I b)const{
        if (b.neg<=0) return times_pos(b);
        if (b.top<=0) return -times_pos(-b);
        return {max(top*b.neg,neg*b.top),max(neg*b.neg,top*b.top)};
    }
    I sq()const{
        double l=minabs(),h=mag();
        return {(-l)*l,h*h};
    }
    I over(double k)const{
        demand(k>0,"bad scalar denominator");
        return {neg/k,top/k};
    }
    I inv()const{
        demand(neg<0,"positive denominator needed");
        return {-1./top,1./(-neg)};
    }
    I operator/(I b)const{return times_pos(b.inv());}
};

inline double lift(double x){
    demand(0<=x && x<1,"exponential displacement");
    return x/(-(x-1));
}

// e^-x via an alternating series at x in [0,1/64], two consecutive partial sums.
inline I attenuation(I x){
    demand(x.low()>=0 && x.top<=1./64,"bad duration");
    I term=I::point(1),acc=term;
    for (int j=1;j<=8;j++){
        term=term.times_pos(x).over(j);
        acc=(j%2?acc-term:acc+term);
    }
    return acc.hull(acc-term.times_pos(x).over(9));
}

// Cellwise enclosure for int_0^1 u^(p-1) f(yu) du. Store the
// unnormalised integral. No interval division by a radial coordinate.
template<int p> struct Moment{
    I sum;
    I operator()(int i,I box){
        auto power=[](double x){return p==1?x:p==2?x*x:x*x*x;};
        double l=power(i),r=power(i+1);
        I left=i?sum.over(l):box.over(p);
        sum=sum+(box*(r-l)).over(p);
        return left.hull(sum.over(r));
    }
};
struct Upper {
    double z=0,m=0;
    Upper operator+(Upper b)const{return {z+b.z,m+b.m};}
    Upper operator*(double h)const{return {z*h,m*h};}
    Upper join(Upper b)const{return {max(z,b.z),max(m,b.m)};}
    double norm()const{return max(z,m);}
};
struct Block {
    double zz,zm,mz,mm;
    Upper apply(Upper b)const{
        return {zz*b.z+zm*b.m,mz*b.z+mm*b.m};
    }
};

struct Proposal { I l,m,w,k,n,g,d; };
using Prices=std::array<double,11>;
using Pads=std::array<double,8>;
struct Cell { I l,k,r,u,n,g,b,d,j,y; };
struct Box {
    int size;
    std::vector<Cell> cell;
    std::vector<Upper> source;
    Pads errors{};
    explicit Box(int n):size(n),cell(n),source(n){}

    void reconstruct(const Proposal* raw,const Prices& e,double radius){
        Moment<1> meanLG,meanW;
        Moment<2> nerr,lapse;
        Moment<3> derr,jval;
        double dr=lift(radius),c=raw[0].l.top;
        for (int i=0;i<size;i++){
            auto [l,m,w,k,n,g,d]=raw[i];
            demand(l.low()>0 && k.low()>0 && g.low()>0 && e[3]<1,"nominal domain");
            I x=I::span(double(i)/size,double(i+1)/size);
            double el=l.top*dr,ek=e[0]+(k.top+e[0])*dr;
            auto& a=cell[i];
            a.l=l.halo(el);
            a.k=k.halo(ek);
            demand(a.l.low()>0 && a.k.low()>0,"positivity of L and K");
            a.r=x*a.k;
            double ew=(e[1]+radius+w.mag()*el)/a.l.low();
            I W=w.halo(ew).both(m.halo(radius)/a.l);
            a.u=W/a.l;
            a.y=meanW(i,W)/a.k;
            double dk=(a.k.top+k.top)*ek;
            double dn=nerr(i,{0,a.k.top*ew+w.mag()*ek}).top;
            double en=(dn+e[2]+n.mag()*dk)/a.k.sq().low();
            a.n=n.halo(en);
            I ns=a.n.sq();
            double dn2=en*(a.n+n).mag();
            double dexp=2*x.top*x.top*lapse(i,{0,(a.k.top*el+l.top*ek)*ns.top+
                                                         k.top*l.top*dn2}).top;
            double eg=g.top*(lift(dexp)+e[3])/(-(e[3]-1));
            a.g=g.halo(eg);
            demand(a.g.low()>0,"lapse positivity");
            double prod=(dk*a.l.top+k.top*k.top*el)*a.g.top*ns.top+
                        k.top*k.top*l.top*(eg*ns.top+g.top*dn2);
            double ed=(2*x.top*derr(i,{0,prod}).top+d.mag()*dk+e[4])/a.k.sq().low();
            I sd=d.halo(ed);
            I numer=jval(i,a.k.sq()*a.l*a.g*ns)*2;
            a.j=numer/(a.k.sq()*a.k);
            a.d=sd.both(a.r*a.j);
            if(i) a.j=a.j.both(a.d/a.r);
            a.b=(meanLG(i,a.l*a.g)/a.k).both(a.g-a.r*a.d);
            demand(a.b.low()>0,"mean lapse positivity");
            if (radius==0){
                I pivot=(a.r*a.g*(ns+a.n*n+n.sq()))*2-a.d*3;
                double nn=n.mag();
                double ef=pivot.mag()*en+3*nn*ed+
                        2*x.top*nn*nn*nn*(a.g.top*ek+k.top*eg);
                source[i]={e[5]/l.low()+c*ed,e[6]+c*l.top*l.top*ef};
            }
            Pads local{el,radius,ew,ek,en,eg,ed,i?0:el};
            for(int j=0;j<8;j++) errors[j]=max(errors[j],local[j]);
        }
    }
};
}
