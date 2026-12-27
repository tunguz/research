#pragma once
#include "range.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cmath>
#include <utility>
#include <vector>

// Convert the independent terminal Chebyshev data to an areal field enclosure.
// All spatial averages in this file are in the original label, before changing
// variables to the physical bins. No derivative of an unknown defect is taken.
struct Restart {
    std::vector<I> core_w, core_n, outer_n;
};

namespace label_chart {
using std::vector;
constexpr int modes = 193, blocks = 128;
using Modes = std::array<I,modes>;

struct Table {
    std::array<Modes,blocks> cosines;
    Table() {
        for (int i=0;i<blocks;++i) {
            Modes& t=cosines[i];
            t[0]=1; t[1]=rat(2*i+1-blocks,blocks);
            for (int k=2;k<modes;++k) {
                int j=k/2;
                t[k]=2*t[j]*t[k-j]-t[k%2];
            }
        }
    }
};
inline const Table& radial_table() {
    static const Table table;
    return table;
}

// Jet coefficients are divided by factorials; derivatives are in y, not 2y-1.
template<int order> struct Jet {
    std::array<std::array<I,order+1>,blocks> jets;
    void make(const I* terms) {
        Modes c;
        std::copy_n(terms,modes,c.begin());
        const auto& points=radial_table().cosines;
        for (int j=0;j<=order;++j) {
            if (j==order) {
                double upper=0;
                for (I a:c) upper+=mag(a);
                for (auto& jet:jets) jet[j]=I(-upper,upper);
                break;
            }
            for (int b=0;b<blocks;++b) {
                I v=0;
                for (int k=0;k<modes-j;++k) v=v+points[b][k]*c[k];
                jets[b][j]=v;
            }
            I odd=0,even=0;
            Modes next;
            for (int k=modes-1;k>=0;--k) {
                next[k]=(k%2?even:odd)*rat(k?4:2,j+1);
                I& part=k%2?odd:even;
                part=part+k*c[k];
            }
            c=next;
        }
    }
    I operator()(int b,I offset,int derivative=0) const {
        I value=0;
        for (int k=order;k>=derivative;--k) {
            int factor=derivative==0?1:(derivative==1?k:k*(k-1));
            value=jets[b][k]*factor+offset*value;
        }
        return value;
    }
};
struct Sample {
    I value, slope, second;    // center phase, all labels in cell
    I mid, mid_slope;         // center phase, center label
    I phase, change;          // whole phase and its phase derivative
};
struct Surface {
    Jet<6> constant;
    Jet<4> first;
    Jet<3> second;
    double tail=0, tail_d=0;
    I integral[9];
    explicit Surface(const I* terms) {
        constant.make(terms);
        first.make(terms+modes);
        second.make(terms+2*modes);
        for (int j=0;j<=8;++j) {
            const I* p=terms+j*modes;
            I charge=p[0];
            for (int k=2;k<modes;k+=2) charge=charge-p[k]/(k*k-1);
            integral[j]=charge;
            if (j>2)
                for (int k=0;k<modes;++k) {
                    tail+=mag(p[k]);
                    tail_d+=j*mag(p[k]);
                }
        }
    }
    I averaged(int deriv) const {
        I sum=0;
        for (int k=deriv;k<=8;++k) {
            I domain=k==deriv?I(1):I((k-deriv)%2?-1:0,1);
            sum=sum+domain*integral[k]*(deriv?k:1);
        }
        return sum;
    }
    Sample sample(int b,I y,I ym) const {
        const I unit(-1,1);
        I center=constant(b,ym), slope=constant(b,y,1);
        I value=meet(constant(b,y),center+(y-ym)*slope);
        I c1=first(b,y), c2=second(b,y);
        return {value,slope,constant(b,y,2),center,constant(b,ym,1),
                widen(value+unit*c1+I(0,1)*c2,tail),
                widen(c1+2*unit*c2,tail_d)};
    }
};

// Update normalized averages integral_0^1 t^k f(yt) dt, including each prefix
// of the new cell. The possible weighted prefix is in the hull of the old and
// new ranges because the new weight is monotone in the partial cell length.
struct Mean {
    I last=0;
    I zero(int i,I f) {
        I old=last;
        last=(i*old+f)/(i+1);
        return i?hull(old,last):last;
    }
    I one(int i,I f) {
        I old=last;
        last=(double(i)*i*old+(i+.5)*f)/(double(i+1)*(i+1));
        return i?hull(old,last):last;
    }
};
struct State {
    I L, K, D, R, X, W, n;
};
struct Averages {
    Mean density,scalar;
    State sample(int i,I y,I l,I m,I e) {
        check(l.lo>0 && e.lo>0,"terminal positivity");
        I k=density.zero(i,l);
        I d=m/l, r=y*k;
        I w=e*d/l, n=e*scalar.one(i,k*d)/sq(k);
        return {l,k,d,r,meet(r/e,I(0,1)),w,n};
    }
};
struct Variation {
    Mean dl, source;
    I apply(int i,const State& v,I ldot,I mdot,I e,I edot) {
        I kdot=dl.zero(i,ldot);
        I ddot=(mdot-v.D*ldot)/v.L;
        I f=source.one(i,kdot*v.D+v.K*ddot);
        return (v.W-v.n)*(edot/e)-v.W*(kdot/v.K)+e*f/sq(v.K);
    }
};

struct Midpoint {
    I boundary=0, charge=0;
    // Use Taylor enclosures for both half cells and midpoint quadrature on
    // the entire cell, followed by the exact radial derivative of psi_X.
    I advance(const Sample& l,const Sample& m,State& v,I h,I e) {
        I a=h*.5, whole=sq(h)*h/24;
        I half_error=sq(a)*a/6;
        I rm=boundary+a*l.mid-sq(a)*l.mid_slope*.5+half_error*l.second;
        I next=boundary+h*l.mid+whole*l.second;
        v.R=meet(v.R,I(boundary.lo,next.hi));
        v.X=meet(v.X,v.R/e);
        I d=m.mid/l.mid, dp=(m.slope-v.D*l.slope)/v.L;
        I dpp=(m.second-v.D*l.second-2*dp*l.slope)/v.L;
        I curvature=l.slope*v.D+2*v.L*dp+v.R*dpp;
        I half=charge+a*rm*d-sq(a)*.5*(m.mid+rm*dp)+half_error*curvature;
        charge=charge+h*rm*d+whole*curvature;
        boundary=next;
        if (v.R.lo>0) {
            I n0=e*half/sq(rm);
            I diff=(v.W-2*v.n)/v.X;
            v.n=meet(v.n,n0+I(-a.hi,a.hi)*diff*v.L/e);
            return n0;
        }
        return v.n;
    }
};

// For the log-density error, retain cancellation by evaluating the prefix
// convolution against |A-B| via sorted centers. A Fenwick tree stores both
// the upper weights and the interval sums of weight times center.
struct Prefix {
    struct Pair { I mass=0, moment=0; };
    vector<Pair> sums;
    vector<double> keys;
    Pair all;
    double remainder=0;
    explicit Prefix(const vector<I>& b):sums(b.size()+1) {
        keys.reserve(b.size());
        for (I k:b) keys.push_back((k.lo+k.hi)*.5);
        std::sort(keys.begin(),keys.end());
    }
    void insert(I b,double mass) {
        double center=(b.lo+b.hi)*.5;
        I moment=I(center)*mass;
        remainder+=mass*mag(b-center);
        all.mass=all.mass+mass;
        all.moment=all.moment+moment;
        size_t i=1+(std::lower_bound(keys.begin(),keys.end(),center)-keys.begin());
        for (;i<sums.size();i+=i&-i) {
            sums[i].mass=sums[i].mass+mass;
            sums[i].moment=sums[i].moment+moment;
        }
    }
    double at(double a) const {
        Pair left;
        size_t i=std::upper_bound(keys.begin(),keys.end(),a)-keys.begin();
        for (;i;i-=i&-i) {
            left.mass=left.mass+sums[i].mass;
            left.moment=left.moment+sums[i].moment;
        }
        return (a*(2*left.mass-all.mass)+(all.moment-2*left.moment)).hi+remainder;
    }
    double maximum(I a) const { return std::max(at(a.lo),at(a.hi)); }
};

// Forward cover. An input cell is scattered to every closed target bin it
// can meet. No test assumes the computed image endpoints are monotone.
struct Cover {
    vector<I> bins;
    explicit Cover(int n):bins(n+1) {
        for (int k=0;k<=n;k++) {
            I x=rat(n+9*k,10*n);
            bins[k]=I(x.lo,rat(n+9*std::min(k+1,n),10*n).hi);
        }
    }
    Cover(int n,int):bins(n) {
        for (int k=0;k<n;k++) bins[k]=I(rat(k,10*n).lo,rat(k+1,10*n).hi);
    }
    template<class F> void scatter(I x,F fn) const {
        if (x.hi<bins.front().lo||x.lo>bins.back().hi) return;
        auto p=std::lower_bound(bins.begin(),bins.end(),x.lo,
                           [](I b,double a){return b.hi<a;});
        for (;p!=bins.end()&&p->lo<=x.hi;++p) fn(int(p-bins.begin()),*p);
    }
};
struct Collect {
    vector<I> values;
    vector<unsigned char> hit;
    explicit Collect(int n):values(n),hit(n,0){}
    void add(int j,I value) {
        values[j]=hit[j]?hull(values[j],value):value;
        hit[j]=1;
    }
    void verify() const {
        for (auto seen:hit) check(seen!=0,"missing inverse image");
    }
};

} // namespace label_chart

inline Restart restart(const I* coeff,int labels,int core,int bins) {
    using namespace label_chart;
    check(labels>=blocks && labels<=1000000 && labels%blocks==0 &&
          core>=1 && core<=1000000 && bins>=1 && bins<=1000000,"restart dimensions");
    // Use the full rounded restart hypotheses throughout, even though
    // the signed transport proves tighter bounds for this family.
    const I logerr=rat(1,2000), merr=rat(1,2500);
    const I logbox(-logerr.hi,logerr.hi);
    const I stretch=expi(logbox), h=rat(1,labels);
    Surface density(coeff), wave(coeff+9*modes);
    I e0=density.integral[0], ep=density.averaged(0), ed=density.averaged(1);
    I et=ep*stretch;

    Averages central, nominal, uncertain;
    Variation change, remainder;
    Midpoint mid;
    Mean em;
    Cover inside(core,0), outside(bins);
    Collect wc(core),nc(core),base(bins+1),shift(bins+1),raw(bins+1),last(bins+1);
    vector<I> b(labels), target(labels), image(labels);
    vector<double> weights(labels), direct(labels), separate(labels);
    I primitive=0;
    for (int i=0;i<labels;++i) {
        int j=i/(labels/blocks);
        I cell=I(double(i),double(i+1))/labels, ym=rat(2*i+1,2*labels);
        I center=rat(2*j+1,2*blocks), offset=cell-center, middle=ym-center;
        Sample l=density.sample(j,offset,middle),m=wave.sample(j,offset,middle);
        State c=central.sample(i,cell,l.value,m.value,e0);
        I n0=mid.advance(l,m,c,h,e0);
        outside.scatter(c.X,[&](int k,I x){
            I rho=mid.boundary-h*.5*l.value;
            I derivative=(c.W-2*c.n)/c.X;
            I near=n0+(meet(x,c.X)-rho/e0)*derivative;
            base.add(k,meet(c.n,near));
        });
        State p=nominal.sample(i,cell,l.phase,m.phase,ep);
        I delta=change.apply(i,p,l.change,m.change,ep,ed);
        outside.scatter(p.X,[&](int k,I){ shift.add(k,delta); });

        State u=uncertain.sample(i,cell,l.phase*stretch,widen(m.phase,merr.hi),et);
        inside.scatter(u.X,[&](int k,I){wc.add(k,u.W); nc.add(k,u.n);});
        outside.scatter(u.X,[&](int k,I){raw.add(k,u.n);});
        I defect=remainder.apply(i,u,u.L*logbox,I(-merr.hi,merr.hi),et,et*logbox);
        I weight=em.one(i,u.K/u.L);
        I partial=primitive+I(0,h.hi)*u.D;
        primitive=primitive+h*u.D;
        b[i]=partial+u.X*u.W;
        weights[i]=(u.L*h).hi;
        target[i]=partial-u.X*((1-u.X)*u.W+u.X*u.n);
        image[i]=u.X;
        I amplitude=et*weight*merr/sq(u.K);
        I suffix=mag(u.W-u.n)*(1-u.X)*logerr;
        direct[i]=mag(defect);
        separate[i]=(amplitude+suffix).hi;
        check(valid(b[i]) && valid(target[i]) && std::isfinite(weights[i]),
              "nonfinite prefix datum");
    }
    wc.verify();nc.verify();base.verify();shift.verify();raw.verify();
    Prefix tree(b);
    for (int i=0;i<labels;++i) {
        tree.insert(b[i],weights[i]);
        I x=image[i];
        if (x.hi<outside.bins.front().lo) continue;
        double amount=direct[i];
        if (x.lo>0) {
            I charge=tree.maximum(target[i])*logerr/(sq(x)*et);
            amount=std::min(amount,separate[i]+charge.hi);
        }
        check(amount>=0 && std::isfinite(amount),"nonfinite chord bound");
        outside.scatter(x,[&](int k,I){last.add(k,I(-amount,amount));});
    }
    last.verify();
    vector<I> outer(bins+1);
    for (int i=0;i<=bins;++i) {
        I solution=widen(base.values[i],mag(shift.values[i])+mag(last.values[i]));
        outer[i]=meet(solution,raw.values[i]);
    }
    return {std::move(wc.values),std::move(nc.values),std::move(outer)};
}
