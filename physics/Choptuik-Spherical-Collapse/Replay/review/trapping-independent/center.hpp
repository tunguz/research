#pragma once

#include "range.hpp"
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <vector>

// H=a-z is the core radius, xi=r/H.  All time strips and cells are closed.
struct Center {
    I tube;
    double alpha;
    double slack;
    I corner;
    std::vector<I> trace;
};

namespace regular_core {

struct Bounds {
    I tube, force;
    double dmax, beta, slack;
};

// Keep the k in the cubic together with the k in the linear term.
// A subdivision of T/2 suffices; no stationary-point floating tests.
inline I force_on(I u, I k, I d, I g) {
    return d*(2*u-3*k) + 2*g*(sq(k)*k);
}

inline Bounds enclose(I initial) {
    const I integrated_radius(0,rat(8151,2000000).hi); // .057*(.1-.057/2)
    I image = initial;
    for (int iteration=0; iteration<200; ++iteration) {
        const I t = widen(image,0x1p-16);
        const I k = t*0.5;
        const I k2 = sq(I(mag(k)));
        check(k2.hi<100, "center candidate out of range");
        const double gmax = expi(k2/100).hi;
        const double beta = (3/(I(2)+gmax)).lo;
        const double dmax = (rat(2,3)*k2*gmax).hi;
        const I g(beta,gmax), d(0,dmax);
        I force;
        double left = k.lo;
        for (int j=1; j<=16; ++j) {
            const double right = j==16 ? k.hi :
                std::min(k.hi,(I(k.lo)+(I(k.hi)-k.lo)*rat(j,16)).hi);
            check(left<=right, "center force partition");
            const I f = force_on(t,I(left,right),d,g);
            force = j==1 ? f : hull(force,f);
            left = right;
        }
        image = initial + integrated_radius*force;
        const double gap = std::min((I(image.lo)-t.lo).lo,(I(t.hi)-image.hi).lo);
        if (gap>0x1p-19) {
            check(beta>0.5 && beta<=1 && dmax>=0 && dmax<100, "center geometry");
            return {t,force,dmax,beta,gap};
        }
    }
    check(false,"center failed strict inclusion");
    return {};
}

// q_c=log(4/mean(g(v)/g(a))). For each cell integrate the first
// Taylor term of the partial optical depth with its exact quadratic
// weight. Bound the remainder by one half the squared maximum depth.
inline I initial_metric(const std::vector<I>& n) {
    const int count = int(n.size());
    const int64_t denom = int64_t(100)*count*count;
    I mass(0), sum(0);
    for (int i=count-1; i>=0; --i) {
        const I f = sq(n[i]);
        const I whole = f*rat(2*i+1,denom);
        const I average = f*rat(3*i+2,3*denom);
        const I factor = 1-average+I(0,(0.5*sq(whole)).hi);
        check(factor.lo>0 && mass.lo>=0, "center optical estimate");
        sum = sum + expi(-mass)*factor;
        mass = mass + whole;
    }
    return logi(I(4*count)/sum);
}

// Sparse range table for all initial cells touching a backward foot.
struct FootTable {
    std::vector<std::vector<I>> level;
    std::vector<int> power;
    explicit FootTable(const std::vector<I>& w) : level{w}, power(w.size()+1,0) {
        const int n = int(w.size());
        for (int k=2; k<=n; ++k) power[k]=power[k/2]+1;
        for (int step=1; 2*step<=n; step*=2) {
            std::vector<I> next(n-2*step+1);
            for (int i=0; i<=n-2*step; ++i)
                next[i]=hull(level.back()[i],level.back()[i+step]);
            level.push_back(std::move(next));
        }
    }

    // The input x is a physical interval in units of one cell width.
    I touching(I x) const {
        const int n = int(level[0].size());
        x=meet(x,I(0,n));
        int first=int(x.lo);
        if (first>0 && x.lo==first) --first;
        const int last=std::min(n-1,int(x.hi));
        check(first>=0 && first<=last, "center foot coverage");
        const int k=power[last-first+1];
        return hull(level[k][first],level[k][last+1-(1<<k)]);
    }
};

} // namespace regular_core

inline Center center(const std::vector<I>& core_w, const std::vector<I>& core_n,
                     int strips) {
    check(!core_w.empty() && core_w.size()==core_n.size() && core_w.size()<=65536,
          "center grid");
    check(strips>=1 && strips<=65536, "center time grid");
    const int n=int(core_w.size());
    const regular_core::FootTable feet(core_w);
    const auto b=regular_core::enclose(feet.touching(I(0,n)));
    Center out{b.tube,(I(b.dmax)/100).hi,b.slack,
               regular_core::initial_metric(core_n),{}};
    const I a=rat(1,10);
    const I relative_speed(b.beta,1);
    out.trace.reserve(strips);
    for (int j=0; j<strips; ++j) {
        const I left=rat(57*j,1000*strips), right=rat(57*(j+1),1000*strips);
        // (1-xi_0)/(1-xi) in [H/a, (H/a) exp(D_max z(a-z/2))].
        // Both endpoint functions decrease since D_max a^2 < 1.
        const double qlo=(1-10*right).lo;
        const double qhi=((1-10*left)*expi(b.dmax*left*(a-0.5*left))).hi;
        const I q=meet(I(qlo,qhi),I(0,1));
        I total(0);
        for (int i=0; i<n; ++i) {
            const I x0=I(n)-I(n-i-1,n-i)*q;
            const I start=feet.touching(x0);
            // r(z')=r(z)+integral_{z'}^z B(t)dt, beta<=B<=1.
            // Both time bounds increase up to z=.057 when beta>1/2.
            const I drift((left*((a-left)*rat(i,n)+0.5*b.beta*left)).lo,
                          (right*((a-right)*rat(i+1,n)+0.5*right)).hi);
            const I value=meet(b.tube,start+drift*b.force);
            const I weight=rat(2*(n-i)-1,int64_t(2)*n*n);
            total=total+weight*(relative_speed*value);
        }
        out.trace.push_back(total);
    }
    return out;
}
