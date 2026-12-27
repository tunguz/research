#pragma once
#include "range.hpp"
#include "center.hpp"
#include <vector>

// The annular problem in area variables, outward spacetime enclosures.
// No chart or box information is read here. The inputs are the freshly
// enclosed initial scalar gradient and the smooth core's seam trace.
namespace diamonds {
struct State { I area,j,scalar,logg; };
struct Flux { I h,z,b; };
struct Stats {
    double min_s=1,min_h=1,max_q=0;
    double guards[4]={1,1,1,1};
    int steps=0;
    int64_t cells=0, extra=0;
    State end;
    double prev=1;
};

// Multiplication by a strictly positive interval. The scalar formulas
// compute one upper bound on the product and another on its negative.
inline I scale(I p,I y) {
    return I(-((y.lo<0 ? p.hi:p.lo)*(-y.lo)),(y.hi<0 ? p.lo:p.hi)*y.hi);
}
inline I product(I x,I y) {
    if (x.lo>=0) return scale(x,y);
    if (x.hi<=0) return scale(-x,-y);
    if (y.lo>=0) return scale(y,x);
    if (y.hi<=0) return scale(-y,-x);
    return I(-std::max((-x.lo)*y.hi, x.hi*(-y.lo)), std::max(x.lo*y.lo,x.hi*y.hi));
}
inline I advance(I a,I dt,I slope) {return a+scale(dt,slope);}
inline I span(I a,I dt,I slope) {
    // Partial integration from zero to an unknown distance <= dt.hi.
    return a+dt.hi*I(std::min(0.,slope.lo),std::max(0.,slope.hi));
}
inline State initial(I corner,I gradient,I v) {
    return {sq(v),v,scale(v,gradient),corner};
}
inline std::vector<State> launch(I corner,const std::vector<I>& gradient) {
    int n=int(gradient.size())-1;
    check(n>=1 && n<=65536 && valid(corner),"annular initial data");
    std::vector<State> result;
    result.reserve(n+1);
    I value=corner;
    for(int i=0;i<n;++i) {
        // v=(n+9i)/(10n). The weight integral is exactly (v1-v0)*(v1+v0).
        I left=rat(n+9*i,10*n),right=rat(n+9*i+9,10*n);
        I charge=rat(9*(2*n+18*i+9),INT64_C(100)*n*n)*sq(gradient[i]);
        I next=value+charge;
        result.push_back(initial(hull(value,next),gradient[i],hull(left,right)));
        value=next;
    }
    result.push_back(initial(value,gradient.back(),1));
    return result;
}
inline Flux boundary(I z,I p) {
    I radius=rat(1,10)-z;
    check(radius.lo>0 && valid(p),"seam data");
    return {radius,radius*p,(-2*radius)*sq(p)};
}

struct Test {
    State y, rhs;
    Flux inside, spatial;
};

// Take the range of the Volterra field on ONE FULL spacetime box.
// h = -r r_z, z = r psi_z, b = (log Omega^2)_z.
// At the endpoint dv is identically zero.
inline Test evaluate(const State& base,const State& candidate,I dt,I dv,const Flux& left) {
    State y{span(base.area,dt,candidate.area),span(base.j,dt,candidate.j),
            span(base.scalar,dt,candidate.scalar),span(base.logg,dt,candidate.logg)};
    check(y.area.lo>0 && mag(y.logg)<8,"state outside regular annulus");
    const I inv=recip(y.area);
    const I e=0.25*expi(y.logg);
    const I h=span(left.h,dv,e);
    check(h.lo>0,"nonpositive inward flux");
    const I psi=scale(inv,y.scalar); // V / S
    const I dz=scale(h,psi);
    const I z=span(left.z,dv,dz);
    const I outgoing=scale(inv,y.j);
    // Equivalent to 2*(e-h*J/S-2*Z*V)/S. Factor 1/S into
    // the scalar product before bounding the two contributions.
    const I db=2*scale(inv,e-scale(h,outgoing))-4*product(z,psi);
    const I b=span(left.b,dv,db);
    return {y,{-2*h,-e,-product(z,outgoing),b},{h,z,b},{e,dz,db}};
}
inline bool strict(I a,I p) {return p.lo<a.lo && a.hi<p.hi;}
inline bool enclosed(const State &f,const State &p) {
    return strict(f.area,p.area) && strict(f.j,p.j) &&
           strict(f.scalar,p.scalar) && strict(f.logg,p.logg);
}
inline double gap(I a,I p) {
    return -std::max(p.lo-a.lo,a.hi-p.hi);
}
inline I expand(I f,double price) {return widen(f,price*(1+mag(f)));}
inline State predict(State f,double price) {
    return {expand(f.area,price),expand(f.j,price),expand(f.scalar,price),expand(f.logg,price)};
}

inline void cell(State& base,State& candidate,Flux& left,I dt,I dv,Stats& stats) {
    // The predictor is disposable. A finite number of failed trials
    // is allowed, but no accepted range may use an unchecked slope.
    for(int pass=0;pass<10;++pass) {
        auto test=evaluate(base,candidate,dt,dv,left);
        const auto& f=test.rhs;
        if(!enclosed(f,candidate)) {
            ++stats.extra;
            candidate=predict(f,pass<3?0x1p-10:0x1p-8);
            continue;
        }
        const auto& y=test.y;
        stats.min_s=std::min(stats.min_s,y.area.lo);
        stats.min_h=std::min(stats.min_h,test.inside.h.lo);
        stats.max_q=std::max(stats.max_q,mag(y.logg));
        stats.guards[0]=std::min(stats.guards[0],gap(f.area,candidate.area));
        stats.guards[1]=std::min(stats.guards[1],gap(f.j,candidate.j));
        stats.guards[2]=std::min(stats.guards[2],gap(f.scalar,candidate.scalar));
        stats.guards[3]=std::min(stats.guards[3],gap(f.logg,candidate.logg));
        ++stats.cells;
        const auto &r=test.spatial;
        left={advance(left.h,dv,r.h),advance(left.z,dv,r.z),advance(left.b,dv,r.b)};
        base={advance(base.area,dt,f.area),advance(base.j,dt,f.j),
              advance(base.scalar,dt,f.scalar),advance(base.logg,dt,f.logg)};
        candidate=predict(f,0x1p-7);
        return;
    }
    check(false,"Picard box failed");
}

inline Stats evolve(const Center& c,const std::vector<I>& gradient,int times,int target=0) {
    const int strips=int(c.trace.size()),n=int(gradient.size())-1;
    check(strips>0 && times>=strips && times<=65536 && times%strips==0,"time grid");
    check(target>=0 && target<=times,"target time");
    auto face=launch(c.corner,gradient);
    I dt=rat(57,1000*times),dv=rat(9,10*n);
    std::vector<State> slope(n+1);
    Stats stats;
    for(int k=0;k<times;++k){
        auto z=hull(rat(57*k,1000*times),rat(57*(k+1),1000*times));
        Flux a=boundary(z,c.trace[k/(times/strips)]);
        for(int i=0;i<n;++i) cell(face[i],slope[i],a,dt,dv,stats);
        stats.prev=face[n].j.hi;
        cell(face[n],slope[n],a,dt,I(0),stats);
        if(target ? k+1==target : face[n].j.hi < -0x1p-16){
            stats.steps=k+1;
            stats.end=face[n];
            break;
        }
    }
    check(stats.steps>0 && stats.end.area.lo>0,"no regular crossing");
    check(stats.cells==int64_t(n+1)*stats.steps && stats.min_s>0 &&
          stats.min_h>0 && stats.max_q<8,"annular coverage");
    for(double x:stats.guards) check(x>0,"slope inclusion margin");
    return stats;
}
} // namespace diamonds
