#pragma once
#include "bounds.hpp"
namespace transport {
// Signed kernels. Use both columns at a fixed source point, integrate
// them in the target coordinate, and take magnitudes only at the end.
struct History { I h[2]{},weighted[2]{}; };
inline std::size_t offset(int i){return std::size_t(i)*(i+1)/2;}
inline void jacobian(const std::vector<Cell>& a, Block* matrix){
    int n=int(a.size());
    double dx=1./n;
    std::vector<History> integrals(n);
    double axis=a.front().l.top;
    for(int i=0;i<n;i++){
        auto [l,k,r,u,N,g,b,d,J,Y]=a[i];
        I p=g*N.sq();
        I f=(r*p*2-d*3)*N;
        I dR=(p-J)*2;
        I fR=(N*p*2)*(I::point(1)+(r*N).sq()*2)-dR*N*3;
        I fV=p*6-J*3, fB=N*(-3);
        I r_inv=i?r.inv():I::point(0);
        I weighted=r*b, ri2=i?r.sq().inv():k.sq().inv()*0.5;
        I scale=l*N*4;
        double mult=axis*l.top*l.top;
        Block* row=matrix+offset(i);
        for(int j=0;j<=i;j++){
            const auto& v=a[j];
            auto& hist=integrals[j];
            I ratio=i?v.r.times_pos(r_inv):I::span(0,1);
            ratio.top=min(1.,ratio.top);
            I common=Y-ratio*(v.y+v.u);
            I V[2]={(common-N*2).times_pos(v.l),ratio.times_pos(v.l.inv())};
            I A[2]={scale*(common-u).times_pos(v.l),scale.times_pos(V[1])};
            double dz[2],dm[2];
            for(int h=0;h<2;h++){
                I inc=A[h]*dx, win=inc.times_pos(weighted);
                I full=hist.h[h]+inc.part();
                I partial=i?(hist.weighted[h]+win.part()).times_pos(ri2)
                           :(A[h]*k*b).times_pos(ri2).part();
                hist.h[h]=(j==i)?full:hist.h[h]+inc;
                hist.weighted[h]=hist.weighted[h]+((j==i)?win.part():win);
                I dd=full.times_pos(d)+partial;
                I df=fV*V[h]+f*full+fB*partial;
                if(!h){dd=dd+dR.times_pos(v.l);df=df+fR.times_pos(v.l);}
                dz[h]=axis*dx*dd.mag();
                dm[h]=mult*dx*df.mag();
            }
            row[j]={dz[0],dz[1],dm[0],dm[1]};
        }
        row[0].zz+=axis*d.top;
        row[0].mz+=mult*f.mag();
        row[i].mz+=2*mult*f.mag();
    }
}

// Closed origin bins. Last and first cover indices are inclusive.
struct Cover {int lo,hi;};
inline Cover feet(int n,int origins,int i,I earlier,I later){
    I x=I::point(1)-earlier*(double(n-i)/n);
    I y=I::point(1)-later*(double(n-i-1)/n);
    int lo=max(0,int(std::ceil(origins*x.low()))-1);
    int hi=min(origins-1,int(std::floor(origins*y.top)));
    demand(0<=lo && lo<=hi && hi<origins,"empty origin cover");
    return {lo,hi};
}

struct Column {
    std::vector<Upper> initial,rates,trial,first,accepted,forcing,terminal;
    Upper peak;
    Column(int n,int o):initial(o),rates(o),trial(n),first(n),accepted(n),
                        forcing(n),terminal(n){}
    Upper bound(int n,int o,const std::vector<Block>& matrix,
                const std::vector<Cover>& index, I dt, I damping,
                bool lastSlab,int& iterations){
        for (int i=0;i<n;i++){
            auto [l,r]=index[i];
            Upper v{};
            for(int t=l;t<=r;t++)v=v.join(initial[t]);
            first[i]=v;
            trial[i]=(v+forcing[i]*dt.top)*0x1.01p0;
        }
        // A proposal is disposable. A pass always uses ONE frozen input
        // array for all rows and both components. Origins receive maxima.
        for(int iter=1;;iter++){
            demand(iter<=100,"no supersolution");
            std::fill(rates.begin(),rates.end(),Upper{});
            for(int i=0;i<n;i++){
                Upper c=forcing[i];
                const Block *row=matrix.data()+offset(i);
                for(int j=0;j<=i;j++) c=c+row[j].apply(trial[j]);
                const auto [l,r]=index[i];
                for(int t=l;t<=r;t++) rates[t]=rates[t].join(c);
            }
            bool ok=true;
            for(int i=0;i<n;i++){
                const auto [l,r]=index[i];
                Upper a{};
                for(int t=l;t<=r;t++) a=a.join(rates[t]);
                Upper next=first[i]+a*dt.top;
                auto& prev=trial[i];
                // Detect NaN arithmetic by flags and reject nonfinite boxes.
                if(next.z>prev.z||next.m>prev.m){
                    ok=false;
                    prev=prev.join((next+a*(dt.top*0x1p-6))*0x1.0001p0);
                }
                accepted[i]=next;
            }
            if(ok){iterations=max(iterations,iter); break;}
        }
        Upper maxcell{};
        for (int i=0;i<n;i++){
            auto w=accepted[i];
            demand(std::isfinite(trial[i].norm()) && w.z<=trial[i].z &&
                   w.m<=trial[i].m,"failed inclusion");
            maxcell=maxcell.join(w);
            if (lastSlab)terminal[i]=terminal[i].join(w);
        }
        peak=peak.join(maxcell);
        for(int t=0;t<o;t++){
            auto &u=initial[t];
            u={u.z+dt.top*rates[t].z,u.m*damping.top+(1+damping.neg)*rates[t].m};
        }
        return maxcell;
    }
};
}
