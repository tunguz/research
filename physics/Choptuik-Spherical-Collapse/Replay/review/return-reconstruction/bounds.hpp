#pragma once
#include "rays.hpp"

// Physical lengths, accurate even for the cells incident to y=0,1.
struct Weight {
    Box length,position;
    array<Box,4> fraction;
    explicit Weight(Box h,Box past):length(h),position(past.hull(past+h).meet({0,unit})){
        Box a=portion(h,past),x=1-a;
        fraction[0]=a;
        for(int k=1;k<=3;++k)
            fraction[k]=(a+x*fraction[k-1]).meet({0,unit});
    }
};
struct Mean {
    Box v;
    // Return the whole cell, retain only the endpoint.
    Box push(const Weight& w,Box f,int power=0){
        Box old=v;
        v=mix(old,f,w.fraction.at(power));
        return w.fraction[0].l==unit?v:old.hull(v);
    }
};
struct Radial {
    Box n,w,G,S,b,F,M,d,by,ds,L2,bar,var,cov,nbmax;
};
struct Table {
    // c,k_b,lambda,v,w_U,w_V,d_U,d_W,A_b,|w0_y(axis)|,t_U,t_W,t_D,cone ratio
    array<Int,14> h{};
    Int clock_lower=0;
    void include(int k,Box v){
        ensure(v.h>=0,"negative coefficient price");
        h.at(k)=max(h[k],v.h);
    }
};
struct Measure {
    vector<Weight> weights;
    vector<Radial> rows;
    Box N;
    const Geometry& geom;
    int nr;
    explicit Measure(const Geometry& g):rows(g.cells.size()),geom(g),nr(g.cells.size()){
        // W <= 1/500 on the whole chord. Only enlarge n and w.
        const Box r=Box::rat(1,500);
        Box past=0,delta=0;
        for(const auto& x:g.cells){
            weights.emplace_back(x.yz/nr,past);
            Box h=weights.back().length;
            past=past+h;
            N=Box::exact(max(N.h,x.n.size()));
            delta=delta+h*x.y*(2*x.n.mag()+r/2);
        }
        N=N+r/2;
        ensure(past.l<=unit&&past.h>=unit,"radial length check");
        Int radius=(delta*r).h;
        Box init=g.axis*exp_box(Box(-radius,radius));
        Box primitive=0,nbmax=0;
        Mean avgG,avgS,avgDS,pL,pD,pDD,pCov;
        for(int j=0;j<nr;j++){
            const Ray& x=g.cells[j];
            const Weight& wt=weights[j];
            Box y=x.y.meet(wt.position);
            Box n=x.n.enlarge((r/2).h),w=x.w.enlarge(r.h);
            Box inc=2*wt.length*y*x.n.sq();
            Box G=init*exp_box(primitive+inc.hull(0));
            primitive=primitive+inc;
            Box S=2*avgS.push(wt,G*n.sq(),2)/3;
            Box by=y*S;
            Box b=avgG.push(wt,G).meet(G-y*by).meet({init.l,unit});
            Box F=y*b,M=n*(1-F);
            Box d=-4*(n*G+(x.w-n)*b);
            Box ds=2*avgDS.push(wt,G*(n.mag()+n.sq()*N),2)/3;
            Box nb=n*b;
            nbmax=Box::exact(max(nbmax.h,nb.size()));
            Box L2=y*pL.push(wt,nb.sq(),2)/3;
            Box bar=pD.push(wt,d);
            Box var=pDD.push(wt,d.sq())-bar.sq();
            var=var.meet({0,var.h});
            Box cov=y*pCov.push(wt,nb*(d-bar),1)/2;
            rows[j]={n,w,G,S,b,F,M,d,by,ds,L2,bar,var,cov,nbmax};
        }
    }
    Table compute()const{
        Table ans;
        ans.include(0,geom.clock);ans.clock_lower=geom.clock.l;
        ans.include(9,geom.cells.front().p.mag());
        Box H=0,diagonal=0;
        Box radius=Box::rat(1,500);
        auto sup_price=[&](int j){
            const auto& a=rows[j];
            // Pairwise oscillation gives |A|/y^2 <= V sup|nb|/2.
            return 2*(2*geom.cells[j].w-3*a.n).mag()*a.nbmax;
        };
        auto oscillation=[&](int j){
            const auto& a=rows[j];
            return 2*(6*a.n.sq()*a.G-3*a.S).mag();
        };
        // Pay the unavoidable axis term and distribute the spare sup-norm
        // allowance on each other cell before estimating the L2 channel.
        for(int j=0;j<nr;j++)ans.include(5,oscillation(j)+(j?Box():sup_price(j)));
        vector<Box> sy(nr),sw(nr),sd(nr);
        Mean avgSY,avgSW,avgSD;
        for(int j=0;j<nr;j++){
            const auto& a=rows[j];const auto& u=geom.cells[j];
            const auto& wt=weights[j];
            Box z=a.n.mag();
            sy[j]=avgSY.push(wt,a.G*a.n*(u.m+u.y*a.n.cube()),3);
            sw[j]=avgSW.push(wt,a.G*(u.m.mag()*(Box::rat(1,2)+z*N)
                                    +u.y*z.cube()*(2+z*N)),3);
            sd[j]=avgSD.push(wt,a.G*z,3)/3;
        }
        Box Q=0,Rm=0,future=0,cone=0;
        for(int j=nr-1;j>=0;--j){
            const auto& wt=weights[j];
            const auto& u=geom.cells[j];
            const auto [n,w,G,S,b,F,M,d,by,ds,L2,bar,var,cov,nbmax]=rows[j];
            Box y=u.y.meet(wt.position),h=wt.length;
            ans.include(1,by);
            diagonal=Box::exact(max(diagonal.h,((1+by)/2+radius*y*ds/4).h));
            Box before=cone;
            cone=mix(cone,by,portion(h,future));
            Int local=j==nr-1?cone.h:max(cone.h,before.h);
            if(y.h<unit)local=min(local,((1-b)/(1-y)).h);
            ans.include(13,Box::exact(local));
            // Rm and Q on the *whole* cell. Q is never required at zero.
            Box right=Rm;
            Rm=Rm+h*M.sq();
            right=right.hull(Rm);
            Box A=4*(y*n*G-(u.w-n)*(1-F));  // y*a
            Box aa=A.sq()*L2;
            Box row=aa+d.sq()*right;
            if(j){
                // Normalized by dz/z, which is integrated exactly up to
                // a validated log series over each complete cell.
                Box z=Box::rat(j,nr).hull(Box::rat(j+1,nr));
                Box qinc=M*u.yz*(z/y)*step_log(j);
                Box q=Q+qinc.hull(0);
                Q=Q+qinc;
                // For this row Q(0) is not used anywhere.
                Box cost=row+y*S.sq()+2*d*by*q;
                ans.include(3,sqrt_hi(cost));
                Box g=M-q;
                Box sym=aa+y*(g.sq()*var+(g*bar-d*q-S).sq())+2*A*g*cov;
                ensure(sym.h>=0,"negative squared norm");
                H=H+h*Box::exact(sym.h)/2;
            }else{
                Box v=sqrt_hi(row)+sqrt_hi(y)*S;
                ans.include(3,v);
                H=H+h*v.sq();
                ans.include(8,4*rows[0].b*sqrt_hi(Rm));
            }
            future=future+h;
            auto norm=[&](Box a,Box b){
                // Avoid a large intermediate square on the curvature row.
                auto m=(a.mag()*sqrt_hi(L2)).h,k=(b.mag()*sqrt_hi(right)).h;
                return 4*Box::exact(ceil_root(Wide(m)*m+Wide(k)*k));
            };
            auto lapse=[&](Box p,Box q){return norm(y*q*G-(1-F)*p,-b*p-q*G);};
            Box n2=n.sq(),n3=n*n2,n4=n2.sq(),n5=n*n4;
            Box Z=6*n2*G-3*S,C=2*u.w-3*n;
            Box wa=-(1-F)*u.p+C*y*by+2*y.sq()*n3*G;
            Box wb=-b*u.p-C*by-2*y*n3*G;
            if(j){
                const Int room=ans.h[5]-oscillation(j).h;
                const Int cost=sup_price(j).h;
                Int paid=room>=cost?unit:lower(Wide(room)*unit,cost);
                ensure(0<=paid&&paid<=unit&&Wide(paid)*cost<=Wide(room)*unit,"wave budget");
                Box extra=C/y;
                Box adjusted=norm(wa+Box::exact(unit-paid)*extra,wb);
                ans.include(4,Box::exact(min(adjusted.h,norm(wa+extra,wb).h)));
            }else ans.include(4,norm(wa,wb));
            Box cu=n2*(6*w-16*n+4*y.sq()*n3+4*u.w);
            Box cn=(n*(12*w+8*u.w-48*n)+20*y.sq()*n4)*G+12*S;
            Box cs=3*y*u.p-4*u.w-3*w+12*n;
            ans.include(6,lapse(u.w2,cu));
            ans.include(7,4*(n2*G-S).mag()+Z.mag()+cn.mag()/2+cs.mag()*ds);
            // Frozen derivative part of the curvature drive.
            Box dm=20*n*w-48*n2+20*y.sq()*n4;
            Box P2=16*n2*u.p+dm*u.m+20*y*n4*w-24*y*n5+8*y.cube()*n5*n2;
            Box pn=32*n*u.p+(20*w-96*n+80*y.sq()*n3)*u.m+
                   80*y*n3*w-120*y*n4+56*y.cube()*n2*n4;
            Box pw=20*n*u.m+20*y*n4;
            Box Q2=12*u.m-13*u.p,H2=12*n-7*w;
            ans.include(10,lapse(u.w3,P2));
            ans.include(11,G*(pn.mag()/2+pw.mag())+13*sy[j].mag()+
                         (Q2+4*y*u.w2).mag()*ds+H2.mag()*sw[j]);
            ans.include(12,(16*G*n2-13*S).mag()+(dm*G+12*S).mag()/3+H2.mag()*sd[j]);
        }
        // Rank-one subtraction of the constant test direction.
        ans.include(2,diagonal+sqrt_hi(H-(1-rows[0].b).sq()));
        return ans;
    }
};
