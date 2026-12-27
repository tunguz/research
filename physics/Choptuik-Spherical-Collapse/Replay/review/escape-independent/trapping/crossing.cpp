// Independent characteristic comparison from terminal polynomial fields.
#include "interval.hpp"
using VF=vector<I>;
constexpr int deg=193;
constexpr int core=512, times=64;
struct Curve{
    array<I,deg> c;
    I& operator[](size_t i){return c[i];}
    double mag()const{
        double m=0;
        for(I v:c)m+=v.mag();
        return m;
    }
    Curve deriv()const{
        Curve a{};
        a[deg-2]=2*(deg-1)*c[deg-1];
        for(int j=deg-3;j>=0;j--)a[j]=2*(j+1)*c[j+1]+a[j+2];
        a[0]=a[0]*0.5;
        return a;
    }
    I dot(const Curve& x)const{
        I y=0;
        for(int j=0;j<deg;j++)y=y+c[j]*x.c[j];
        return y;
    }
};
struct Field{
    Curve p[9];
    void values(const vector<Curve>& t,VF& center,VF& range,VF& deriv)const{
        int n=t.size();
        double h=1./n;
        Curve dx=p[0].deriv();
        double r=.5*h*h*dx.deriv().mag(),s=h*p[1].deriv().mag(),a=0,b=0;
        for(int i=2;i<=8;i++){
            a+=p[i].mag();
            b+=i*p[i].mag();
        }
        for(int i=0;i<n;i++){
            center[i]=p[0].dot(t[i]).grow(h*dx.dot(t[i]).mag()+r);
            I f=p[1].dot(t[i]).grow(s);
            range[i]=center[i].grow(f.mag()+a);
            deriv[i]=f.grow(b);
        }
    }
};
static vector<Curve> labels(int n){
    vector<Curve> table(n);
    for(int i=0;i<n;i++){
        auto& t=table[i];
        t[0]=1;
        t[1]=(2*i+1-n)/double(n); // dyadic
        for(int j=2;j<deg;j++)
            t[j]=(2*t[j/2]*t[(j+1)/2]-t[j%2]).cross(I(-1,1));
    }
    return table;
}
struct Mean{
    I sum=0,edge=0;
    I average(I a,int i,bool weighted=false){
        I prev=edge;
        sum=sum+(weighted?2*i+1:1)*a;
        edge=sum/I(weighted?2.*(i+1)*(i+1):i+1);
        return i?prev.hull(edge):edge;
    }
};
struct Label{
    I x,w,n;
};
struct Chord{
    VF L,M,K;
    vector<Label> at;
    I E;
    explicit Chord(int n):L(n),M(n),K(n),at(n){}
    void compute(){
        int n=L.size();
        Mean avg;
        for(int i=0;i<n;i++){
            check(L[i].l>0,"density");
            K[i]=avg.average(L[i],i);
        }
        E=avg.edge;
        Mean rn;
        double left=0;
        for(int i=0;i<n;i++){
            I D=M[i]/L[i],w=E*D/L[i];
            I v=E*rn.average(K[i]*D,i,true)/sq(K[i]);
            I x=inside_unit(I(i/double(n),(i+1)/double(n))*K[i]/E);
            x.l=max(left,x.l);
            left=x.l;
            at[i]={x,w,v};
        }
        double right=1;
        for(int i=n-1;i>=0;i--){
            I& x=at[i].x;
            x.h=min(right,x.h);
            check(x.valid(),"empty label");
            right=x.h;
        }
    }
    // The phase midpoint is an actual polynomial. Integrate L and RM/L
    // cell by cell by the midpoint rule with analytic second derivative bounds.
    void tight_center(const vector<Curve>& table,const Curve& l,const Curve& m){
        int n=L.size();
        double h=1./n;
        auto lp=l.deriv(),mp=m.deriv();
        double r=4*lp.deriv().mag(),s=4*mp.deriv().mag();
        I factor=I(h*h*h)/24;
        VF edge(n+1,I(0)),lm(n);
        for(int i=0;i<n;i++){
            lm[i]=l.dot(table[i]);
            edge[i+1]=edge[i]+(h*lm[i]).grow(factor.h*r);
        }
        E=E.cross(edge.back());
        I J=0;
        for(int i=0;i<n;i++){
            I l1=(2*lp.dot(table[i])).grow(.5*h*r),m1=(2*mp.dot(table[i])).grow(.5*h*s);
            I D=M[i]/L[i],D1=(m1-D*l1)/L[i];
            I D2=(I(-s,s)-D*I(-r,r)-2*D1*l1)/L[i];
            I R(edge[i].l,edge[i+1].h);
            at[i].x=at[i].x.cross(R/E);
            I rem=factor*(l1*D+2*L[i]*D1+R*D2);
            I Rm=edge[i]+.5*h*L[i];
            I Jm=J+.5*h*R*D;
            if(i){
                I u=E*Jm/sq(Rm);
                I v1=(at[i].w-2*at[i].n)*L[i]/R;
                at[i].n=at[i].n.cross(u.grow(.5*h*v1.mag()));
            }
            J=J+h*Rm*m.dot(table[i])/lm[i]+rem;
        }
    }
    // Differentiate n at fixed v, using the movement of the inverse label.
    VF variation(const VF& dL,const VF& dM)const{
        int n=L.size();
        VF dK(n),s(n);
        Mean avg,product;
        for(int i=0;i<n;i++)dK[i]=avg.average(dL[i],i);
        I dE=avg.edge;
        for(int i=0;i<n;i++){
            I D=M[i]/L[i],dD=(dM[i]-D*dL[i])/L[i];
            I der=product.average(dK[i]*D+K[i]*dD,i,true);
            auto [x,w,v]=at[i];
            s[i]=(w-v)*dE/E-w*dK[i]/K[i]+E*der/sq(K[i]);
        }
        return s;
    }
    // Log chord with signed response. Prefix variation in log L has
    // coefficient A(y)-B(s) after integration by parts.
    void contract(const VF& dl,const VF& dm,VF& error)const{
        constexpr int blocks=512;
        int n=L.size();
        VF a(n),b(blocks),suffix(n),mass(blocks,I(0));
        I post=0,integral=0;
        Mean mu;
        for(int i=n-1;i>=0;i--){
            post=post+I(dl[i].mag())/n;
            suffix[i]=post;
        }
        for(int i=0;i<n;i++){
            auto [x,w,v]=at[i];
            int j=i/(n/blocks);
            I jump=M[i]/(L[i]*n);
            I P=integral.hull(integral+jump);
            integral=integral+jump;
            I t=P+x*w;
            b[j]=i%(n/blocks)?b[j].hull(t):t;
            mass[j]=mass[j]+I(dl[i].mag())/n;
            a[i]=P-x*((1-x)*w+x*v);
        }
        for(int i=0;i<n;i++){
            I em=E*mu.average(K[i]*dm[i]/L[i],i,true)/sq(K[i]);
            auto [x,w,v]=at[i];
            if(x.l<.08)continue;
            double total=0;
            for(int j=0;j<=i/(n/blocks);j++)
                total+=(a[i]-b[j]).mag()*mass[j].h;
            I charge=I(total)/(sq(x)*E)+I((w-v).mag())*suffix[i]/E;
            error[i]=error[i].cross(em.grow(charge.h));
        }
    }
    template<class F>
    VF project(int count,int kind,F fn)const{
        VF out;
        int begin=0;
        for(int k=0;k<=count;k++){
            I slab=kind?I(rat(count+9*k,10*count).l,rat(count+9*min(count,k+1),10*count).h)
                        :I(rat(k,10*count).l,rat(min(k+1,count),10*count).h);
            while(begin<int(at.size())&&at[begin].x.h<slab.l)begin++;
            int i=begin;
            check(i<int(at.size())&&at[i].x.l<=slab.h,"missing inverse label");
            I b=fn(i);
            for(i++;i<int(at.size())&&at[i].x.l<=slab.h;i++)b=b.hull(fn(i));
            out.push_back(b);
        }
        return out;
    }
};
struct Report{
    int steps=0,retries=0;
    double E=0, alpha=0, coreGap=0,minS=1,minH=1,absq=0;
    I outerS{},outerJ{},outerV{},outerq{};
};
struct Input{
    Field l,m;
    // Absolute envelope for log-density, then scalar absolute error.
    double z[512],e[512];
};
struct Restart{
    VF w,n;
    I corner;
    Restart(const Input& f,const vector<Curve>& tab,int bins,Report& stats){
        int size=tab.size();
        Chord c(size),p(size),u(size);
        VF dl(size),dm(size);
        f.l.values(tab,c.L,p.L,dl);
        f.m.values(tab,c.M,p.M,dm);
        c.compute();p.compute();
        c.tight_center(tab,f.l.p[0],f.m.p[0]);
        VF dp=p.variation(dl,dm);
        for(int i=0;i<size;i++){
            int cell=i/(size/512);
            double z=f.z[cell],e=f.e[cell];
            check(0<=z&&z<.01&&0<=e&&e<.01,"error budgets");
            u.L[i]=p.L[i]*exponential(I(-z,z));
            u.M[i]=p.M[i].grow(e);
            dl[i]=u.L[i]*I(-z,z);
            dm[i]=I(-e,e);
        }
        u.compute();
        // The average of T_j(2y-1) is 1/(1-j^2) for even j, zero otherwise.
        I integral=0;
        for(int j=0;j<=8;j++){
            I term=f.l.p[j].c[0];
            for(int k=2;k<deg;k+=2)term=term-f.l.p[j].c[k]/(k*k-1);
            integral=j?integral.grow(term.mag()):term;
        }
        double zmax=*max_element(f.z,f.z+512);
        stats.E=u.E.cross(integral*exponential(I(-zmax,zmax))).l;
        VF du=u.variation(dl,dm);
        u.contract(dl,dm,du);
        w=u.project(core,0,[&](int i){return u.at[i].w;});
        VF nc=u.project(core,0,[&](int i){return u.at[i].n;});
        I depth=0,total=0;
        for(int i=core-1;i>=0;i--){
            I next=depth+rat(2*i+1,100*core*core)*sq(nc[i]);
            total=total+exponential(I(-next.h,-depth.l));
            depth=next;
        }
        corner=logarithm(4*core/total);
        n=c.project(bins,1,[&](int i){return c.at[i].n;});
        VF phase=p.project(bins,1,[&](int i){return dp[i];});
        VF err=u.project(bins,1,[&](int i){return du[i];});
        VF all=u.project(bins,1,[&](int i){return u.at[i].n;});
        for(int k=0;k<=bins;k++)
            n[k]=all[k].cross(n[k].grow(phase[k].mag()+err[k].mag()));
    }
};
static VF seam(const VF& w, Report& stats){
    I a=rat(1,10),Z=rat(57,1000);
    I init=w[0];
    for(I v:w)init=init.hull(v);
    I trial=init,force=0,gMax=0;
    for(int i=0;;i++){
        check(i<32&&trial.mag()<15,"core exit");
        I U=trial.grow(.001),k=U*.5;
        gMax=exponential(sq(a*k));
        I D=I(0,1)*rat(2,3)*gMax*sq(k);
        I G(inv(gMax).l,gMax.h);
        force=D*(2*U-3*k)+2*G*k*sq(k);
        I image=init+I(0,1)*Z*(a-Z*.5)*force;
        if(image.inside(U)){
            stats.alpha=(sq(a)*D).h;
            check(stats.alpha<1,"core speed");
            stats.coreGap=min(-(-image.l+U.l),-(image.h-U.h));
            break;
        }
        trial=trial.hull(image);
    }
    I weight(inv(1+(gMax-1)/I(3)).l,1);
    VF trace;
    for(int i=0;i<times;i++){
        I z=Z*I(i/double(times),(i+1)/double(times)),H=a-z;
        I low=H/a,high=exponential((1-I(stats.alpha))*logarithm(low));
        I accum=0;
        for(int j=0;j<core;j++){
            I y(j/double(core),(j+1)/double(core));
            I foot=inside_unit(1-(1-y)*I(low.l,high.h));
            int start=max(0,int(foot.l*core)-1);
            int stop=min(core-1,int(foot.h*core));
            I field=w[start];
            for(int k=start+1;k<=stop;k++)field=field.hull(w[k]);
            field=field+I((y*z*(H+z*.5)).l,(z*(H*y+z*.5)).h)*force;
            accum=accum+rat(2*(core-j)-1,2*core*core)*weight*field;
        }
        trace.push_back(accum);
    }
    return trace;
}
struct Edge{
    I h,z,b;
    Edge increment(const Edge& d,I width) const{
        return {h+width*d.h,z+width*d.z,b+width*d.b};
    }
};
struct Box{
    I s,j,v,q;
    Box increment(const Box& d,I dt)const{
        return {s+dt*d.s,j+dt*d.j,v+dt*d.v,q+dt*d.q};
    }
    bool strict(const Box& x)const{
        return s.inside(x.s)&&j.inside(x.j)&&v.inside(x.v)&&q.inside(x.q);
    }
    Box grow(double f)const{
        auto a=[&](I x){return x.grow(f*(1+x.mag()));};
        return {a(s),a(j),a(v),a(q)};
    }
};
static void sweep(const VF& n,I corner,const VF& trace,int steps,Report& out,bool test=false){
    int bins=int(n.size())-1;
    vector<Box> row(bins+1),prev(bins+1);
    I dv=rat(9,10*bins),dt=rat(57,1000*steps);
    I partial(0,dv.h),elapsed(0,dt.h),q=corner;
    for(int i=0;i<=bins;i++){
        I v=I(rat(bins+9*i,10*bins).l,rat(bins+9*min(i+1,bins),10*bins).h);
        I dq=i==bins?I(0):rat(18*bins+81*(2*i+1),100*bins*bins)*sq(n[i]);
        I q1=q+dq;
        row[i]={sq(v),v,v*n[i],q.hull(q1)};
        q=q1;
    }
    for(int step=0;step<steps;step++){
        int index=step*times/steps;
        check((step+1)*times<=(index+1)*steps,"seam time partition");
        I H=rat(1,10)-I(step,step+1)*dt,p=trace[index];
        Edge edge{H,H*p,-2*H*sq(p)};
        for(int i=0;i<=bins;i++){
            auto& r=row[i];
            I width=i==bins?I(0):partial;
            Box trial=step?prev[i].grow(.01):Box{0,0,0,0};
            for(int attempt=0;;attempt++){
                check(attempt<6,"slope failure");
                Box y=r.increment(trial,elapsed);
                check(y.s.l>0&&y.q.mag()<8&&edge.h.l>0,"annulus bounds");
                I e=.25*exponential(y.q),invS=inv(y.s);
                I h=edge.h+width*e;
                I dz=h*y.v*invS;
                I zz=edge.z+width*dz;
                I db=2*invS*(e-h*y.j*invS-2*zz*y.v);
                I b=edge.b+width*db;
                Box next{-2*h,-e,-zz*y.j*invS,b};
                if(next.strict(trial)){
                    prev[i]=next;
                    if(i<bins)edge=edge.increment({e,dz,db},dv);
                    r=r.increment(next,dt);
                    out.minS=min(out.minS,y.s.l);
                    out.minH=min(out.minH,h.l);
                    out.absq=max(out.absq,y.q.mag());
                    break;
                }
                trial=next.grow(.002*(1<<attempt));
                out.retries++;
            }
        }
        out.steps++;
        if(!test && row[bins].j.h<0)break;
    }
    auto last=row[bins];
    out.outerS=last.s;out.outerJ=last.j;out.outerV=last.v;out.outerq=last.q;
    check(last.s.l>0,"endpoint radius");
}
static Report solve(const Input& f,const vector<Curve>& tab,int bins,int steps){
    Report out;
    Restart launch(f,tab,bins,out);
    VF trace=seam(launch.w,out);
    sweep(launch.n,launch.corner,trace,steps,out);
    return out;
}
static void print(const Report& x){
    cout<<x.steps<<" "<<x.retries<<" "<<setprecision(17)
        <<x.E<<" "<<x.alpha<<" "<<x.coreGap<<" "<<x.minS<<" "
        <<x.minH<<" "<<x.absq;
    for(I a:{x.outerS,x.outerJ,x.outerV,x.outerq}){
        check(a.valid(),"invalid endpoint");
        cout<<" "<<a.l<<" "<<a.h;
    }
    cout<<endl;
}
#ifndef TEST_DRIVER
int main(int argc,char** argv){
    check(argc==4,"usage: crossing labels bins steps");
    int count=stoi(argv[1]),bins=stoi(argv[2]),steps=stoi(argv[3]);
    check(512<=count&&count<=65536&&!(count&(count-1))&&bins>=8&&bins<=4096&&
          steps>0&&steps<=65536&&steps%times==0,"grid dimensions");
    prepare();
    auto tab=labels(count);
    finish();
    static_assert(sizeof(Input)==(2*9*193*2+1024)*8);
    Input f;
    while(cin.read(reinterpret_cast<char*>(&f),sizeof(f))){
        prepare();
        try{
            for(auto g:{&f.l,&f.m})for(auto &u:g->p)for(auto x:u.c)check(x.valid(),"invalid input");
            auto out=solve(f,tab,bins,steps);
            finish();
            print(out);
        }catch(const runtime_error& e){
            finish();
            cout<<"FAIL "<<e.what()<<endl;
        }
    }
    check(cin.eof()&&cin.gcount()==0,"truncated input");
}
#endif
