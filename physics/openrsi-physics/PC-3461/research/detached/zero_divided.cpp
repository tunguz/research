// Order-zero radial derivative for negative initial curvature. See zero_divided.md.
// Reuse the binary64 intervals, Taylor columns and product error bounds.
#define PC3461_FACE_LIBRARY
#include "../../verify_tail_faces.cpp"
#include <utility>
#include <cstring>
namespace orderzero {
#ifdef PC3461_FIXED_K
constexpr bool radial=false, bracket=false;
constexpr double maxK=.027499;
bool corner=true;
#else
constexpr bool radial=true;
constexpr double maxK=.02777;
bool corner=false, bracket=false;
#endif
using Columns=std::array<double,9>;
struct Widths { Columns r{},s{}; };
struct T {
  double x = 0;
  Columns v{};
  double r = 0, d = 0;   // state and tangent errors
  double yr = 0, yd = 0; // max deviations
  double z = 0;          // max state
  void bounds(const Columns &rr, const Columns &ss) {
    double a = r, b = d;
    for (int i = 0; i < 9; i++) {
      a += abs(v[i]) * rr[i];
      b += abs(v[i]) * ss[i];
    }
    yr = wide(a);
    yd = wide(b);
    z = wide(yr + abs(x));
  }
};

// Linear combinations of terms and products. Also accumulate absolute
// sums z, yd before applying the final rounding allowances.
struct Acc {
  double x = 0;
  Columns v{};
  double r = 0, d = 0, z = 0, yd = 0;
  void prod(const T &a, const T &b) {
    x += a.x * b.x;
    for (int i = 0; i < 9; i++)
      v[i] += a.x * b.v[i] + a.v[i] * b.x;
    r += abs(a.x) * b.r + abs(b.x) * a.r + a.yr * b.yr;
    d += abs(a.x) * b.d + abs(b.x) * a.d + a.yr * b.yd + a.yd * b.yr;
    z += a.z * b.z;
    yd += a.z * b.yd + a.yd * b.z;
  }
  void add(double k, const Acc &a) {
    x += k * a.x;
    for (int i = 0; i < 9; i++)
      v[i] += k * a.v[i];
    double w = abs(k);
    r += w * a.r;
    d += w * a.d;
    z += w * a.z;
    yd += w * a.yd;
  }
  void add(double k, const T &a) {
    x += k * a.x;
    for (int i = 0; i < 9; i++)
      v[i] += k * a.v[i];
    double w = abs(k);
    r += w * a.r;
    d += w * a.d;
    z += w * a.z;
    yd += w * a.yd;
  }
  void add(double c) {
    x += c;
    z += abs(c);
  }
  T finish(double f, const Widths &u) const {
    T a;
    a.x = f * x;
    for (int i = 0; i < 9; i++)
      a.v[i] = f * v[i];
    a.r = wide(f * (r + z * 0x1p-40));
    a.d = wide(f * (d + yd * 0x1p-40));
    a.bounds(u.r, u.s);
    return a;
  }
};
using X=std::array<T,5>;
using Rad=std::array<double,5>;
struct Axis {I g,q,w;};
struct Series {
    Widths p{};
    T make(I a,I d,int j=-1) {
        T t; t.x=a.x;t.r=a.r;t.v[3]=d.x;t.d=d.r;
        if(j>=0)t.v[j]=1;
        t.bounds(p.r,p.s);return t;
    }
    T plus(T a,double c,T b) {
        Acc v;v.add(1,a);v.add(c,b);return v.finish(1,p);
    }
    T prod(T a,T b) {
        Acc v;v.prod(a,b);return v.finish(1,p);
    }
    T mul(double f,T a) {
        Acc v;v.add(f,a);return v.finish(1,p);
    }
    T amp{};
#ifdef PC3461_FACE_SLOPE
    // Auxiliary log(32 sqrt(Q)) and its variation for the K=0 slope proof.
    I lg{}, dlg{};
#endif
    template<int m> X initial(Axis ax) {
        auto [g,q,w]=ax;
        I a=g-I(3)/14,b=q-I(4)/11;
        return initialDir<m>(ax,radial?I(0):g*(1-g)*a,radial?I(0):q*(1-q)*b,
                             radial?w/16:-.5*w*((1-g)*a+(1-2*q)*b));
    }
    template<int m> X initialDir(Axis ax,I dg,I dq,I dw
#ifdef PC3461_SLOPE_STRIP
                                  ,I offset=0,double sg=0,double sq=0
#endif
                                  ) {
        auto [g,q,w]=ax;
        p.r={g.r,q.r,w.r,0};p.s={0,0,0,1};
        T G=make(g.x,dg,0),Q=make(q.x,dq,1);
        T W=make(w.x,dw,2),one=make(1,0);
#ifdef PC3461_SLOPE_STRIP
        W=make(I(w.x)+offset,dw,2);
        W.v[0]=sg;W.v[1]=sq;W.bounds(p.r,p.s);
#endif
        T P=prod(plus(one,-1,Q),W),tmp=mul(2,plus(one,-1,G));
        T A=plus(P,-1,prod(tmp,G)),D=plus(prod(W,Q),-1,prod(tmp,plus(P,-1,G)));
#ifdef PC3461_FACE_SLOPE
        if(m != 22 || !(G.z<1.01 && A.z<6 && D.z<51 &&
             G.yd<1 && A.yd<20 && D.yd<80))throw Bad{};
        bool smallJet=G.z<.51 && A.z<.7 && D.z<1.8 && A.yd<1 && D.yd<1;
#else
        if(!(G.z<.51 && A.z<6 && D.z<51 &&
             G.yd<1 && A.yd<20 && D.yd<80))throw Bad{};
        if(m==12 && !(A.z<.7&&D.z<1.8&&A.yd<1&&D.yd<1)) throw Bad{};
#endif
        amp=D; D=one;
        // Regular series in t=Q/R^2. Divide d,e by the constant initial amplitude.

        constexpr double cut=32,t=1./(cut*cut);
        X c[m+1]{};
        c[0]={G,A,D,mul(-10./3,D),plus(mul(6,G),-2,one)};
        for(int i=0;i<m;i++){
            Acc h[4]{};
            h[0].add(1,c[i][1]);h[1].prod(amp,c[i][2]);
            for(int j=0;j<=i;j++){
                auto &x=c[j], &y=c[i-j];
                for(int k=0;k<4;k++) {
                    if(!j&&!k) continue;
                    Acc f;f.prod(y[4],x[k]);h[k].add(2*j+k,f);
                }
                h[2].prod(y[0],x[3]);
            }
            for(int k=0;k<3;k++)c[i+1][k]=h[k].finish(t/(i+1),p);
            Acc f;f.add(t,h[3]);f.add(-10,c[i+1][2]);
            c[i+1][3]=f.finish(1./(i+4),p);
            c[i+1][4]=mul(6,c[i+1][0]);
        }
        X x{};double scale[]={1,1./cut,t,-t/cut};
        for(int i=0;i<4;i++) {
            Acc h;
            for(int j=0;j<=m;j++)h.add(scale[i],c[j][i]);
            T y=h.finish(1,p);
#ifdef PC3461_FACE_SLOPE
            double e=abs(scale[i])*(smallJet?0x1p-64:0x1p-32);
            y.r=up(y.r+e);y.d=up(y.d+(smallJet?32:256)*e);y.bounds(p.r,p.s);
#else
            double e=abs(scale[i])*(m==12?0x1p-34:0x1p-32);
            y.r=up(y.r+e);y.d=up(y.d+(m==12?32:256)*e);y.bounds(p.r,p.s);
#endif
            x[i+(i>=2)]=y;
        }

#ifdef PC3461_FACE_SLOPE
        // H d(log R)/dt = C. Coefficients include powers of the cut time.
        T logR[m+1]{};
        Acc sum;
        for(int i=0;i<m;i++){
            Acc h;
            h.add(1,c[i][4]);
            for(int j=1;j<=i;j++){
                Acc term;
                term.prod(logR[j],c[i-j][4]);
                h.add(2*j,term);
            }
            logR[i+1]=h.finish(t/(i+1),p);
            sum.add(1,logR[i+1]);
        }
        T ell=sum.finish(1,p);
        lg=I(ell.x,up(ell.yr+(smallJet?0x1p-64:0x1p-32)));
        dlg=I(ell.v[3],up(ell.d+(smallJet?0x1p-59:0x1p-24)));
#endif
        x[2]=make(cut,0);
        int order[5]={3,0,2,1,4};
        for(int k=0;k<5;k++) x[order[k]].v[k+4]=1;
        change(x);
        return x;
    }
    // Orthonormalise the five propagated error columns in scaled coordinates.
    // Compute radii with the actual basis, enclosing the inverse by a residual test.
    void change(X& x){
#ifdef PC3461_TWO_SCALED
        // Smaller weights for the divided mode near the order-two return.
        // All scale changes are powers of two. See order_two/pos_flux.md.
        constexpr double sc[]={4,4,1,.25,.0625};
#else
        constexpr double sc[]={4,4,1,4,.5};
#endif
        Rad q[5]{},b[5]{};
        for(int i=0;i<5;i++){
            for(int j=0;j<5;j++)q[i][j]=b[i][j]=x[j].v[i+4]*sc[j];
            for(int k=0;k<i;k++) {
                double d=0;for(int j=0;j<5;j++)d+=q[i][j]*q[k][j];
                for(int j=0;j<5;j++)q[i][j]-=d*q[k][j];
            }
            double z=0;for(double y:q[i])z+=y*y;
            if(!(z>1.e-12 && z<1.e8))throw Bad{};
            for(double& y:q[i]) {
                y/=std::sqrt(z);
                if(y!=0 && abs(y)<0x1p-500)throw Bad{};
            }
        }
        Rad r{},d{};
        double defect=0,mr=0,md=0;
        for(int i=0;i<5;i++){
            double l=0;
            for(int k=0;k<5;k++) {
                double a=0,aa=0,bq=0,bb=0;
                for(int j=0;j<5;j++){
                    double v=q[i][j]*b[k][j],w=q[i][j]*q[k][j];
                    a+=v;aa+=abs(v);bq+=w;bb+=abs(w);
                }
                l+=abs(bq-(i==k))+0x1p-43*(1+bb);
                double c=abs(a)+0x1p-43*aa;
                r[i]+=c*p.r[k+4];d[i]+=c*p.s[k+4];
            }
            defect=max(defect,wide(l));
            for(int j=0;j<5;j++){
                r[i]+=abs(q[i][j])*sc[j]*x[j].r;
                d[i]+=abs(q[i][j])*sc[j]*x[j].d;
            }
            mr=max(mr,wide(r[i]));md=max(md,wide(d[i]));
        }
        if(!(defect<.1))throw Bad{};
        for(int i=0;i<5;i++){
            p.r[i+4]=wide(r[i]+2*defect*mr);
            p.s[i+4]=wide(d[i]+2*defect*md);
            if(!(p.r[i+4]<1e15 && p.s[i+4]<1e15))throw Bad{};
            for(int j=0;j<5;j++)x[j].v[i+4]=q[i][j]/sc[j];
        }
        for(auto &a:x){a.r=a.d=0;a.bounds(p.r,p.s);}
    }
    struct Positive {
        Rad x{},y{};
        void add(const X& z) {
            for(int i=0;i<5;i++) {x[i]+=z[i].z;y[i]+=z[i].yd;}
        }
        void lin(const Positive& a,const T& amp) {
            for(int k=0;k<2;k++) {
                auto &s=k?y:x;auto &t=k?a.y:a.x;
                s[0]+=t[1];s[1]+=amp.z*t[3]+(k?amp.yd*a.x[3]:0);s[2]+=6*t[0];s[4]+=10*t[3];
            }
        }
        void bil(const Positive& a,const Positive& b) {
            auto term=[&](int i,int j,int l,double k){
                x[i]+=k*a.x[j]*b.x[l];
                y[i]+=k*(a.y[j]*b.x[l]+a.x[j]*b.y[l]);
            };
            term(1,2,1,.5);term(2,2,2,.5);term(3,2,3,1);term(3,0,4,1);term(4,2,4,1.5);
        }
        void grow(double f){
            for(int i=0;i<5;i++){x[i]=wide(f*x[i]);y[i]=wide(f*y[i]);}
        }
        bool covers(const Positive& o){
            for(int i=0;i<5;i++)if(x[i]<o.x[i]||y[i]<o.y[i])return false;
            return true;
        }
    };
    X step(const X& z,double h) {
        constexpr int N=14;
        X c[N+1]{}; c[0]=z;
        for(int i=0;i<N;i++){
            Acc ra,rr,ru,gv,rv;
            for(int j=0;j<=i;j++){
                auto &x=c[j], &y=c[i-j];
                ra.prod(x[2],y[1]);rr.prod(x[2],y[2]);ru.prod(x[2],y[3]);
                gv.prod(x[0],y[4]);rv.prod(x[2],y[4]);
            }
            auto &x=c[i];
            Acc f[5];
            f[0].add(1,x[1]);f[1].add(.5,ra);f[1].prod(amp,x[3]);
            f[2].add(6,x[0]);if(!i)f[2].add(-2);f[2].add(-.5,rr);
            f[3].add(1,ru);f[3].add(-1,gv);f[4].add(10,x[3]);f[4].add(-1.5,rv);
            for(int k=0;k<5;k++)c[i+1][k]=f[k].finish(h/(i+1),p);
        }
        Positive all,tail,top;
        top.add(c[N]);tail.lin(top,amp);
        for(int j=0;j<=N;j++){
            Positive a;a.add(c[j]);all.add(c[N-j]);tail.bil(a,all);
        }
        all.grow(1);tail.grow(1);
        Positive e=tail;e.grow(1.25*h/(N+1));
        for(int k=0;;k++){
            auto f=tail;
            f.lin(e,amp);f.bil(all,e);f.bil(e,all);f.bil(e,e);f.grow(h/(N+1));
            if(e.covers(f)) break;
            if(k==10) throw Bad{};
            e=f;e.grow(1.25);
        }
#ifdef PC3461_FACE_SLOPE
        I integral(0),diff(0);
        for(int j=0;j<=N;j++){
            const T &r=c[j][2];
            double err=r.d;
            for(int i=4;i<9;i++)err+=abs(r.v[i])*p.s[i];
            integral=integral+I(r.x,r.yr)/(j+1);
            diff=diff+I(r.v[3],wide(err))/(j+1);
        }
        lg=lg+(h*.5)*(integral+I(0,e.x[2]));
        dlg=dlg+(h*.5)*(diff+I(0,e.y[2]));
#endif
        X y;
        for(int i=0;i<5;i++){
            Acc s;for(int j=0;j<=N;j++)s.add(1,c[j][i]);
            T a=s.finish(1,p);
            a.r=up(a.r+e.x[i]);a.d=up(a.d+e.y[i]);a.bounds(p.r,p.s);
            if(!(a.z<1e15 && a.yd<1e15))throw Bad{};
            y[i]=a;
        }
        change(y);return y;
    }
};
enum {OPEN=0,BOUND,ESCAPE,NODE,END,HIT};
struct Check: Series {
    long steps=0;
    bool debug=false;
    int test(Axis ax) {
        try {
            auto [g,q,w]=ax;
            I P=(1-q)*w,D=q*w;
            if((2*g*q*(1-q)*w*w).lo()>maxK||(8*g*g*P).lo()>1||
               (g/2+3*P/16+D/48).lo()>1)return BOUND;
            if((D-2*(1-g)*(P-g)).lo()>0)return BOUND;
            X x;
            try{x=initial<12>(ax);}catch(Bad&){x=initial<22>(ax);}
            for(int k=0;k<150;k++){
                steps++;
                I s[5],d[5];
                for(int j=0;j<5;j++){
                    s[j]=I(x[j].x,x[j].yr);
                    double yd=x[j].d;
                    for(int k=4;k<9;k++)yd+=abs(x[j].v[k])*p.s[k];
                    d[j]=I(x[j].v[3],wide(yd));
                }
                auto [G,A,r,u,v]=s;
                auto [dg,da,dr,du,dv]=d;
                if(debug)printf("%d G %.4g +-%.2g r %.4g +-%.2g u %.4g +-%.2g v %.4g +-%.2g dv %.4g +-%.2g\n",k,G.x,G.r,r.x,r.r,u.x,u.r,v.x,v.r,dv.x,dv.r);
                if(G.lo()>=1||G.hi()<=0)return ESCAPE;
                // Only for the W>0 orientation of a non-affine order-zero profile.
                // The proof of this additional gate is given in zero_peak.md.
                if(corner && G.lo()>.996 && r.lo()>2.78 && r.hi()<2.8284 && A.lo()>0)
                    return ESCAPE;
                if(v.hi()<=0)return NODE;
                if(r.hi()<=-3) {
                    I val=-r*v-I(-4,2)*u;
                    if(val.lo()>0||val.hi()<0||u.lo()>=0)return END;
                }
                if(r.hi()<=-4) {
                    I b=-r,H(-3.5,.5);
                    I val=b*v-H*u;
                    if(val.lo()>0||val.hi()<0||u.lo()>=0)return END;
                    I c(amp.x,amp.yr),dc(amp.v[3],amp.d);
                    if((b*A).mag()<2 && (b*b*c*u).mag()<3) {
                        I shift=dr/(2-6*G+r*r*.5);
                        dg=dg+shift*A;da=da+shift*(r*A*.5+c*u);
                        du=du+shift*(r*u-G*v);dv=dv+shift*(10*u-1.5*r*v);
                        double z=max(dg.mag(),max((b*da/8).mag(),(b*b*(c*du+dc*u)/20).mag()));
                        I lhs=b*dv-H*du;
                        if(debug)printf("tangent %.5g +-%g rhs %.5g\n",lhs.x,lhs.r,12*u.mag()*z);
                        if((lhs+I(12)*u.mag()*I(z)).hi()<0)return HIT;
                    }
                    return OPEN;
                }
                if(r.r>3||G.r>.4||v.r>80||u.r>50)return OPEN;
                double h=.32/(1+.6*abs(r.x)+.4*abs(A.x)+.4*G.x);
                if(!(h>0 && h<1))throw Bad{};
                x=step(x,h);
            }
        }catch(Bad&){}
        return OPEN;
    }
};
}

struct Stats : orderzero::Check {
    long count[6]{};
    int depth=0;
    void cover(orderzero::Axis a,int n=0) {
        using namespace orderzero;
        int b=test(a);
        if(bracket && b==HIT)b=OPEN;
        count[b]++;depth=max(depth,n);
        if(b!=OPEN)return;
        if(n>=(corner?48:33)){
            printf("FAILED g%.16g q%.16g w%.16g\n",a.g.x,a.q.x,a.w.x);
            debug=true;
            test(a);
            std::exit(1);
        }
        I& x=(a.q.r>=2*a.g.r && a.q.r>=a.w.r)?a.q:(a.w.r>=2*a.g.r?a.w:a.g);
        // Exact dyadic bisection, retaining both endpoints.
        double l=x.x-x.r,r=x.x+x.r;
        x.r/=2;x.x-=x.r;
        assert(x.x-x.r==l && (x.x+2*x.r)+x.r==r);
        cover(a,n+1);
        x.x+=2*x.r;cover(a,n+1);
    }
};


void run(int g0,int g1,int q0,int q1,int jobs){
    using namespace orderzero;
    assert(0<=g0 && g0<g1 && g1<=64 && 0<=q0 && q0<q1 && q1<=86);
    std::vector<Axis> work;
    for(int i=g0;i<g1;i++)
        for(int j=q0;j<q1;j++)
            for(int k=0;k<54;k++){
                if(bracket && k>=24 && k<27)continue;
                I w=k<48?I((k+.5)/32,1./64):k<53?I(1.5+(k+.5-48)/2,1./4):I(10,6);
                work.push_back(Axis{I((i+.5)/128,1./256),I((j+.5)/128,1./256),w});
            }
    std::vector<Stats> stats(work.size());
    std::atomic_size_t index{0};
    std::vector<std::thread> pool;
    for(int i=0;i<jobs;i++)pool.emplace_back([&]{
        checkEnvironment();
        for(;;){
            auto j=index++;
            if(j>=work.size())return;
            stats[j].cover(work[j]);
        }
    });
    for(auto& t:pool)t.join();
    Stats total;
    for(auto& z:stats){
        for(int j=0;j<6;j++)total.count[j]+=z.count[j];
        total.steps+=z.steps;total.depth=max(z.depth,total.depth);
    }
    auto c=total.count;
    assert(c[1]+c[2]+c[3]+c[4]+c[5]==long(work.size())+c[0]);
    printf("PASS %2d %2d %2d %2d %6zu %7ld %6ld %5ld %6ld %7ld %7ld %2d %10ld\n",
        g0,g1,q0,q1,work.size(),c[0],c[1],c[2],c[3],c[4],c[5],total.depth,total.steps);
    fflush(stdout);
}

#ifndef PC3461_FIXED_K
int main(int argc,char**argv){
    using namespace orderzero;
    checkEnvironment();
    int jobs=argc==3?atoi(argv[2]):16;
    assert(jobs>0 && jobs<=32 && argc<=3);
    const char* group=argc==1?"all":argv[1];
    bool all=std::strcmp(group,"all")==0;
    bool outside=std::strcmp(group,"outside")==0;
    bool special=std::strcmp(group,"special")==0;
    assert(all || outside || special);
    puts("      g0 g1 q0 q1  boxes  splits bounds    G      v     cap tangent depth checks");
    if(all || outside){
        puts("radial");
        int g[]={64,48,40,32,24,16,8,4,2,1};
        for(int i=1;i<10;i++)run(g[i],g[i-1],0,86,jobs);
        int low[]={1,16,24,32,36,40,42,44};
        for(int i=1;i<8;i++)run(0,1,low[i-1],low[i],jobs);
        int high[]={86,73,68,65,62,60,58};
        for(int i=1;i<7;i++)run(0,1,high[i],high[i-1],jobs);
    }
    if(all || special){
        puts("radial with peak exclusion");
        corner=true;
        run(0,1,0,1,jobs);
        corner=false;
        puts("strict exclusions outside w in [24,27]/32");
        bracket=true;
        run(0,1,44,62,jobs);
    }
    return 0;
}
#endif
