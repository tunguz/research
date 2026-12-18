// Order-zero fixed-K directional derivative. See zero_interval.md.
// Reuse the binary64 intervals, Taylor columns and product error bounds.
#define PC3461_FACE_LIBRARY
#include "../../verify_tail_faces.cpp"
#include <utility>
namespace orderzero {
bool radial=false;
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
    template<int m> X initial(Axis ax) {
        auto [g,q,w]=ax;
        I a=g-I(3)/14,b=q-I(4)/11;
        return initialDir<m>(ax,radial?I(0):g*(1-g)*a,radial?I(0):q*(1-q)*b,
                             radial?w/16:-.5*w*((1-g)*a+(1-2*q)*b));
    }
    template<int m> X initialDir(Axis ax,I dg,I dq,I dw,double wg=0,double wq=0) {
        auto [g,q,w]=ax;
        p.r={g.r,q.r,w.r,0};p.s={0,0,0,1};
        T G=make(g.x,dg,0),Q=make(q.x,dq,1);
        T W=make(w.x,dw,2),one=make(1,0);
        W.v[0]=wg;W.v[1]=wq;W.bounds(p.r,p.s);
        T P=prod(plus(one,-1,Q),W),tmp=mul(2,plus(one,-1,G));
        T A=plus(P,-1,prod(tmp,G)),D=plus(prod(W,Q),-1,prod(tmp,plus(P,-1,G)));
        if(!(G.z<.51 && A.z<6 && D.z<51 &&
             G.yd<1 && A.yd<20 && D.yd<80))throw Bad{};
        if(m==12 && !(A.z<.7&&D.z<1.8&&A.yd<1&&D.yd<1)) throw Bad{};
        // Regular series in t=Q/R^2, physical d,e with no division by d.

        constexpr double cut=32,t=1./(cut*cut);
        X c[m+1]{};
        c[0]={G,A,D,mul(-10./3,D),plus(mul(6,G),-2,one)};
        for(int i=0;i<m;i++){
            Acc h[4]{};
            h[0].add(1,c[i][1]);h[1].add(1,c[i][2]);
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
            double e=abs(scale[i])*(m==12?0x1p-34:0x1p-32);
            y.r=up(y.r+e);y.d=up(y.d+(m==12?32:256)*e);y.bounds(p.r,p.s);
            x[i+(i>=2)]=y;
        }

        x[2]=make(cut,0);
        int order[5]={3,0,2,1,4};
        for(int k=0;k<5;k++) x[order[k]].v[k+4]=1;
        change(x);
        return x;
    }
    // Orthonormalise the five propagated error columns in scaled coordinates.
    // Compute radii with the actual basis, enclosing the inverse by a residual test.
    void change(X& x){
        constexpr double sc[]={4,4,1,4,.5};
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
        void lin(const Positive& a) {
            for(int k=0;k<2;k++) {
                auto &s=k?y:x;auto &t=k?a.y:a.x;
                s[0]+=t[1];s[1]+=t[3];s[2]+=6*t[0];s[4]+=10*t[3];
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
    X step(const X& z,double h,I* logSlope=nullptr) {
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
            f[0].add(1,x[1]);f[1].add(.5,ra);f[1].add(1,x[3]);
            f[2].add(6,x[0]);if(!i)f[2].add(-2);f[2].add(-.5,rr);
            f[3].add(1,ru);f[3].add(-1,gv);f[4].add(10,x[3]);f[4].add(-1.5,rv);
            for(int k=0;k<5;k++)c[i+1][k]=f[k].finish(h/(i+1),p);
        }
        Positive all,tail,top;
        top.add(c[N]);tail.lin(top);
        for(int j=0;j<=N;j++){
            Positive a;a.add(c[j]);all.add(c[N-j]);tail.bil(a,all);
        }
        all.grow(1);tail.grow(1);
        Positive e=tail;e.grow(1.25*h/(N+1));
        for(int k=0;;k++){
            auto f=tail;
            f.lin(e);f.bil(all,e);f.bil(e,all);f.bil(e,e);f.grow(h/(N+1));
            if(e.covers(f)) break;
            if(k==10) throw Bad{};
            e=f;e.grow(1.25);
        }
        if(logSlope){
            I integral(0);
            for(int j=0;j<=N;j++) {
                const T &r=c[j][2];
                double err=r.d;
                for(int i=4;i<9;i++)err+=abs(r.v[i])*p.s[i];
                integral=integral+I(r.v[3],wide(err))/(j+1);
            }
            *logSlope=*logSlope+(h*.5)*(integral+I(0,e.y[2]));
        }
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
            if((2*g*q*(1-q)*w*w).lo()>.02777||(8*g*g*P).lo()>1||
               (g/2+3*P/16+D/48).lo()>1)return BOUND;
            if((D-2*(1-g)*(P-g)).lo()<=0)return OPEN;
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
                if(v.hi()<=0)return NODE;
                if(r.hi()<=-3) {
                    I val=-r*v-I(-4,2)*u;
                    if(val.lo()>0||val.hi()<0||u.lo()>=0)return END;
                }
                if(r.hi()<=-4) {
                    I b=-r,H(-3.5,.5);
                    I val=b*v-H*u;
                    if(val.lo()>0||val.hi()<0||u.lo()>=0)return END;
                    if((b*A).mag()<2 && (b*b*u).mag()<3) {
                        I shift=dr/(2-6*G+r*r*.5);
                        dg=dg+shift*A;da=da+shift*(r*A*.5+u);
                        du=du+shift*(r*u-G*v);dv=dv+shift*(10*u-1.5*r*v);
                        double z=max(dg.mag(),max((b*da/8).mag(),(b*b*du/20).mag()));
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
        count[b]++;depth=max(depth,n);
        if(b!=OPEN)return;
        if(n>=30){
            printf("FAILED g%.16g q%.16g w%.16g\n",a.g.x,a.q.x,a.w.x);
            debug=true;
            test(a);
            std::exit(1);
        }
        I& x=(a.q.r>=4*a.g.r && a.q.r>=2*a.w.r)?a.q:(a.w.r>=2*a.g.r?a.w:a.g);
        // Exact dyadic bisection, retaining both endpoints.
        double l=x.x-x.r,r=x.x+x.r;
        x.r/=2;x.x-=x.r;
        assert(x.x-x.r==l && (x.x+2*x.r)+x.r==r);
        cover(a,n+1);
        x.x+=2*x.r;cover(a,n+1);
    }
};

void run(int g0,int g1,int q0,int jobs){
    using namespace orderzero;
    std::vector<Axis> work;
    for(int i=g0;i<g1;i++)
        for(int j=q0;j<128;j++)
            for(int k=0;k<53;k++){
                I w=k<32?I((k+.5)/32,1./64):k<44?I(1+(k+.5-32)/4,1./8):
                    k<52?I(4+2*(k+.5-44),1):I(34,14);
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
    printf("PASS %2d %2d %2d %6zu %7ld %6ld %5ld %6ld %7ld %7ld %2d %10ld\n",
        g0,g1,q0,work.size(),c[0],c[1],c[2],c[3],c[4],c[5],total.depth,total.steps);
    fflush(stdout);
}
int main(int argc,char**argv){
    using namespace orderzero;
    checkEnvironment();
    int jobs=argc>1?atoi(argv[1]):8;
    assert(jobs>=1&&jobs<=32&&argc<=2);
    for(bool use_radial:{true,false}){
        radial=use_radial;
        puts(radial?"radial":"fixed K");
        puts("      g0 g1 q0 boxes splits bounds G v cap tangent depth checks");
        run(2,8,86,jobs);
        run(8,16,80,jobs);
        run(16,24,72,jobs);
        run(24,32,56,jobs);
        run(32,40,48,jobs);
        run(40,48,32,jobs);
        run(48,56,24,jobs);
        run(56,64,16,jobs);
    }
    return 0;
}
