// Exploratory divided-mode shooting for PC-3461. No interval bounds.
// Run from the repository root as described in research/census.md.
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;

// Two-double arithmetic to polish ill-conditioned return shots.
// No error enclosures. Compile without fast-math or implicit FMA contraction.
struct DD {
    double a,b;
    DD(double x=0,double y=0):a(x),b(y){}
    explicit operator double() const {return a;}
    DD operator-() const {return {-a,-b};}
    static DD sum(double x,double y){
        double z=x+y, t=z-x; return {z,(x-(z-t))+(y-t)};
    }
    friend DD operator+(DD x,DD y){
        auto z=sum(x.a,y.a);
        return sum(z.a,z.b+(x.b+y.b));
    }
    friend DD operator-(DD x,DD y){return x+(-y);}
    friend DD operator*(DD x,DD y){
        double t=x.a*y.a;
        return sum(t,fma(x.a,y.a,-t)+(x.a*y.b+x.b*y.a));
    }
    friend DD operator/(DD x,DD y){
        DD t=x.a/y.a; return t+(x-y*t).a/y.a;
    }
    DD& operator+=(DD y){return *this=*this+y;}
    DD& operator-=(DD y){return *this=*this-y;}
    DD& operator*=(DD y){return *this=*this*y;}
    friend DD abs(DD x){return x.a<0?-x:x;}
    friend bool operator<(DD x,DD y){return x.a<y.a || (x.a==y.a && x.b<y.b);}
    friend bool operator>(DD x,DD y){return y<x;}
    friend bool operator>=(DD x,DD y){return !(x<y);}
    friend bool operator<=(DD x,DD y){return !(y<x);}
};
constexpr double left_cut=16, right_cut=10;
constexpr int cap=6;

template<typename R> struct Flow {
struct State {R g,a,r,u,v;}; // G,A,r,u/d0,v/d0 from UNIFORM_SHOT (6)
struct Jet {R g,a,d,h;};   // regular end with h=e/d

template<int N> static Jet jet(R g, R a, R amp, R t) {
    // SHOT_EXAMPLES, normalized d=1, e=-10/3 at the axis.
    R G[N+1]{g}, A[N+1]{a}, D[N+1]{1}, E[N+1]{R(-10)/3}, C[N+1]{6*g-2};
    for(int i=0;i<N;i++){
        R X=A[i],Y=amp*D[i],Z=0,W=0;
        for(int j=0;j<=i;j++){
            R c=C[i-j];
            X+=c*(2*j)*G[j]; Y+=c*(2*j+1)*A[j];
            Z+=c*(2*j+2)*D[j]+G[i-j]*E[j]; W+=c*(2*j+3)*E[j];
        }
        G[i+1]=X/(i+1); A[i+1]=Y/(i+1); D[i+1]=Z/(i+1);
        E[i+1]=(W-10*D[i+1])/(i+4); C[i+1]=6*G[i+1];
    }
    auto val=[&](R* coeff) {
        R z=coeff[N]; for(int i=N;i-->0;) z=z*t+coeff[i]; return z;
    };
    return {val(G),val(A),val(D),val(E)/val(D)};
}
template<int N> struct Taylor {
    State c[N+1];
    Taylor(State z,R amp) {
        c[0]=z;
        for(int i=0;i<N;i++) {
            R ra=0,rr=0,ru=0,gv=0,rv=0;
            for(int j=0;j<=i;j++) {
                auto x=c[j],y=c[i-j];
                ra+=x.r*y.a; rr+=x.r*y.r; ru+=x.r*y.u;
                gv+=x.g*y.v; rv+=x.r*y.v;
            }
            auto x=c[i]; R b=R(1)/(i+1);
            c[i+1]={x.a*b,(.5*ra+amp*x.u)*b,(6*x.g-(i?0:2)-.5*rr)*b,
                    (ru-gv)*b,(10*x.u-1.5*rv)*b};
        }
    }
    State at(R h) const {
        State z=c[N]; for(int i=N;i-->0;) {
            auto x=c[i];
            z={x.g+h*z.g,x.a+h*z.a,x.r+h*z.r,x.u+h*z.u,x.v+h*z.v};
        }
        return z;
    }
};
struct Result {
    int rank=-1; // 0..5 nodal ranks, 6 high/escape, -1 unresolved
    int nv=0,nu=0;
    double phase=1e100,kerr=1e100;
    R g2=-1,p2=-1;
    R travel=0;
    bool good=false;
};
static R amp0(R g,R p,R K){return K/(2*g*p)-2*(1-g)*(p-g);}
template<int N> static Result shoot(R g,R p,R K, bool match=false, R cut=right_cut){
    Result out;
    R amp=amp0(g,p,K);
    auto w=jet<(N>20?22:12)>(g,p-2*g*(1-g),amp,1/(left_cut*left_cut));
    State z{w.g,w.a/left_cut,left_cut,w.d/(left_cut*left_cut),-w.h*w.d/(left_cut*left_cut*left_cut)};
    bool admissible=true;
    for(int i=0;i<3500;i++) {
        R h=R(N==28?.18:N>20?.21:.28)/(1+.65*abs(z.r)+.5*abs(z.a)+.4*z.g);
        Taylor<N> T(z,amp);
        State y=T.at(h);
        bool end=match && y.r<=-cut;
        if(end){
            R b=0,e=h;
            for(int j=0;j<(N>20?102:54);j++){
                R m=(b+e)*.5;
                if(T.at(m).r>-cut) b=m; else e=m;
            }
            h=.5*(b+e); y=T.at(h);
        }
        out.travel+=h;
        if(!(y.g>0 && y.g<1e4 && isfinite(double(y.v)))) return out;
        admissible=admissible && y.g<1;
        out.nv+=(y.v>0)!=(z.v>0); out.nu+=(y.u>0)!=(z.u>0);
        z=y;
        if(end){
            // Contract the initial two-axis jet to match the measured right cut.
            R g0=y.g,a0=-cut*y.a,d0=cut*cut*amp*y.u;
            if(!admissible || abs(a0)>=7 || abs(d0)>=64) return out;
            R G=g0,A=a0,D=d0;
            Jet q{};
            for(int j=0;j<(N>20?20:14);j++) {
                q=jet<(N>20?28:16)>(G,A,D,1/(cut*cut));
                G+=g0-q.g; A+=a0-q.a; D+=d0-D*q.d;
            }
            R P=A+2*G*(1-G), J=D+2*(1-G)*(P-G);
            out.g2=G; out.p2=P; out.kerr=double(abs(2*G*P*J/K-1));
            // Signed angular distance to the nearest phase match (modulo pi).
            out.phase=atan(double((cut*y.v-q.h*y.u)/(cut*y.u+q.h*y.v)));
            out.good=G>0 && G<1 && P>0 && J>0 && abs(A)<6 && abs(D)<50 &&
                     abs(out.phase)<1e-5 && out.kerr<1e-6 &&
                     abs(g0-q.g)+abs(a0-q.a)+abs(d0-D*q.d)<1e-10;
            return out;
        }
        if(out.nv>=cap || (z.g>1 && z.a>0 && z.r>0)) {out.rank=cap;return out;}
        if(!match && z.r<0 && z.r*z.r>max(R(32),60*z.g)
                  && z.v*(8*z.u-z.r*z.v)>0) {out.rank=out.nv;return out;}
    }
    return out;
}
// Re-integrate from both ends with a different step size and Taylor degree.
// Compare at the midpoint of the segment between r=16 and r=-10.
static State half(R g,R p,R K,R cut,R time){
    R amp=amp0(g,p,K);
    auto w=jet<18>(g,p-2*g*(1-g),amp,1/(cut*cut));
    State z{w.g,w.a/cut,cut,w.d/(cut*cut),-w.h*w.d/(cut*cut*cut)};
    for(int i=0;time>0 && i<3500;i++) {
        R h=min(time,.21/(1+.65*abs(z.r)+.5*abs(z.a)+.4*z.g));
        Taylor<20> T(z,amp); z=T.at(h); time-=h;
    }
    z.u*=amp; z.v*=amp;
    if(time>0) z.g=NAN;
    return z;
}
static R middle(R g,R p,R K,const Result &q){
    if(q.g2<0)return 1e100;
    State x=half(g,p,K,left_cut,q.travel/2);
    State y=half(q.g2,q.p2,K,right_cut,q.travel/2);
    R d=abs(x.g-y.g)+abs(x.a+y.a)+abs(x.r+y.r)+abs(x.u-y.u)+abs(x.v+y.v);
    return isfinite(double(d))?d:R(1e100);
}
};
using D=Flow<double>;
using H=Flow<DD>;
using Result=D::Result;
struct Root {int n; double p; Result result; bool passed;};
Root refine(double g,double K,double l,double r,int n,bool low) {
    // Check both endpoint ranks before angular-order bisection.
    int a=D::shoot<18>(g,l,K).rank, b=D::shoot<18>(g,r,K).rank;
    if(a<0 || b<0 || (a<=n)!=low || (b<=n)==low) return {n,(l+r)/2,{},false};
    for(int j=0;j<55;j++) {
        double m=.5*(l+r);
        if(m==l||m==r) break;
        int t=D::shoot<18>(g,m,K).rank;
        if(t<0) return {n,m,{},false};
        if((t<=n)==low) l=m; else r=m;
    }
    Root best{n,l,{},false};
    for(double x:{l,r}) {
        Result q=D::shoot<18>(g,x,K,true);
        if(abs(q.phase)<abs(best.result.phase))
            best={n,x,q,q.good && q.nv==n && q.nu==n+1};
    }
    return best;
}

// Use two nearby high-precision shots to start a secant iteration in p.
// Return the low word separately to retain the corrections below one ulp.
bool polish(double g, double K, double l, double r, Root& z, double& mismatch, array<double,3>& correction) {
    DD a=z.p, b=a+DD(1.e-18);
    H::Result qa=H::shoot<26>(g,a,K,true);
    for(int i=0;i<8;i++) {
        H::Result qb=H::shoot<26>(g,b,K,true);
        if(qb.good && qb.nv==z.n && qb.nu==z.n+1 && abs(qb.phase)<1e-17) {
            double mid=double(H::middle(g,b,K,qb));
            if(mid<1e-9 && qb.kerr<1e-10) {
                z.result.nv=qb.nv;z.result.nu=qb.nu;
                z.result.g2=qb.g2.a;z.result.p2=qb.p2.a;
                z.result.phase=qb.phase;z.result.kerr=qb.kerr;
                z.p=b.a;z.passed=true;
                correction={b.b,qb.g2.b,qb.p2.b}; mismatch=mid;
                return true;
            }
        }
        if(abs(qa.phase)>.5 || abs(qb.phase)>.5 || qa.phase==qb.phase)return false;
        DD x=b-(b-a)*(qb.phase/(qb.phase-qa.phase));
        if(!(x>l && x<r))return false;
        a=b; b=x; qa=qb;
    }
    return false;
}
using Line=array<double,2>;
struct Tables {string summary,roots;};
Tables scan(double K,double g,int mesh) {
    // From g/2+3p/16+K/(96gp)<=1 and g^2*p<=1/8.
    double B=1-.5*g,C=K/(96*g),disc=B*B-.75*C;
    if(!(disc>0)) return {};
    double lo=2*C/(B+sqrt(disc)), hi=min((B+sqrt(disc))/.375,.125/(g*g));
    if(!(lo<hi)) return {};
    vector<double> points;
    for(int i=0;i<=mesh;i++)points.push_back(lo*pow(hi/lo,double(i)/mesh));
    for(int i=1;i<=mesh;i++){
        double x=1.*i/mesh; if(lo<x && x<hi)points.push_back(x);
    }
    // Include the zero-slope and affine loci with geometric offsets.
    double p0=2*g*(1-g),pa=.5*(g+sqrt(g*g+K/(g*(1-g))));
    for(double center:{p0,pa}){
        if(center>lo && center<hi)points.push_back(center);
        for(double x=.25;x>1.e-7;x*=.5)
            for(double y:{center+x,center-x})if(y>lo && y<hi)points.push_back(y);
    }
    sort(points.begin(),points.end());
    points.erase(unique(points.begin(),points.end()),points.end());
    ostringstream csv,log; csv<<setprecision(17); log<<setprecision(17);
    int fail=0,coarse=0,found=0;
    double last=0;
    int prev=-1,pc=-1;
    for(int i=0;i<int(points.size());i++) {
        double p=points[i]; int cur=D::shoot<18>(g,p,K).rank;
        if(cur<0)fail++;
        if(prev>=0 && cur>=0) {
            for(int n=min(prev,cur);n<max(prev,cur);n++) {
                Root z=refine(g,K,last,p,n,prev<=n);
                Result q=z.result;
                double mismatch=D::middle(g,z.p,K,q);
                z.passed=z.passed && mismatch<1e-6;
                array<double,3> correction{};
                bool first_pass=z.passed;
                bool polished=polish(g,K,last,p,z,mismatch,correction);
                q=z.result;
                found+=z.passed;
                csv<<K<<','<<g<<','<<n<<','<<z.p<<','<<(D::amp0(g,z.p,K)<0?1:-1)<<','
                   <<q.g2<<','<<q.p2<<','<<q.phase<<','<<q.kerr<<','<<z.passed<<','
                   <<last<<','<<p<<','<<q.nv<<','<<q.nu<<','<<mismatch<<','<<first_pass<<','<<polished
                   <<','<<correction[0]<<','<<correction[1]<<','<<correction[2]<<'\n';
            }
        }
        if(i%2==0 || i==int(points.size())-1) {
            if(pc>=0 && cur>=0)coarse+=abs(cur-pc);
            pc=cur;
        }
        prev=cur;last=p;
    }
    log<<K<<','<<g<<','<<points.size()<<','<<fail<<','<<coarse<<','<<found<<'\n';
    return {log.str(),csv.str()};
}
int main(int argc,char**argv) {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc==2 && string(argv[1])=="check"){
        double g,p,K;
        cout<<setprecision(17);
        while(cin>>g>>p>>K) {
            Result q=D::shoot<20>(g,p,K,true,12);
            cout<<q.nv<<' '<<q.nu<<' '<<q.g2<<' '<<q.p2<<' '<<q.phase<<' '<<q.kerr<<' '<<q.good<<'\n';
        }
        return 0;
    }
    if(argc==2 && string(argv[1])=="replay"){
        double g,p,K,dg,dp;
        cout<<setprecision(17);
        while(cin>>g>>p>>K>>dg>>dp) {
            H::Result q=H::shoot<28>({g,dg},{p,dp},K,true,12);
            cout<<q.nv<<' '<<q.nu<<' '<<q.g2.a<<' '<<q.p2.a<<' '<<q.phase<<' '<<q.kerr<<' '<<q.good<<'\n';
        }
        return 0;
    }
    if(argc!=4){cerr<<"usage: census <p-mesh> <threads> <output-prefix> or census check\n";return 2;}
    int mesh=atoi(argv[1]),jobs=atoi(argv[2]);
    if(mesh<4 || jobs<1 || jobs>32)return 2;
    vector<Line> input;double K,g;
    while(cin>>K>>g)input.push_back({K,g});
    vector<Tables> out(input.size());
    atomic<int> next(0);vector<thread> workers;
    for(int i=0;i<jobs;i++)workers.emplace_back([&]{
        for(;;){
            int j=next++;
            if(j>=int(input.size())) break;
            out[j]=scan(input[j][0],input[j][1],mesh);
        }
    });
    for(auto& job:workers)job.join();
    ofstream summary(string(argv[3])+"_lines.csv"),roots(string(argv[3])+"_roots.csv");
    if(!summary || !roots)return 1;
    summary<<"K,g,probes,unresolved,coarse_crossings,accepted\n";
    roots<<"K,g,n,p,initial_sign,g_right,p_right,phase_rad,K_rel,accepted,lo,hi,v_nodes,u_nodes,mid_L1,binary_ok,polished,p_low,g_right_low,p_right_low\n";
    for(auto& x:out) {summary<<x.summary;roots<<x.roots;}
}
