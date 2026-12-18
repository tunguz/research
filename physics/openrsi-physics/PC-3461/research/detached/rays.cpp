// Fixed (g,J) radial scan. This is a floating-point test only.
// Reuse the divided series, Taylor recurrence and nodal test.
// census.cpp's main uses the implicit return 0 specific to main. It is never called here.
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#endif
#define main census_entry
#include "../census.cpp"
#undef main
#if defined(__clang__)
#pragma clang diagnostic pop
#endif

// Forward differentiation of the three-parameter return using DD values.
// Coordinates for tangents are g, q and w, in this order.
struct Tangent {
    DD v;
    array<DD,3> t{};
    Tangent(double a=0):v(a){}
    Tangent(DD a):v(a){}
    static Tangent unit(DD v,int i) { Tangent x(v); x.t[i]=1;return x; }
    friend Tangent operator+(Tangent a,Tangent b){
        Tangent c(a.v+b.v);
        for(int i=0;i<3;i++) c.t[i]=a.t[i]+b.t[i];
        return c;
    }
    friend Tangent operator-(Tangent a,Tangent b){
        Tangent c(a.v-b.v);
        for(int i=0;i<3;i++) c.t[i]=a.t[i]-b.t[i];
        return c;
    }
    friend Tangent operator*(Tangent a,Tangent b){
        Tangent c(a.v*b.v);
        for(int i=0;i<3;i++) c.t[i]=a.t[i]*b.v+b.t[i]*a.v;
        return c;
    }
    friend Tangent operator/(Tangent a,Tangent b){
        Tangent c(a.v/b.v);
        for(int i=0;i<3;i++) c.t[i]=(a.t[i]-c.v*b.t[i])/b.v;
        return c;
    }
    Tangent& operator+=(Tangent b){return *this=*this+b;}
    Tangent operator-() const {return Tangent()-*this;}
};

// Hold step lengths fixed when differentiating. Locate the outgoing section
// using the value, then add the event-time correction to all three tangents.
template<int N> Tangent terminal(double G,double Q,DD W,double cut) {
    using B=Flow<Tangent>;
    auto g=Tangent::unit(G,0), q=Tangent::unit(Q,1), w=Tangent::unit(W,2);
    auto p=(1-q)*w, amp=q*w-2*(1-g)*(p-g);
    auto f=B::jet<22>(g,p-2*g*(1-g),amp,1/(left_cut*left_cut));
    B::State z{f.g,f.a/left_cut,left_cut,f.d/(left_cut*left_cut),-f.h*f.d/(left_cut*left_cut*left_cut)};
    for(int i=0;i<3500;i++) {
        auto h=DD(N==26?.21:.18)/(1+.65*abs(z.r.v)+.5*abs(z.a.v)+.4*z.g.v);
        B::Taylor<N> T(z,amp);
        auto y=T.at(h);
        if (y.r.v > -cut) { z=y;continue; }
        DD l=0,r=h;
        for(int j=0;j<102;j++){
            DD m=.5*(l+r);
            if(T.at(m).r.v>-cut) l=m; else r=m;
        }
        y=T.at(.5*(l+r));
        // Differentiate the time polynomial too, rather than substituting the ODE.
        Tangent m(.5*(l+r));
        DD velocity=0;
        for(int k=N;k>0;k--) velocity=velocity*m.v+k*T.c[k].r.v;
        for(int k=0;k<3;k++) m.t[k]=-y.r.t[k]/velocity;
        y=T.at(m);
        auto g0=y.g,a0=-cut*y.a,d0=cut*cut*amp*y.u;
        auto ge=g0,ae=a0,de=d0;
        B::Jet e{};
        for(int j=0;j<20;j++) {
            e=B::jet<28>(ge,ae,de,1/(cut*cut));
            ge+=g0-e.g; ae+=a0-e.a; de+=d0-de*e.d;
        }
        return (cut*y.v-e.h*y.u)/(cut*y.u+e.h*y.v);
    }
    return Tangent(NAN);
}

double bound(double g,double q) {
    return min({(1-.5*g)/(3*(1-q)/16+q/48),.125/(g*g*(1-q)),
                sqrt((32./729)/(2*g*q*(1-q)))});
}
int rank_at(double g,double q,double w) {
    return D::shoot<18>(g,(1-q)*w,2*g*q*(1-q)*w*w).rank;
}
template<int N> H::Result state(double g,double q,DD w,double cut){
    DD p=(1-DD(q))*w;
    return H::shoot<N>(g,p,2*DD(g)*q*p*w,true,cut);
}

struct Probe {
    int n; double g,q,w=0,low=0,K=0,phase=0,kerr=0,mid=0,dg=0,dq=0,dw=0;
    bool valid=false;
    Probe(int order,double G,double Q):n(order),g(G),q(Q){}
    template<int N> void solve(double l,double r,bool low_side,double cut,bool fallback=false){
        double left=l,right=r;
        for(int j=0;j<60;j++){
            double z=.5*(l+r);if(z==l||z==r)break;
            int a=rank_at(g,q,z); if(a<0)return;
            if((a<=n)==low_side)l=z;else r=z;
        }
        DD a=l,b=r;
        if(fallback) {
            a=left;b=right;
            for(int i=0;i<103;i++){
                DD c=(a+b)*.5;
                DD G=g,Q=q,P=(1-Q)*c;
                int k=H::shoot<N>(G,P,2*G*Q*P*c).rank;
                if(k<0)return;
                if((k<=n)==low_side)a=c;else b=c;
            }
        }
        auto x=state<N>(g,q,a,cut);
        for(int j=0;j<12;j++){
            auto y=state<N>(g,q,b,cut);
            w=b.a;low=b.b;
            if(y.good && y.nv==n && y.nu==n+1 && abs(y.phase)<(fallback?2e-13:1e-16)){
                DD p=(1-DD(q))*b, k=2*DD(g)*q*p*b;
                K=k.a;phase=y.phase;kerr=y.kerr;
                // Repeat both legs at an independent step size and degree.
                auto leg=[&](DD G,DD P,DD c){
                    DD amp=H::amp0(G,P,k),time=y.travel/2;
                    auto f=H::jet<25>(G,P-2*G*(1-G),amp,1/(c*c));
                    H::State z{f.g,f.a/c,c,f.d/(c*c),-f.h*f.d/(c*c*c)};
                    for(int l=0;time>0&&l<3500;l++){
                        DD h=min(time,.155/(1+.65*abs(z.r)+.5*abs(z.a)+.4*z.g));
                        H::Taylor<27> T(z,amp);z=T.at(h);time-=h;
                    }
                    z.u*=amp;z.v*=amp;
                    if(time>0)z.g=NAN;
                    return z;
                };
                auto A=leg(g,p,left_cut),B=leg(y.g2,y.p2,cut);
                mid=double(abs(A.g-B.g)+abs(A.a+B.a)+abs(A.r+B.r)+abs(A.u-B.u)+abs(A.v+B.v));
                auto dz=terminal<N>(g,q,b,cut);
                dg=dz.t[0].a;dq=dz.t[1].a;dw=dz.t[2].a;
                valid=abs(phase-dz.v.a)<1e-14 && kerr<1e-8 &&
                    isfinite(mid) && isfinite(dg+dq+dw) && dw!=0 && w>=left && w<=right;
                return;
            }
            if(abs(x.phase)>.5||abs(y.phase)>.5||x.phase==y.phase) return;
            DD c=b-(b-a)*(y.phase/(y.phase-x.phase));
            a=b;b=c;x=y;
        }
    }
    void emit(ostream& csv) const {
        csv<<n<<','<<g<<','<<q<<','<<w<<','<<low<<','<<K<<','<<phase<<','<<kerr<<','<<mid
           <<','<<dg<<','<<dq<<','<<dw<<','<<valid<<'\n';
    }
};

Tables line_scan(double g,double q,int mesh,bool replay){
    double hi=bound(g,q);
    vector<double> points;
    // Geometric and linear grids plus a geometric fan at each candidate
    // for a regular zero-slope or affine profile.
    for(int j=0;j<=mesh;j++)points.push_back(hi*exp2(-24.*j/mesh));
    for(int j=1;j<mesh;j++)points.push_back(hi*j/mesh);
    for(double t:{2*g*(1-g)/(1-q),2*g*(1-g)/(2*(1-g)*(1-q)-q)}){
        if(!(t>0 && t<hi)) continue;
        points.push_back(t);
        for(double r=.25;r>1e-8;r*=.5)
            for(double z:{t*(1+r),t*(1-r)})if(z<hi)points.push_back(z);
    }
    sort(points.begin(),points.end());
    points.erase(unique(points.begin(),points.end()),points.end());
    ostringstream csv,log;csv<<setprecision(17);log<<setprecision(17);
    int last=-1,unresolved=0,down=0,up=0,start=-1,fail=0,signerr=0;
    double prev=0;
    for(double w:points) {
        int rank=rank_at(g,q,w);
        if(rank<0)unresolved++;
        if(prev==0)start=rank;
        if(last>=0&&rank>=0&&last!=rank) {
            if(last<rank)up+=rank-last;else down+=last-rank;
            for(int n=min(last,rank);n<max(last,rank);n++){
                Probe root(n,g,q);
                for(int attempt=0;attempt<2&&!root.valid;attempt++){
                    if(replay) root.solve<28>(prev,w,last<rank,12,attempt);
                    else root.solve<26>(prev,w,last<rank,10,attempt);
                }
                root.valid=root.valid && root.w>=prev && root.w<=w;
                if(!root.valid)fail++;
                else if((root.dw>0)!=(last<rank))signerr++;
                root.emit(csv);
            }
        }
        last=rank;prev=w;
    }
    log<<g<<','<<q<<','<<points.size()<<','<<start<<','<<last<<','<<up<<','<<down<<','
       <<unresolved<<','<<fail<<','<<signerr<<'\n';
    return {log.str(),csv.str()};
}

int main(int argc,char**argv){
    if(argc==2 && string(argv[1])=="gradient"){
        cout<<setprecision(17);
        double g,q;
        int n;
        while(cin>>g>>q>>n){
            Probe p(n,g,q);
            for(int a=0;a<2&&!p.valid;a++)p.solve<28>(0,bound(g,q),true,12,a);
            if(!p.valid) return 3;
            p.emit(cout);cout.flush();
        }
        return 0;
    }
    if(argc!=5){cerr<<"usage: rays mesh threads output-prefix replay\n";return 2;}
    int mesh=atoi(argv[1]),jobs=atoi(argv[2]);
    if(mesh<8||jobs<1||jobs>64)return 2;
    vector<Line> input;double g,q;
    while(cin>>g>>q)input.push_back({g,q});
    vector<Tables> out(input.size());
    atomic<int> next(0);vector<thread> workers;
    for(int i=0;i<jobs;i++)workers.emplace_back([&]{
        for(;;){
            int j=next++;
            if(j>=int(input.size()))break;
            out[j]=line_scan(input[j][0],input[j][1],mesh,atoi(argv[4]));
        }
    });
    for(auto& w:workers)w.join();
    ofstream log(string(argv[3])+"-rays.csv"),csv(string(argv[3])+"-roots.csv");
    log<<"g,q,count,start,end,up,down,unresolved,fail,signerr\n";
    csv<<"order,g,q,w,low,K,phase,kerr,mid,dg,dq,dw,valid\n";
    for(auto& t:out){log<<t.summary;csv<<t.roots;}
}
