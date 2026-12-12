// Simultaneous Schur-complement certificates, integer replay and search.
// Read marginal cells in units 1/10000. The sign of n_z distinguishes
// ordinary planar witnesses from local forms requiring a partner.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
using I = int64_t;
using Wide = __int128;
using Vec = array<I, 3>;
using Patch = array<int, 4>;
using Bits = vector<uint64_t>;
constexpr I Q = 10000000;
constexpr int D = 1024;
using Cell = array<int, 6>;

void check(bool ok) {
    if (!ok) throw runtime_error("invalid or uncovered cell");
}
I up(I a, I b) { return a/b + (a%b > 0); }
I mul(I a, I b) { return up(a*b,Q); }
I root(Wide a) {
    check(a>=0);
    I r = sqrt(double(a));
    while (Wide(r)*r>a) --r;
    while (Wide(r+1)*(r+1)<=a) ++r;
    return r;
}
I upper_root(Wide a) {
    I r = root(a);
    return r + (Wide(r)*r<a);
}

struct Local {
    I a,d,r,x; // upper bounds on a, |z|^2/a, |z|, Re z
};
struct Form {
    Vec n;
    I t;
    Local local;
};

struct Bounds {
    I h[2], H[2], x[2], X[2], u[2], U[2], j[2], J[2], error[2];
    I w,W,l,L,uv,UV;
    explicit Bounds(Cell cell) {
        I a[6];
        for (int i=0; i<6; ++i) {
            check(cell[i]>=0 && cell[i]<=5000);
            a[i]=cell[i]*(Q/10000);
        }
        for (int i=0; i<3; ++i) check(a[2*i]<a[2*i+1]);
        h[0]=a[0]; H[0]=a[1]; h[1]=a[2]; H[1]=a[3];
        I p=a[4], q=a[5];
        I v=h[0]*h[0]+h[1]*h[1], V=H[0]*H[0]+H[1]*H[1];
        I k=5*Q/2-upper_root(25*Q*Q/4-v), K=2*Q-root(4*Q*Q-V);
        w=10*Q-K; W=10*Q-k;
        l=(w*w+v)/Q; L=up(W*W+V,Q);
        I z=up(H[0]*H[1],5*Q-K);
        I lower=max(I(0),root(p*(Q-p))-z);
        uv=z+up(5*Q*upper_root(q*(Q-q)),5*Q-K);
        UV=mul(11*Q+K,uv)+mul(H[0],H[1]);
        for (int i : {0,1}) {
            x[i]=5*Q+h[i]*h[i]/(5*Q-k)+(i ? Q-q : p);
            X[i]=5*Q+up(H[i]*H[i]+5*Q*(i ? Q-p : q),5*Q-K);
            u[i]=(x[i]*x[i]+h[i]*h[i]+lower*lower)/Q;
            U[i]=up(X[i]*X[i]+H[i]*H[i]+uv*uv,Q);
        }
        for (int i : {0,1}) {
            j[i]=h[i]*(21*Q-X[1-i])/Q;
            J[i]=mul(H[i],21*Q-x[1-i]);
            error[i]=mul(uv,H[1-i]);
        }
    }

    bool planar(int i, Vec n, I t) const {
        auto [a,b,c]=n;
        I r=a*a+b*b, det=r+c*c-t*t;
        if (t<0 || t>c || det<=0) return false;
        I T=(c+t)*x[i]-(c-t)*W-2*a*(a<0 ? h[i] : H[i]);
        I S=(c+t)*u[i]-(c-t)*L-2*a*(a<0 ? j[i] : J[i])
            -2*upper_root(Wide(r)*error[i]*error[i]);
        return T>0 && S>0 && Wide(T)*S>Wide(300)*det*Q*Q;
    }

    // A positive score against a real partner proves a strict violation.
    bool beats(int i, Local a, Local b, I goal=0) const {
        int k=1-i;
        I e=mul(a.a,Q+b.d), f=mul(b.a,Q+a.d), r=mul(a.r,b.r);
        I T=w*Q-e*X[i]-f*X[k]-2*a.x*(a.x<0?h[i]:H[i])
            -2*b.x*(b.x<0?h[k]:H[k])-2*r*uv;
        I S=l*Q-e*U[i]-f*U[k]-2*a.x*(a.x<0?j[i]:J[i])
            -2*b.x*(b.x<0?j[k]:J[k])-2*r*UV-2*(a.r*error[i]+b.r*error[k]);
        if (T<=0 || S<=0) return false;
        I sum=a.a+b.a-a.a*b.a/Q;
        return (T/Q)*(S/Q) > 300*(Q+a.d+b.d)*sum+goal*Q*Q;
    }
};

Local local(Vec n,I t) {
    auto [x,y,z]=n;
    I den=t-z, top=-z-t;
    check(top>0 && t>=0);
    I r=x*x+y*y;
    return {up(top*Q,den), up(r*Q,den*top),
            up(upper_root(Wide(r)*Q*Q),den), up(x*Q,den)};
}

struct Cover {
    const Bounds& box;
    int side, K;
    vector<Form> positive, forms;
    vector<bool> used;
    map<Patch,Bits> cache;
    int leaves=0;

    Cover(const Bounds& box,int side,int K):box(box),side(side),K(K) {
        // Radial search with t=n_z, using the rational circle parametrization.
        int N=8*K;
        for (int j=0; j<N; ++j) for (int d=0; d<4; ++d) {
            I x=N*N-j*j, y=2*N*j;
            for (int m=0; m<d; ++m) { I a=x; x=-y; y=a; }
            const I s=65536;
            auto n=[&](I r){ return Vec{r*x/(N*N+j*j),r*y/(N*N+j*j),s}; };
            I a=0,b=4*s;
            while (b-a>1) {
                I m=(a+b)/2;
                if (box.planar(side,n(m),s)) a=m;
                else b=m;
            }
            if (box.planar(side,n(a),s)) positive.push_back({n(a),s,{}});
        }
        for (int x=-K; x<=K; ++x) for (int y=-K; y<=K; ++y)
            for (int z=0; z<=K; ++z) {
                if (max({abs(x),abs(y),z})!=K) continue;
                Vec n{x*D,y*D,z*D};
                I a=-1,b=z*D-(x==0 && y==0);
                if (!box.planar(side,n,b)) continue;
                while (b-a>1) {
                    I m=(a+b)/2;
                    if (box.planar(side,n,m)) b=m;
                    else a=m;
                }
                positive.push_back({n,b,{}});
            }
    }

    template<class F> void build(F win) {
        forms=positive;
        int k=2*K;
        for (int s : {1,3}) for (int x=-k/s; x<=k/s; ++x)
            for (int y=-k/s; y<=k/s; ++y) {
                Vec n{x*D,y*D,-k*s*D};
                I a=-1,b=-1;
                for (int m=0; m<=8; ++m) {
                    I t=m*k*s*D/10;
                    Local w=local(n,t);
                    if (w.d>38*Q/100) break;
                    if (win(w)) { b=t; break; }
                    a=t;
                }
                if (b<0) continue;
                while (b-a>1) {
                    I m=(a+b)/2;
                    if (win(local(n,m))) b=m;
                    else a=m;
                }
                forms.push_back({n,b,local(n,b)});
            }
    }

    const Bits& mask(Patch p) {
        auto [it,fresh]=cache.try_emplace(p);
        if (!fresh) return it->second;
        auto [face,d,l,m]=p;
        I b=I(1)<<d, li=2*l-b, lj=2*m-b;
        auto& out=it->second;
        out.resize((forms.size()+63)/64);
        I norms[4];
        for (int t=0; t<4; ++t) {
            I a=li+(t&1)*2,f=lj+(t>>1)*2;
            norms[t]=b*b+a*a+f*f;
        }
        for (size_t i=0; i<forms.size(); ++i) {
            const Vec& n=forms[i].n;
            I t=forms[i].t, x=n[(face+1)%3], y=n[(face+2)%3];
            I c=n[face]*b+x*li+y*lj;
            I dots[]={c,c+2*x,c+2*y,c+2*x+2*y};
            bool ok=true;
            if (t) for (int j=0; j<4; ++j)
                if ((dots[j]>0)!=(c>0) || Wide(dots[j])*dots[j]<Wide(t)*t*norms[j]) {
                    ok=false; break;
                }
            if (ok) out[i/64]|=uint64_t(1)<<(i%64);
        }
        return out;
    }
    bool solve(Patch a,Patch b,int limit) {
        const auto& m=mask(a);
        const auto& n=mask(b);
        for (size_t i=0; i<m.size(); ++i) if (auto z=m[i]&n[i]) {
            ++leaves;
            used[64*i+__builtin_ctzll(z)]=true;
            return true;
        }
        if (a[1]>b[1]) swap(a,b);
        auto [face,d,l,h]=a;
        if (d>=limit || leaves>120000) return false;
        for (int i=0; i<2; ++i) for (int j=0; j<2; ++j)
            if (!solve(b,{face,d+1,2*l+i,2*h+j},limit)) return false;
        return true;
    }
    bool verify(int limit) {
        cache.clear(); used.assign(forms.size(),false); leaves=0;
        for (int j=0; j<3; ++j) for (int k=0; k<=j; ++k)
            if (!solve({j,0,0,0},{k,0,0,0},limit)) return false;
        return true;
    }
    vector<Local> result() const {
        vector<Local> list;
        for (size_t k=0; k<forms.size(); ++k) if (used[k]) {
            const auto& f=forms[k];
            if (f.n[2]>=0) check(box.planar(side,f.n,f.t));
            else list.push_back(local(f.n,f.t));
        }
        return list;
    }
};

struct Result { int side, k, depth, goal, leaves; size_t pairs; };

bool attempt(const Bounds& box, int side, int k, int dep, int goal, bool search, Result& output) {
    check(side>=0 && side<=1 && k>=2 && k<=24 && dep>0 && dep<=11 && abs(I(goal))<=300);
    Cover A(box,side,k), B(box,1-side,k);
    // Reference used ONLY for sorting candidates. No inference about a
    // companion is drawn from the reference score.
    Local ref{43*Q/100,8*Q/1000,6*Q/100,0};
    auto first=[&](int g) {
        A.build([&](Local x){return box.beats(side,x,ref,g);});
        return A.verify(dep);
    };
    if (search) {
        int low=-170,high=230;
        while (high-low>3) {
            int m=low+(high-low)/2;
            if (first(m)) low=m;
            else high=m;
        }
        goal=low;
    }
    if (!first(goal)) return false;
    auto list=A.result();
    B.build([&](Local y){
        for (const auto& x:list) if (!box.beats(side,x,y)) return false;
        return true;
    });
    if (!B.verify(dep)) return false;
    auto second=B.result();
    for (const auto& x:list) for (const auto& y:second) check(box.beats(side,x,y));
    output={side,k,dep,goal,A.leaves+B.leaves,list.size()*second.size()};
    return true;
}
}

int main(int argc,char** argv) {
    try {
        bool search=argc==2 && string(argv[1])=="--search";
        check(argc==1 || search);
        int count;
        check(bool(cin>>count) && count>0 && count<=100000);
        long long leaves=0,pairs=0;
        for (int row=0; row<count; ++row) {
            Cell cell;
            for (auto& c:cell) check(bool(cin>>c));
            Bounds b(cell);
            Result r{};
            if (search) {
                int k,depth;
                check(bool(cin>>k>>depth));
                if (attempt(b,0,k,depth,0,true,r) || attempt(b,1,k,depth,0,true,r))
                    cout<<r.side<<" "<<r.k<<" "<<r.depth<<" "<<r.goal<<" "<<r.leaves<<" "<<r.pairs<<endl;
                else cout<<"miss"<<endl;
            } else {
                int i,k,d,g;
                check(bool(cin>>i>>k>>d>>g) && attempt(b,i,k,d,g,false,r));
                leaves+=r.leaves;
                pairs+=r.pairs;
            }
        }
        string extra;
        check(!(cin>>extra));
        if (!search) cout<<"Paired planes passed "<<count<<" boxes, "<<leaves
                         <<" closed axis pairs, "<<pairs<<" local combinations.\n";
    } catch (const exception& e) {
        cerr<<e.what()<<"\n";
        return 1;
    }
}
