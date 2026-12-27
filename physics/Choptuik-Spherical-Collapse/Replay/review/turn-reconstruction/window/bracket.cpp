#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using I = std::int64_t;
using W = __int128_t;
constexpr I S = I(1)<<44;
constexpr I C = I(1)<<50;
constexpr I T = I(1)<<58;
void check(bool ok, const char *why) { if (!ok) throw std::runtime_error(why); }
I narrow(W x) {
    check(-(W(1)<<62)<x && x<(W(1)<<62),"physical interval outside lattice");
    return static_cast<I>(x);
}
I down(W a, W b) {
    check(b>0, "denominator sign");
    return narrow(a/b - (a%b<0));
}
I up(W a, W b) { return -down(-a,b); }
struct Bound {
    I l,h;
    Bound(): l(0),h(0) {}
    Bound(int x): l(I(x)*S), h(l) {}
    Bound(I a,I b): l(a),h(b) { check(-(I(1)<<62)<a && a<=b && b<(I(1)<<62),"bound"); }
    I mag() const {return std::max(-l,h);}
};
using B = Bound;
B operator+(B x,B y){ return {x.l+y.l,x.h+y.h}; }
B operator-(B x,B y){ return {x.l-y.h,x.h-y.l}; }
B operator-(B x){ return {-x.h,-x.l}; }
B operator*(B x,B y) {
    const auto v=std::minmax({W(x.l)*y.l,W(x.l)*y.h,W(x.h)*y.l,W(x.h)*y.h});
    return {narrow(v.first >> 44), narrow(-((-v.second)>>44))};
}
B operator/(B x,B y) {
    check(y.l>0,"division");
    return {down(W(x.l)*S, x.l>0 ? y.h : y.l),up(W(x.h)*S,x.h>0 ? y.l : y.h)};
}
B hull(B x,B y) {return {std::min(x.l,y.l),std::max(x.h,y.h)};}
B sq(B x) {return x*x;}
B inflate(B x,I r) {check(r>=0,"negative radius");return {x.l-r,x.h+r};}
B exponential(B x) {
    check(x.mag()<=3*S,"exponential domain");
    B v=1;
    for(int k=32;k>=1;--k) v=1+(x*v)/k;
    return inflate(v,1);
}
struct Poly {
    std::vector<I> coeff;
    I fee=0;
    void read() {
        int n=0;
        std::cin>>n>>fee;
        check(n>=1 && n<=256 && fee>=0 && fee<S,"bad coefficients");
        coeff.resize(n);
        W mass=0;
        for(auto&x:coeff){
            std::cin>>x;
            mass+=std::max(W(x),-W(x));
        }
        check(mass<(W(1)<<62),"coefficient norm");
    }
    B eval(const std::array<I,256>& basis) const {
        W v=0;
        for(size_t j=0;j<coeff.size();++j) v+=W(coeff[j])*basis[j];
        constexpr W unit=W(C)*T/S;
        return inflate(B(down(v,unit),up(v,unit)),fee);
    }
};
using Columns = std::array<B,14>;
struct Grid {
    I n;
    B mu,t,r;
    std::array<I,129> weight;
    std::array<Poly,14> p;
    void read() {
        I l,u,delta,extra;
        check(bool(std::cin>>n>>l>>u>>delta>>extra),"input head");
        check(n>=1024 && n<=(1<<20) && std::has_single_bit(static_cast<unsigned>(n)),"mesh");
        mu=B(l,u); t=B(-delta,delta); r=B(-extra,extra);
        for(I&x:weight) {std::cin>>x; check(x>=244 && x<5300,"weight");}
        for(auto&z:p) z.read();
        check(bool(std::cin),"incomplete input");
    }
    Columns node(I i) const {
        std::array<I,256> basis;
        basis[0]=T;
        basis[1]=(T/n)*(2*i-n);
        for(int k=2;k<256;k++) {
            basis[k]=down(W(2*(2*i-n))*basis[k-1],n)-basis[k-2];
            check(std::abs(basis[k])<=2*T,"recurrence");
        }
        Columns out;
        for(int j=0;j<14;j++) out[j]=p[j].eval(basis);
        return out;
    }
    I weight_floor(B x) const {
        auto at=[&](I a){
            I j=std::min<I>(127,(a*128)/S), q=a*128-j*S;
            return down(W(weight[j])*(S-q)+W(weight[j+1])*q,10000);
        };
        I v=std::min(at(x.l),at(x.h));
        for(I j=(128*x.l+S-1)/S;j<=128*x.h/S;j++)
            v=std::min(v,down(W(weight[j])*S,10000));
        return v;
    }
};
struct Prefix {
    B endpoint;
    B next(B f,I i,int k) {
        I a=i,b=i+1;
        for(int j=0;j<k;j++){a*=i;b*=i+1;}
        B prev=endpoint;
        B h=f/(k+1);
        endpoint=B(down(W(a)*prev.l+W(b-a)*h.l,b),
                   up(W(a)*prev.h+W(b-a)*h.h,b));
        return i ? hull(prev,endpoint) : h;
    }
};
struct Dual {
    B v,d;
    Dual(B a,B b):v(a),d(b){}
    Dual(B a):v(a),d(0){}
    Dual(int x):v(x),d(0){}
};
Dual operator+(Dual x,Dual y){ return {x.v+y.v,x.d+y.d}; }
Dual operator-(Dual x,Dual y){ return {x.v-y.v,x.d-y.d}; }
Dual operator*(Dual x,Dual y){ return {x.v*y.v,x.v*y.d+x.d*y.v}; }
Dual operator/(Dual x,Dual y){ B u=x.v/y.v;return {u,(x.d-u*y.d)/y.v}; }
Dual exponential(Dual x){ B u=exponential(x.v);return {u,u*x.d}; }
struct DualPrefix {
    Prefix v,d;
    Dual next(Dual x,I i,int k){return {v.next(x.v,i,k),d.next(x.d,i,k)};}
};
struct Source {
    // One sweep over the grid for a state and one arbitrary variation.
    DualPrefix h0,h1,logg,j0;
    struct RHS {Dual L,M; B Ly,My;};
    RHS step(I i, B y,Dual L,Dual M,Dual Ly,Dual My,Dual c,B Lyy,B Myy){
        Dual K=h0.next(L,i,0);
        Dual R=y*K;
        Dual N=h1.next(K*M/L,i,1)/(K*K);
        Dual g=exponential((2*sq(y))*logg.next(K*L*N*N,i,1));
        Dual j=2*j0.next(K*K*L*g*N*N,i,2)/(K*K*K);
        Dual d=R*j;
        Dual F=2*R*g*N*N*N-3*N*d;
        B p=g.v*sq(N.v);
        B dy=2*L.v*(p-j.v);
        B Fy=L.v*(M.v/sq(L.v)-2*N.v)*(6*p-3*j.v)
            +N.v*(L.v*(2*p+4*sq(R.v)*p*sq(N.v))-3*dy);
        B dyLt=(1-y)*Lyy-Ly.v-c.v*(Ly.v*d.v+L.v*dy);
        B dyMt=(1-y)*Myy-2*My.v+c.v*(2*L.v*Ly.v*F.v+sq(L.v)*Fy);
        return {(1-y)*Ly-c*L*d,(1-y)*My-M+c*L*L*F,dyLt,dyMt};
    }
};
// Components B, A, H, B_tau, A_tau, B_tautau.
using Jet = std::array<B,6>;
struct Part {Jet L,M,K; B Ly,My,Lyy,Myy;};
struct Series {
    B a,b,c;
    B delta(B t) const { return b+t*c; }
    B moved(B t) const { return a+t*delta(t); }
};
Series series(Jet x, B s) {return {x[0],x[1]+s*x[3],x[2]+s*x[4]+sq(s)*x[5]/2};}
Series times(Series x,Series y,B t){
    return {x.a*y.a,x.b*y.a+x.a*y.b,
            x.a*y.c+x.c*y.a+x.delta(t)*y.delta(t)};
}
Series divide(Series x,Series y,B t){
    B a=x.a/y.a;
    B b=(x.b-a*y.b)/y.a;
    return {a,b,(x.c-a*y.c-b*y.delta(t))/y.moved(t)};
}
struct Summary {
    std::map<std::string,I> stats;
    void bound(const std::string& key,B value) {stats[key]=std::max(value.mag(),stats[key]);}
    void floor(const std::string& key,B value) {
        if(stats.count(key)) stats[key]=std::min(value.l,stats[key]);
        else stats[key]=value.l;
    }
    void dump(){
        std::cout<<'{'; bool start=true;
        for(auto& [k,v]:stats){
            if(!start)std::cout<<',';
            std::cout<<'"'<<k<<"\":"<<v;
            start=false;
        }
        std::cout<<"}\n";
    }
};
B clip(B x){ return {std::max<I>(0,x.l),std::min<I>(S,x.h)}; }
int main(){
    Grid g;
    g.read();
    Summary stats;
    std::vector<B> slope(g.n),quad(g.n);
    std::vector<Part> parts(g.n);
    Source linear,temporal;
    std::array<Prefix,6> intK;
    Columns a=g.node(0);
    Dual axis(a[0],a[3]),axis_t(0);
    for(I i=0;i<g.n;i++){
        Columns b=g.node(i+1), u;
        for(int j=0;j<14;j++)u[j]=hull(a[j],b[j]);
        a=b;
        B y((S/g.n)*i,(S/g.n)*(i+1));
        auto [L,Ly,Lyy,A,Ay,H,M,My,Myy,D,Dy,J,V,Q]=u;
        slope[i]=V; quad[i]=Q;
        stats.floor("L_min",L); stats.bound("L",L); stats.bound("M",M);
        stats.bound("Ly",Ly); stats.bound("My",My);
        stats.bound("A_L",A); stats.bound("A_M",D);
        stats.bound("H_L",H); stats.bound("H_M",J);
        auto base=linear.step(i,y,{L,A},{M,D},{Ly,Ay},{My,Dy},axis,Lyy,Myy);
        if(i==0)axis_t={axis.v,base.L.v};
        auto t=temporal.step(i,y,{L,base.L.v},{M,base.M.v},
                             {Ly,base.Ly},{My,base.My},axis_t,Lyy,Myy);
        stats.bound("Z_tau",base.L.v/L);
        stats.bound("M_tau",base.M.v);
        stats.bound("Z_tautau",t.L.d/L-sq(base.L.v/L));
        stats.bound("M_tautau",t.M.d);
        stats.bound("Z_mixed",(base.L.d-A*base.L.v/L)/L);
        stats.bound("M_mixed",base.M.d);
        Jet l={L,A,H,base.L.v,base.L.d,t.L.d};
        Jet m={M,D,J,base.M.v,base.M.d,t.M.d};
        Jet k;
        for(int j=0;j<6;j++)k[j]=intK[j].next(l[j],i,0);
        parts[i]={l,m,k,Ly,My,Lyy,Myy};
    }
    Jet e;
    for(int j=0;j<6;j++)e[j]=intK[j].endpoint;
    B speed=1-e[3]/e[0];
    B inc=e[1]+g.t*e[2];
    B lambda=(inc/(e[0]+g.t*inc)+g.r)/speed;
    stats.floor("E_min",e[0]);stats.floor("speed_min",speed);
    stats.bound("lambda",lambda);
    Series E=series(e,lambda);
    B de=E.delta(g.t);
    B clock=E.c/E.a-sq(de/E.moved(g.t))/2;
    I top=0,at=0;
    for(I i=0;i<g.n;i++){
        B y((S/g.n)*i,(S/g.n)*(i+1));
        auto &[l,m,k,Ly,My,Lyy,Myy]=parts[i];
        B L=l[0], M=m[0];
        Series ell=series(l,lambda), mm=series(m,lambda), K=series(k,lambda);
        Series X=divide(times({y,0,0},K,g.t),E,g.t);
        Series w=divide(times(E,mm,g.t),times(ell,ell,g.t),g.t);
        B DX=X.delta(g.t);
        B f1=-sq(e[0])*(My-2*M*Ly/L)/(L*L*L);
        B f2=-e[0]*sq(e[0])*(Myy-5*My*Ly/L-2*M*Lyy/L+8*M*sq(Ly)/sq(L))/sq(sq(L));
        I charge=narrow(W(1210000)*(g.t*DX).mag());
        f2=inflate(f2,charge);
        B Xt=(y*k[3]-X.a*e[3])/e[0];
        B wt=(e[3]*M+e[0]*m[3])/sq(L)-2*w.a*l[3]/L;
        B f0=(wt+f1*Xt)/speed;
        B image=clip(inflate(X.moved(g.t),1));
        I left=std::max<I>(0,up(W(image.l)*g.n,S)-1);
        I right=std::min<I>(g.n-1,down(W(image.h)*g.n,S));
        check(left<=right,"profile range");
        B V=slope[left],Q=quad[left];
        for(I j=left+1;j<=right;j++){V=hull(V,slope[j]);Q=hull(Q,quad[j]);}
        B residual=w.c+f1*X.c+f2*sq(DX)/2+g.mu*V*DX+sq(g.mu)*Q+f0*clock;
        I floor=g.weight_floor(image);
        I fee=up(W(residual.mag())*S,floor);
        if(fee>top){top=fee;at=i;}
        stats.bound("f0",f0);
        stats.bound("DX",DX);
    }
    stats.stats["nominal"]=top;
    stats.stats["max_cell"]=at;
    stats.dump();
}
