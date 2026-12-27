// Certified exterior columns. All arithmetic, including the trial solution,
// uses integers. The proof on each box only needs the residual of that trial.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>

using Z = __int128_t;
using I = int64_t;
constexpr I mu=722873400, M=I(1)<<32, W=I(1)<<34, Q=I(1)<<48, U=I(1)<<42;
constexpr I fold=I(1)<<55;
constexpr int L=121, K=100, A=40;
inline void need(bool ok) { if(!ok) std::abort(); }
inline Z mag(Z a) { return a>=0 ? a : -a; }
inline Z up(Z a,Z b) {need(a>=0 && b>0); return (a+b-1)/b;}
struct P { I x=0,y=0; };
struct Line {
    int shift, row;
    std::array<P,K+L+1> f{};
};
struct Sector {
    int m0,n0,weight;
    std::vector<Line> lines;
};
std::array<Sector,10> sys;
std::array<I,A*2+1> time_weight;
std::array<I,K+1> reflected;
struct Box {int s,l,r,p,q; I bound=0;};
struct Task {Box box; std::vector<Box> children;};
inline Z norm2up(Z a,Z b){ // in twelfths, sqrt(2)<17/12
    a=mag(a); b=mag(b);
    return 12*std::max(a,b)+5*std::min(a,b);
}
inline I reflection(I x,I radius){
    return I((Z(x)*radius+fold/2)>>55);
}

// v is a Gaussian integer in units 1/Q. A small loss of precision in
// choosing v is harmless because it is checked against the full equation.
template<int h>
Z line_cost(const Line& row,const Box& box){
    constexpr I d=h==1 ? 5:25, e=h==1 ? 4:16;
    int p=box.p, mid=(p+box.q)/2;
    I aShift=I(box.q-p)/2*mu, bShift=I(box.r-box.l)/2*(M/2);
    I b=I((box.l+box.r)/2+row.shift)*(M/2);
    I minB=I(std::max({0,box.l+row.shift,-box.r-row.shift}))*(M/2);
    int j=K;
    if(h==2 && (j+p)%2==0) --j;
    // The last equation pays for the first zero trial coefficient after -L.
    int stop=std::max(-p,-L-h);
    P old{}, f1{};
    I error=0;
    Z total=0;
    for(;j>=stop;j-=h){
        P f{};
        if(j>=-L) f=row.f[j+L];
        // The reflected coefficient is only present for a singleton n.
        if(p>0 && p+j+p<=K){
            auto g=row.f[j+2*p+L];
            f.x+=reflection(g.x,reflected[p]);
            f.y+=reflection(g.y,reflected[p]);
        }
        I a=mu*(mid+j+1), c=mu*(mid+j+h-1);
        Z u=M*(Z(d)*f.x-Z(e)*f1.x)-e*(Z(c)*old.x+Z(b)*old.y);
        Z v=M*(Z(d)*f.y-Z(e)*f1.y)-e*(Z(c)*old.y-Z(b)*old.x);
        P z{};
        if(j>=-L){
            Z den=up(d*(Z(a)*a+Z(b)*b),Z(1)<<23);
            Z x=(a*(u>>23)+b*(v>>23))/den;
            Z y=(a*(v>>23)-b*(u>>23))/den;
            need(mag(x)<(Z(1)<<55) && mag(y)<(Z(1)<<55));
            z={I(x),I(y)};
        }
        Z cr=u-d*(Z(a)*z.x-Z(b)*z.y);
        Z ci=v-d*(Z(a)*z.y+Z(b)*z.x);
        // Bound both parameter perturbations separately in Euclidean norm.
        Z numerator=norm2up(cr,ci)+Z(12)*M*4*(d+e);
        if(aShift) numerator+=aShift*norm2up(d*z.x+e*old.x,d*z.y+e*old.y);
        if(bShift) numerator+=bShift*norm2up(d*z.x-e*old.x,d*z.y-e*old.y);
        I minA=mu*(p+j+1);
        I den0=std::max({minA,minB,(12*minA+5*minB)/13,(5*minA+12*minB)/13,
                          (4*minA+3*minB)/5,(3*minA+4*minB)/5});
        // Inductive Gaussian error radius, in the same units as z.
        Z radius=up(numerator,12*d*den0)+up(Z(e)*error,d);
        need(radius<(Z(1)<<59));
        error=I(radius);
        int mult=p==0 ? (j==0?2:4) : ((p==box.q && p+j==0)?1:2);
        total+=mult*(mag(z.x)+mag(z.y)+up(Z(17)*error,12));
        old=z; f1=f;
    }
    // The rest of each line propagates homogeneously with modulus <= e/d.
    if(box.q+j>=0) total+=2*up(Z(17)*error*e,12*(d-e));
    need(total<(Z(1)<<71));
    return total;
}

I bound(const Box& box){
    const Sector& sector=sys[box.s];
    Z total=0;
    for(const auto& row:sector.lines){
        Z cost=row.row==0 ? line_cost<2>(row,box):line_cost<1>(row,box);
        int index=std::abs(box.l+row.shift)-box.l;
        int factor=box.s<7 ? std::array<int,4>{20,60,6,25}[row.row] : 1;
        total+=cost*time_weight[index+A]*factor;
    }
    Z units=up(total,Z(2)*W*(Q/U)*sector.weight);
    need(units<(Z(1)<<62));
    return I(units);
}

void split(Box b,std::vector<Box>& out,bool subdivide) {
    b.bound=bound(b);
    if(!subdivide || b.bound*Z(100)<Z(67)*U || (b.r==b.l && b.p==b.q)){
        out.push_back(b);
        return;
    }
    Box c=b;
    if(3*(b.r-b.l)>b.q-b.p){
        b.r-=2*((b.r-b.l+2)/4);
        c.l=b.r+2;
    } else {
        b.q-=2*((b.q-b.p+2)/4);
        c.p=b.q+2;
    }
    split(b,out,true);
    split(c,out,true);
}

int main(int argc,char** argv){
    need(argc==5);
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    int workers=std::atoi(argv[3]), subdivide=std::atoi(argv[4]);
    need(0<workers && workers<=64 && (subdivide==0 || subdivide==1));
    for(I& t:time_weight){in>>t;need(t>0 && t<2*W);}
    for(I& r:reflected){in>>r;need(0<=r && r<=fold);}
    for(auto& s:sys){
        int n;
        in>>s.m0>>s.n0>>s.weight>>n;
        need(in.good() && n>=1 && n<=324 && s.weight>0 && s.weight<=60);
        s.lines.resize(n);
        for(auto& row:s.lines){
            in>>row.shift>>row.row;
            need(in.good() && -A<=row.shift && row.shift<=A && 0<=row.row && row.row<4);
            for(auto& f:row.f){
                in>>f.x>>f.y;
                need(in.good() && mag(f.x)<(Z(1)<<51) && mag(f.y)<(Z(1)<<51));
            }
        }
    }
    int n=0;
    in>>n;
    need(0<n && n<100000);
    std::vector<Task> jobs(n);
    for(auto& job:jobs){
        auto& b=job.box;
        in>>b.s>>b.l>>b.r>>b.p>>b.q;
        need(in.good() && 0<=b.s && b.s<10);
        auto& s=sys[b.s];
        need(0<=b.l && b.l<=b.r && b.r<800 && 0<=b.p && b.p<=b.q && b.q<2400);
        need(b.l%2==s.m0 && b.r%2==s.m0 && b.p%2==s.n0 && b.q%2==s.n0);
        need(b.p==b.q || b.p>=L+2);
    }
    std::string extra;
    need(!(in>>extra) && in.eof());
    std::atomic<int> next{0};
    std::vector<std::thread> pool;
    for(int i=0;i<workers;++i) pool.emplace_back([&]{
        for(int k;(k=next.fetch_add(1))<n;){
            auto& job=jobs[k];
            split(job.box,job.children,subdivide);
        }
    });
    for(auto& t:pool)t.join();
    for(auto& job:jobs) for(auto& b:job.children)
        out<<b.s<<" "<<b.l<<" "<<b.r<<" "<<b.p<<" "<<b.q<<" "<<b.bound<<"\n";
    out.flush();
    need(out.good());
}
