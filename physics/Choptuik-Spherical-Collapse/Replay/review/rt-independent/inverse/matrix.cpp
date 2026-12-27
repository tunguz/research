// Checked integer construction of the rectangular transport columns.
// A binary64 proposal has no evidentiary role. Test its difference equation.
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=__int128;
using L=int64_t;
constexpr L S=L(1)<<48, unit=L(1)<<32, mu=722873400;
constexpr Z fp=Z(1)<<71;
struct Raw {uint64_t lo; L hi; Z val() const {return Z(hi)*(Z(1)<<64)+lo;}};
static_assert(sizeof(Raw)==16);
struct C {Z a,b;};
struct Index {int field,m,n,part;};
static_assert(sizeof(Index)==16 && sizeof(int)==4);
struct Rate {L a,b;};
void require(bool p){if(!p)throw runtime_error("matrix invariant");}
Z norm(Z v){return v<0?-v:v;}
Z fl(Z v){return v/fp-(v%fp<0);}
L trial(double x){
    require(isfinite(x)&&abs(x)<0x1p56);
    return llround(x);
}
struct Plan {
    int fmax,kmax,nd,rows,ncols,param;
    const int *map;
    const Index *cols;
    const Raw *kernels,*weights;
    const int *division;
    L *matrix,*loss;
    C fetch(int sec,int u,int a,int b)const{
        if(abs(a)>40||abs(b)>100)return {0,0};
        auto p=kernels+2*((sec*nd+u)*41*101+abs(a)*101+abs(b));
        return {p[0].val(),(a<0?-1:1)*p[1].val()};
    }
    void make(int col)const{
        if(col==param)return;
        auto [field,m,n,part]=cols[col];
        int sec=field?field*2-1+(n&1):0;
        int cmn=(m?2:1)*(n?2:1);
        L *result=matrix+L(rows)*col;
        L error=0,largest=0;
        for(int u=0;u<nd;u++){
            int h=u==0?2:1, den=h==2?25:5, num=h==2?16:4;
            int gam=division[sec*nd+u];
            for(int f=(u==3);f<fmax;f+=2){
                if(abs(f-m)>40)continue;
                Rate prev{0,0},src{0,0};
                L B=L(f)*(unit/2);
                int top=n+100;
                if(h==2 && !(top&1))--top;
                for(int j=top;j>=0;j-=h){
                    int a=f-m,b=j-n;
                    C z=fetch(sec,u,a,b);
                    if(n){auto v=fetch(sec,u,a,j+n);z.a+=v.a;z.b+=v.b;}
                    if(m){
                        C y=fetch(sec,u,f+m,b);
                        if(n){auto v=fetch(sec,u,f+m,j+n);y.a+=v.a;y.b+=v.b;}
                        z.a+=part?-y.a:y.a;z.b+=part?-y.b:y.b;
                    }
                    if(gam&&a==0&&b<0&&(b%2)){
                        Z sum=Z(2)*mu*gam*(fp/unit);
                        z.a+=((-b)%4==1?sum:-sum);
                    }
                    if(part)z={-z.b,z.a};
                    auto mul=weights[(a+40)*(kmax)+(b+kmax-101)].val();
                    auto scale=[&](Z v)->L{
                        require(norm(v)<32*fp&&mul>=0);
                        Z product;
                        require(!__builtin_mul_overflow(v,mul,&product));
                        auto q=fl(product);
                        require(norm(q)<(Z(1)<<55));
                        largest=max(largest,L(norm(v)/fp+1));
                        return L(q);
                    };
                    Rate w{scale(z.a),scale(z.b)};
                    L D=mu*(j+1),E=mu*(j+h-1);
                    // (D+iB)v_j = F, with F in units of 1/(den*unit*S).
                    Z x=Z(unit)*(den*w.a-num*src.a)-num*(Z(E)*prev.a+Z(B)*prev.b);
                    Z y=Z(unit)*(den*w.b-num*src.b)-num*(Z(E)*prev.b-Z(B)*prev.a);
                    double inv=1./(den*(double(D)*D+double(B)*B));
                    L l=trial((double(x)*D+double(y)*B)*inv);
                    L r=trial((double(y)*D-double(x)*B)*inv);
                    Z rem=norm(den*(Z(D)*l-Z(B)*r)-x)+norm(den*(Z(D)*r+Z(B)*l)-y);
                    Z q=1+rem/(den*unit);
                    require(q<10000);
                    error=max(error,L(q));
                    if(!f)require(!r && !w.b);
                    int idx=map[(u*fmax+f)*kmax+j];
                    require(idx>=0&&idx+(f!=0)<rows);
                    L mult=4*(f?2:1)*(j?2:1)/cmn;
                    result[idx]=mult*l;
                    if(f)result[idx+1]=mult*r;
                    prev={l,r};src=w;
                }
            }
        }
        result[col]+=4*S;
        loss[col]=error+4*largest;
    }
};
extern "C" int construct(int fmax,int kmax,int fields,int rows,int cols,int param,
    const int *idx,const Index *keys,const Raw *k,const Raw *weights,const int *division,
    L *matrix,L *loss,int jobs){
    Plan p{fmax,kmax,fields,rows,cols,param,idx,keys,k,weights,division,matrix,loss};
    atomic<int> next{0},bad{-1};
    vector<thread> workers;
    for(int a=0;a<jobs;a++)workers.emplace_back([&](){
        int i;
        while(bad==-1 && (i=next++)<cols){
            try{p.make(i);}catch(...){bad=i;}
        }
    });
    for(auto& t:workers)t.join();
    return bad;
}
