// Independent integer check. No floating point or BLAS calls here.
#include <vector>
#include <cstdint>
#include <thread>
#include <atomic>
#include <stdexcept>
#include <algorithm>
using Z=__int128;
using L=int64_t;
using namespace std;
struct Pair {int row,value;};
constexpr L grid=L(1)<<27, shift=L(1)<<23, denom=grid*shift;
void demand(bool ok){if(!ok)throw runtime_error("integer check");}
Z mag(Z x){return x<0?-x:x;}
L ceiling(Z x,Z d){
    Z top=((x<<40)+d-1)/d;
    demand(top>=0 && top<(Z(1)<<62));
    return L(top);
}
template<class F> void each(int jobs,int n,F fn){
    atomic<int> cursor{0};
    atomic<bool> failed{false};
    vector<thread> threads;
    for(int i=0;i<jobs;i++)threads.emplace_back([&](){
        int j;
        try{while(!failed && (j=cursor++)<n)fn(j);}
        catch(...){failed=true;}
    });
    for(auto& t:threads)t.join();
    demand(!failed);
}
extern "C" int verify(int jobs,int n,int rows,const int* H,const L* full,const L* eta,
                     const int* Q,const int* powers,L* result,int count){
    try{
        demand(1<=jobs&&jobs<=64&&n>0&&n<=40000&&n<=rows&&rows<110000&&0<count&&count<=n);
        for(int i=0;i<rows;i++)demand(1<=H[i]&&H[i]<=64);
        vector<vector<Pair>> compact(n);
        vector<L> trunc(n);
        each(jobs,n,[&](int i){
            demand(eta[i]>=0&&eta[i]<denom);
            auto a=full+L(i)*rows;
            auto& list=compact[i];
            list.reserve(6500);
            L cost=0;
            for(int k=0;k<rows;k++){
                demand(-16*denom<a[k]&&a[k]<16*denom);
                L b=(a[k]+shift/2)>>23;
                demand(-2147483647<=b&&b<=2147483647);
                cost+=abs(a[k]-shift*b)*H[k];
                if(b)list.push_back({k,int(b)});
            }
            trunc[i]=cost;
        });
        each(jobs,count,[&](int j){
            int p=powers[j];
            demand(16<=p&&p<=34);
            auto x=Q+L(j)*n;
            L mass=0,hits=0;
            Z cost=0,width=0;
            for(int i=0;i<n;i++){
                L u=abs(L(x[i]));
                mass+=u;
                cost+=Z(u)*trunc[i];
                width+=Z(u)*eta[i];
            }
            demand(mass>0 && mass<(L(1)<<31));
            vector<L> column(rows);
            for(int i=0;i<n;i++)if(x[i]){
                L a=x[i];
                hits+=compact[i].size();
                for(Pair v:compact[i])column[v.row]+=L(v.value)*a;
            }
            Z amount=0;
            for(int k=0;k<rows;k++)amount+=H[k]*mag(Z(column[k])-(k==j?(Z(grid)<<p):0));
            // Round the three contributions separately, before reduction.
            Z d=(Z(H[j])<<p);
            L *out=result+6*j;
            out[0]=ceiling(amount,grid*d);
            out[1]=ceiling(cost,denom*d);
            out[2]=ceiling(width,denom*d);
            out[3]=ceiling(mass,d);
            out[4]=ceiling(mass,Z(1)<<p);
            out[5]=hits;
        });
        return 0;
    }catch(...){return 1;}
}
