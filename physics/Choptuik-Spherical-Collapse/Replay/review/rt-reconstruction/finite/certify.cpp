// Standalone enclosure of every product with a proposed real right inverse.
// Dense file dimensions and row counts are fixed by the two cuts.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <string>
#include <thread>
#include <vector>

namespace {
using Z=__int128;
using I=int64_t;
using U=uint64_t;
constexpr int remove_bits=20;
constexpr I unit=I(1)<<remove_bits;
struct Key { int field,m,n,part; };
struct Item { int row,weight; };
struct Large { int row; I weight; };
struct Basis {
    std::vector<Item> ordinary;
    std::vector<Large> large;
    I peak=0,fee=0,err=0;
};
struct Entry {
    int p;
    I mass;
    Z den,product,fee,err,bound;
    U terms;
};
static_assert(sizeof(Key)==16 && sizeof(int)==4 && std::endian::native==std::endian::little);
void require(bool b,const char* txt){
    if(!b){std::fprintf(stderr,"FAIL: %s\n",txt);std::abort();}
}
std::string digits(Z a){
    require(a>=0,"negative output");
    std::string out;
    do {out+=char('0'+a%10);a/=10;}while(a);
    std::reverse(out.begin(),out.end());
    return out;
}
template<class T>
std::vector<T> load(const std::string& path,size_t n){
    std::vector<T> data(n);
    std::ifstream f(path,std::ios::binary);
    require(f.read(reinterpret_cast<char*>(data.data()),n*sizeof(T))&&f.peek()==EOF,"file size");
    return data;
}
template<class F>
void parallel(int n,int jobs,F action) {
    std::atomic<int> cur=0;
    std::vector<std::thread> workers;
    for(int i=0;i<jobs;i++) workers.emplace_back([&]{
        for(;;){
            int k=cur++;
            if(k>=n)break;
            action(k);
        }
    });
    for(auto &worker:workers)worker.join();
}
void compress(Basis& b,const I* a,const std::vector<int>& h,I eta) {
    require(eta>=0 && eta<(I(1)<<50),"invalid operator enclosure");
    b.err=eta;
    for(int k=0;k<int(h.size());k++){
        I x=a[k];
        require(x>-(I(16)<<50) && x<(I(16)<<50),"operator size");
        I r=(x+unit/2)>>remove_bits;
        I e=std::abs(x-unit*r);
        require(e<=unit/2,"quantization");
        b.fee+=h[k]*e;
        b.peak=std::max(b.peak,std::abs(r));
        if(r){
            if(r>=INT32_MIN&&r<=INT32_MAX)b.ordinary.push_back({k,int(r)});
            else b.large.push_back({k,r});
        }
    }
    require(b.fee<(I(1)<<43),"quantization loss");
}
Entry inspect(int j,const std::vector<Basis>& a,const int* q,const std::vector<int>& h){
    Entry t{};
    t.p=*q++;
    require(t.p>=12&&t.p<=42,"witness exponent");
    const int n=int(a.size());
    for(int l=0;l<n;l++)if(q[l]){
        I w=std::abs(I(q[l]));
        auto &b=a[l];
        t.mass+=w;
        t.fee+=Z(w)*b.fee;
        t.err+=Z(w)*b.err;
        t.bound+=Z(w)*b.peak;
        t.terms+=b.ordinary.size()+b.large.size();
    }
    require(0<t.mass && t.mass<(I(1)<<31),"witness mass");
    require(t.bound<(Z(1)<<63),"dot range");
    // Unsigned arithmetic computes the exact residue. The preflight bound
    // shows its canonical signed lift is the mathematical dot product.
    thread_local std::vector<U> y;
    y.assign(h.size(),0);
    for(int l=0;l<n;l++)if(q[l]){
        auto &b=a[l];
        U z=U(q[l]);
        for(auto item:b.ordinary)y[item.row]+=z*U(item.weight);
        for(auto item:b.large)y[item.row]+=z*U(item.weight);
    }
    const Z one=Z(1)<<(50+t.p);
    t.den=one*h[j];
    for(int k=0;k<int(h.size());k++){
        const Z r=Z(std::bit_cast<I>(y[k]))*unit-(k==j?one:0);
        t.product+=(r<0?-r:r)*h[k];
    }
    require(t.product+t.err+t.fee<t.den,"finite defect");
    return t;
}
} // namespace

int main(int argc,char **argv){
    require(argc==4,"expected system, folder and worker count");
    std::string system=argv[1],folder=std::string(argv[2])+"/";
    int jobs=std::stoi(argv[3]);
    bool primary=system=="primary";
    require((primary||system=="sharp")&&jobs>0&&jobs<=128,"arguments");
    int n=primary?34887:2925,height=primary?93297:17355;
    std::array<int,4> weights=primary?std::array<int,4>{20,60,6,25}:std::array<int,4>{1,1,0,0};
    auto keys=load<Key>(folder+"index.i32",height);
    std::vector<int> h;
    int k=0;
    for(int side:{0,1})for(int r=1;r<=int(primary?4:2);r++)
        for(int m=(r==4);m<(primary?98:66);m+=2)
            for(int j=(r==1);j<(primary?274:178);j+=1+(r==1))
                if(side==int(m>=(primary?58:26)||j>=(primary?174:78)))
                    for(int t=0;t<=int(m>0);t++){
                        require(k<height&&(k<n)==(side==0),"block shape");
                        auto key=keys[k++];
                        require(key.field==r&&key.m==m&&key.n==j&&key.part==t,"row order");
                        h.push_back(weights[r-1]);
                    }
    require(k==height,"row count");
    auto errors=load<I>(folder+"error.i64",n);
    std::vector<Basis> a(n);
    {
        auto full=load<I>(folder+"operator.i64",size_t(n)*height);
        parallel(n,jobs,[&](int i){compress(a[i],full.data()+size_t(height)*i,h,errors[i]);});
    }
    auto q=load<int>(folder+"candidate.i32",size_t(n)*(n+1));
    std::vector<Entry> entries(n);
    parallel(n,jobs,[&](int j){
        entries[j]=inspect(j,a,q.data()+size_t(j)*(n+1),h);
        if(j%4096==0)std::fprintf(stderr,"%s checking column %d\n",system.c_str(),j);
    });
    std::ofstream text(folder+"columns.csv");
    text<<"i,field,m,n,part,p,mass,H,den,product,compression,matrix\n";
    U terms=0,nnz=0,exceptions=0;
    Z peak=0;
    for(int i=0;i<n;i++){
        auto id=keys[i];
        auto v=entries[i];
        text<<i<<','<<id.field<<','<<id.m<<','<<id.n<<','<<id.part<<','<<v.p<<','<<v.mass
            <<','<<h[i]<<','<<digits(v.den)<<','<<digits(v.product)<<','<<digits(v.fee)<<','<<digits(v.err)<<'\n';
        terms+=v.terms;
        peak=std::max(peak,v.bound);
        nnz+=a[i].ordinary.size()+a[i].large.size();
        exceptions+=a[i].large.size();
    }
    text.close();
    require(bool(text),"output");
    std::printf("{\"products\":%llu,\"dot_bound\":%s,\"nonzeros\":%llu,\"wide_entries\":%llu}\n",
        (unsigned long long)terms,digits(peak).c_str(),(unsigned long long)nnz,(unsigned long long)exceptions);
}
