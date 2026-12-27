// Independent finite operator. No floating point, BLAS, GMP or legacy includes.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <thread>
#include <vector>
#include <fcntl.h>
#include <unistd.h>

using I = int64_t;
using W = __int128;
struct C { I x,y; };
struct Index {int r,m,n,part;};
static_assert(std::endian::native==std::endian::little && sizeof(Index)==16 && sizeof(C)==16);
constexpr I S=I(1)<<48, U=I(1)<<29, mu=90359175, F=I(1)<<61;
void insist(bool ok,const char* err) {
    if (!ok){ std::fprintf(stderr,"FAIL: %s\n",err); std::abort(); }
}
template<class A> std::vector<A> read_file(std::string name,size_t count) {
    std::ifstream f(name,std::ios::binary);
    std::vector<A> v(count);
    insist(f.read((char*)v.data(),count*sizeof(A)) && f.peek()==EOF,"length");
    return v;
}
int output(std::string path,I size){
    int f=open(path.c_str(),O_WRONLY|O_CREAT|O_EXCL,0600);
    insist(f>=0 && !ftruncate(f,size),"create new output");
    return f;
}
inline W nearint(W a,W b){return (a<0 ? -((-a+b/2)/b) : (a+b/2)/b);}
inline bool small(W x,W lim){return -lim<x && x<lim;}
inline I reflect(I x,I scale){
    return I((W(x)*scale+(W(1)<<60))>>61);
}
struct Task {
    int M,N,L,O,rows;
    std::array<int,4> cost;
};
constexpr Task primary{58,174,34887,93297,4,{20,60,6,25}};
constexpr Task sharp{26,78,2925,17355,2,{1,1,0,0}};
int main(int argc,char** argv){
    insist(argc==4,"args");
    std::string name=argv[1],dir=std::string(argv[2])+"/";
    insist(name=="sharp"||name=="primary","system");
    auto [M,N,L,O,rows,cost]=(name=="primary"?primary:sharp);
    int jobs=std::stoi(argv[3]);
    insist(jobs>0&&jobs<=128,"threads");
    auto table=read_file<C>(dir+"stencil.i64",(2*rows-1)*rows*81*(N+101));
    auto reflectors=read_file<I>(dir+"reflect.i64",M*N);
    auto scalar=read_file<C>(dir+"scalar.i64",rows*41*101);
    auto index=read_file<Index>(dir+"index.i32",O);
    for(auto &t:table) insist(small(t.x,2*S)&&small(t.y,2*S),"stencil size");
    for(auto &t:scalar) insist(small(t.x,2*S)&&small(t.y,2*S),"scalar size");
    for(I a:reflectors) insist(a>=0&&a<=F,"attenuation");
    auto key=[](int r,int f,int j){return (r*100+f)*280+j;};
    std::vector<int> lookup(4*100*280,-1);
    int out=0;
    auto part=[&](int r,int f,int j,int t){
        insist(out<O,"layout");
        auto i=index[out];
        insist(i.r==r+1&&i.m==f&&i.n==j&&i.part==t,"ordering");
        return out++;
    };
    for(int side:{0,1}){
        for(int r=0;r<rows;r++)for(int f=r==3;f<M+40;f+=2)
            for(int j=r==0;j<N+100;j+=1+(r==0)){
                if(int(f>=M||j>=N)!=side) continue;
                lookup[key(r,f,j)]=part(r,f,j,0);
                if(f) part(r,f,j,1);
            }
        insist(out==(side?O:L),"dimensions");
    }
    int mat=output(dir+"operator.i64",I(L)*O*8),err=output(dir+"error.i64",I(L)*8);
    std::atomic<int> pos{0};
    auto work=[&](){
        std::vector<I> col(O);
        for(;;){
            int ii=pos++;
            if(ii>=L)break;
            auto [fld,m,n,imag]=index[ii];
            bool param=fld==4&&m==1&&n==0&&!imag;
            int a=fld==1?0:2*fld-3+n%2;
            int m0=param?0:m, n0=param?0:n;
            I allowance=0;
            std::fill(col.begin(),col.end(),0);
            for(int r=0;r<rows;r++) for(int f=r==3;f<=m0+40;f+=2){
                if(f<m0-40) continue;
                int step=r==0?2:1, five=r==0?25:5, four=r==0?16:4;
                int mult=4*(1+int(f>0))/((1+int(m0>0))*(1+int(n0>0)));
                C next{0,0},later{0,0};
                I b=I(f)*(U/2);
                int top=n0+100;
                if(step==2 && !(top%2))--top;
                for(int j=top;j>=0;j-=step){
                    C w{0,0};
                    if(param){
                        w=scalar[(r*41+f)*101+j];
                    } else {
                        for(int tm=0;tm<=int(m>0);tm++){
                            int u=f+(tm?m:-m);
                            if(u>40)continue;
                            int offset=((a*rows+r)*81+(u+40))*(N+101);
                            for(int rad=0;rad<=int(n>0);rad++){
                                int v=j+(rad?n:-n);
                                if(v>100)continue;
                                C c=table[offset+v+N];
                                if(tm||rad){
                                    I fac=reflectors[(tm?m:0)*N+(rad?n:0)];
                                    c={reflect(c.x,fac),reflect(c.y,fac)};
                                }
                                if(imag) c=tm?C{c.y,-c.x}:C{-c.y,c.x};
                                w.x+=c.x;w.y+=c.y;
                            }
                        }
                    }
                    // The exact time-zero forcing is real. The two rounded
                    // conjugate images used different normalizations.
                    if(!f) w.y=0;
                    // Divide out the radial stride before Gaussian division.
                    I d=mu*(j+1), e=mu*(j+step-1);
                    W x=nearint(W(U)*(five*w.x-four*later.x)-four*(W(e)*next.x+W(b)*next.y),five);
                    W y=nearint(W(U)*(five*w.y-four*later.y)-four*(W(e)*next.y-W(b)*next.x),five);
                    W norm=W(d)*d+W(b)*b;
                    W re=nearint(x*d+y*b,norm),im=nearint(y*d-x*b,norm);
                    insist(small(re,W(1)<<54)&&small(im,W(1)<<54),"transport size");
                    C v{I(re),I(im)};
                    int loc=lookup[key(r,f,j)];
                    insist(loc>=0 && (f||!v.y),"time axis");
                    int factor=mult*(1+int(j>0));
                    col[loc]=v.x*factor;
                    if(f) col[loc+1]=v.y*factor;
                    // l2 source error <6. Rounded first difference and
                    // stride division cost <13. Final rounding costs <1.
                    allowance+=I(cost[r])*mult*2*8*(2+13*U/std::max(d,b));
                    later=w; next=v;
                }
            }
            if(!param)col[ii]+=4*S;
            insist(allowance>0 && allowance<4*S,"budget");
            insist(pwrite(mat,col.data(),O*8,I(ii)*O*8)==I(O)*8 &&
                   pwrite(err,&allowance,8,I(ii)*8)==8,"write");
        }
    };
    std::vector<std::thread> pool;
    for(int j=0;j<jobs;j++)pool.emplace_back(work);
    for(auto& thread:pool)thread.join();
    insist(!close(mat)&&!close(err),"close");
}
