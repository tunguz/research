// Independent enclosures of the seven trial fields on each closed box.
// See ranges.md. Compile as C++20 with -O3 -ffp-contract=off -lz.
#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <thread>
#include <vector>
#include <bit>
#include <unistd.h>
#include <fcntl.h>
#include <zlib.h>
#ifdef __FAST_MATH__
#error "Fast math would invalidate the error proof."
#endif

using namespace std;
using File = filesystem::path;
using I = __int128;
using V = vector<double>;
constexpr I pot(int power){ I q=1; for(int i=0;i<power;++i)q*=10; return q; }
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53
              && sizeof(double)==8 && endian::native==endian::little);
void require(bool ok, const string &why){ if(!ok)throw runtime_error(why); }
void fp_check(){
    volatile double tiny=0x1p-1022;
    require(fegetround()==FE_TONEAREST && tiny*0.5!=0 &&
            !fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO|FE_UNDERFLOW), "floating environment");
}
struct Big { I hi,lo; };  // signed integer hi*10^30+lo
struct Reader {
    vector<char> src;
    const char *p,*end;
    explicit Reader(File f) : src(4<<20) {
        gzFile g=gzopen(f.c_str(),"rb");
        require(g!=nullptr, "missing "+f.string());
        int n=gzread(g,src.data(),src.size());
        bool valid=n>0 && n<int(src.size()) && gzeof(g);
        require(gzclose(g)==Z_OK && valid, "invalid gzip or oversized "+f.string());
        p=src.data();
        end=p+n;
    }
    void space(){ while(*p==' '||*p=='\n'||*p=='\t'||*p=='\r') ++p; }
    bool take(char c){ space(); if(*p==c){ ++p; return true; } return false; }
    void want(char c){ if(!take(c))throw runtime_error(string("expected ")+c); }
    static I dec(const char *s, const char *q){
        I u=0;
        while(s<q)u=u*10+(*s++-'0');
        return u;
    }
    Big integer(bool shape) {
        bool neg=take('-');
        const char *s=p;
        while(*p>='0' && *p<='9') ++p;
        if(s==p || p-s>(shape?60:37) || (*s=='0' && p-s!=1))throw runtime_error("invalid input integer");
        const char *m=(shape && p-s>30)? p-30:s;
        I a=dec(s,m),b=dec(m,p);
        return neg?Big{-a,-b}:Big{a,b};
    }
    template<class Store> void parse(int T,int R,bool shape,Store store){
        want('[');
        for(int f=0;f<7;f++){
            if(f)want(',');
            want('[');
            int k=0;
            do {
                require(k<T,"time degree");
                want('[');
                int j=0;
                do {
                    if(j==R)throw runtime_error("radial degree");
                    store((f*T+k)*R+j,integer(shape));
                    j++;
                }while(take(','));
                want(']');
                ++k;
            }while(take(','));
            want(']');
        }
        want(']');space();
        require(p==end,"trailing bytes");
    }
};
// 24 times the coefficients of the Lagrange polynomials at -2,-1,0,1,2.
constexpr int stencil[5][5]={{0,0,24,0,0},{2,-16,0,16,-2},{-1,16,-30,16,-1},
                             {-2,4,0,-4,2},{1,-4,6,-4,1}};
double big_value(I a,I b){
    constexpr I d=pot(30);
    a+=b/d; b%=d;
    if(a<0&&b>0){a++;b-=d;}
    if(a>0&&b<0){a--;b+=d;}
    return (double(a)*double(d)+double(b))*0x1p-164;
}
string filename(int k,bool shape=false){
    char s[32]; snprintf(s,sizeof(s),shape?"%03d.gz":"%04d.gz",k);return s;
}
struct Proposal {
    int T,R;
    vector<V> node;
    array<double,7> price{};
    Proposal(int t,int r,int h):T(t),R(r),node(h,V(7*t*r)){}
    void read(int h,File f){
        Reader(f).parse(T,R,false,[&](int i,Big b){ node[h][i]=double(b.lo)*0x1p-104; });
    }
    void shape(File tmp,int k){
        vector<vector<Big>> samples(5,vector<Big>(7*T*R));
        for(int h=0;h<5;h++){
            File f=tmp/"stage4-shape"/"lin"/to_string(h-2)/filename(k,true);
            Reader(f).parse(T,R,true,[&](int i,Big b){ samples[h][i]=b; });
        }
        for(int i=0;i<7*T*R;i++){
            Big center=samples[2][i];node[0][i]=big_value(center.hi,center.lo);
            constexpr double A=3.63e-6*0x1p27;
            double r=0;
            for(int j=4;j>=1;j--){
                I a=0,b=0;
                for(int h=0;h<5;h++){
                    a+=stencil[j][h]*samples[h][i].hi;
                    b+=stencil[j][h]*samples[h][i].lo;
                }
                r=A*(r+abs(big_value(a,b))/24.0);
            }
            price[i/(T*R)]+=r;
        }
        for(double &x:price)x*=1+0x1p-37;
    }
};
// Rows of phase Bernstein coefficients as signed weights on node values.
using Row=array<double,9>;
using Matrix=vector<Row>;
Matrix weights(int p,int d){
    if(!d) return {Row{1.0}};
    require(d<=384 && p<d && p>=0, "phase grid");
    Matrix out(9);
    for(int h=0;h<9;h++){
        I a[9]={1},den=1;
        for(int j=0;j<=8;j++)if(j!=h){
            int l=8*p-j*d,r=l+8;
            for(int i=8;i>0;i--)a[i]=a[i]*l+a[i-1]*r;
            a[0]*=l;
            den*=d*(h-j);
        }
        int choose=1;
        for(int i=0;i<=8;i++){
            out[i][h]=double(a[i])/double(den*choose);
            choose=choose*(8-i)/(i+1);
        }
    }
    return out;
}
struct Grid {
    int n,s,T,R;
    V basis,curv;
    Grid(int cells,int sub,int nt,int nr):n(cells),s(sub),T(nt),R(nr),basis((n+1)*R),curv(T*R){
        require(n>=512&&n<=4096&&has_single_bit(unsigned(n))&&s>=2&&s<=64&&has_single_bit(unsigned(s)), "mesh");
        // Integer recurrence rounded toward zero at scale 2^60.
        for(int i=0;i<=n;i++){
            int x=2*i-n;
            I u=I(1)<<60,v=(u*x)/n;
            for(int j=0;j<R;j++){
                double y=double(u)*0x1p-60;
                require(abs(y)<=1+0x1p-43,"basis instability");
                basis[j*(n+1)+i]=y;
                I z=(2*x*v)/n-u;
                u=v;v=z;
            }
        }
        for(int k=0;k<T;k++)for(int j=0;j<R;j++){
            double j2=j*j;
            double q=k*(k-1)/(2.*s*s)+j2*(j2-1)/(6.*n*n);
            require(q<=1200,"curvature weight");
            curv[k*R+j]=q;
        }
    }
};
// A node carries the t, y coefficients and all vertex values in one vector.
struct Field {
    vector<V> blocks;
    V masses;
    int n,s,N,M;
    Field(Grid const& g,Proposal const& a,int f):n(g.n),s(g.s),N(g.T*g.R),M((n+1)*(s+1)){
        for(auto& src:a.node){
            blocks.emplace_back(N+M,0);
            V& block=blocks.back();
            copy_n(src.data()+f*N,N,block.data());
            double mass=0;for(int k=0;k<N;k++)mass+=abs(block[k]);
            masses.push_back(mass);
            V b(g.R);
            for(int k=0;k<=s;k++){
                double time=double(2*k-s)/s;
                fill(b.begin(),b.end(),0);
                for(int j=g.T-1;j>=0;j--)
                    for(int h=0;h<g.R;h++) b[h]=time*b[h]+block[j*g.R+h];
                double *z=block.data()+N+(n+1)*k;
                for(int h=0;h<g.R;h++){
                    double val=b[h];
                    const double *v=g.basis.data()+h*(n+1);
                    for(int i=0;i<=n;i++) z[i]+=val*v[i];
                }
            }
        }
    }
    void bounds(Grid const& g,Matrix const& w,V& out,int f) const {
        V row(N+M),lo(M,INFINITY),hi(M,-INFINITY);
        for(auto& u:w){
            double mass=0;
            fill(row.begin(),row.end(),0);
            for(size_t h=0;h<blocks.size();h++){
                double factor=u[h];
                mass+=abs(factor)*masses[h];
                const double *a=blocks[h].data();
                for(int i=0;i<N+M;i++)row[i]+=factor*a[i];
            }
            double curvature=0;
            for(int i=0;i<N;i++)curvature+=abs(row[i])*g.curv[i];
            double charge=curvature*(1+0x1p-37)+0x1p-37*mass;
            for(int i=0;i<M;i++){
                lo[i]=min(lo[i],row[N+i]-charge);
                hi[i]=max(hi[i],row[N+i]+charge);
            }
        }
        for(int k=0;k<s;k++)for(int i=0;i<n;i++){
            int j=k*(n+1)+i,e=(k*n+i)*14+2*f;
            out[e]=min(min(lo[j],lo[j+1]),min(lo[j+n+1],lo[j+n+2]));
            out[e+1]=max(max(hi[j],hi[j+1]),max(hi[j+n+1],hi[j+n+2]));
        }
    }
};
struct Sink {
    File name;
    int fd;
    Matrix weight;
    Sink(File f,int p,int d):name(f),fd(open((f.string()+".partial").c_str(),O_CREAT|O_TRUNC|O_WRONLY,0644)),weight(weights(p,d)){
        require(fd>=0, "cannot write "+name.string());
    }
    void save(int slab,V const& data)const{
        for(size_t i=0;i<data.size();i+=2){
            if(!(data[i]<=data[i+1] && abs(data[i])<1e25 && abs(data[i+1])<1e25))
                throw runtime_error("non-finite endpoint");
        }
        size_t len=sizeof(double)*data.size();
        require(pwrite(fd,data.data(),len,slab*len)==ssize_t(len),"short write");
    }
    void commit(){
        require(close(fd)==0,"close");
        filesystem::rename(name.string()+".partial",name);
    }
};
constexpr int edge64[15]={15,20,24,32,48,64,96,128,192,256,384,512,768,1024,1536};
int endslab(int group){ return group<3?320:group<5?275:230; }
void produce(File tmp,File output,string stage,int threads,int override_s,int override_n,int group){
    bool shape=stage=="pred",prefix=stage=="prefix",suffix=stage=="suffix",base=stage=="base";
    require(shape||base||prefix||suffix||stage=="cut","unexpected stage");
    bool late=prefix||suffix;
    int T=shape?24:suffix?15:17, R=shape?273:suffix?145:193;
    int sub=override_s?override_s:prefix?2:suffix?4:16;
    Grid grid(override_n?override_n:late?512:1024,sub,T,R);
    int charts=prefix?14:suffix?8:1;
    int ns=prefix?120:suffix?endslab(group):129;
    vector<Sink> targets;
    for(int i=0;i<charts;i++){
        string key=stage; int p=0,d=(shape||base)?0:1;
        if(prefix){
            key="p"+to_string(i);
            int a=i?edge64[i]:12,b=i?edge64[i+1]:24;
            require(a%(b-a)==0 && 1536%(b-a)==0,"prefix group");
            p=a/(b-a);d=1536/(b-a);
        }
        if(suffix){key="g"+to_string(group)+"b"+to_string(i);p=i;d=8;}
        targets.emplace_back(output/(key+".bin"),p,d);
    }
    if(shape)targets.emplace_back(output/"central.bin",0,0);
    atomic<int> ticket=0;
    vector<thread> pool;
    vector<exception_ptr> failure(threads);
    for(int worker=0;worker<threads;worker++)pool.emplace_back([&,worker](){
      try {
        fp_check();
        for(int k;(k=ticket++)<ns;){
            Proposal a(T,R,shape||base?1:9);
            if(shape)a.shape(tmp,k);
            else for(int h=0;h<int(a.node.size());h++){
                File dir=suffix ? tmp/"stage4-negative"/to_string(group)/to_string(h)
                               : tmp/"stage4-late"/to_string(-453000000LL*h)/(prefix?"1":"0");
                a.read(h,dir/filename(k));
            }
            vector<V> out(charts,V(14*sub*grid.n));
            for(int f=0;f<7;f++){
                Field one(grid,a,f);
                for(int j=0;j<charts;j++)one.bounds(grid,targets[j].weight,out[j],f);
            }
            if(shape){
                targets[1].save(k,out[0]);
                for(int i=0;i<sub*grid.n;i++)for(int f=0;f<7;f++){
                    double m=a.price[f]*(1+0x1p-40);
                    int j=i*14+2*f;
                    out[0][j]-=m; out[0][j+1]+=m;
                }
            }
            fp_check();
            for(int i=0;i<charts;i++)targets[i].save(k,out[i]);
        }
      } catch(...) {
        failure[worker]=current_exception();
        ticket=ns;
      }
    });
    for(auto &worker:pool)worker.join();
    for(auto &error:failure)if(error)rethrow_exception(error);
    for(auto &target:targets)target.commit();
    cout<<"generated "<<stage<<" "<<group<<" "<<ns<<" slabs, "<<sub<<" x "<<grid.n<<", "<<targets.size()<<" files"<<endl;
}
int main(int argc,char** argv){
    try {
        if(argc<5 || argc>8)throw runtime_error("usage: ranges RAW_ROOT OUTPUT_DIR pred|base|cut|prefix|suffix|all THREADS [SUBSTEPS [CELLS [GROUP]]]");
        fp_check();
        int workers=stoi(argv[4]),s=argc>5?stoi(argv[5]):0,n=argc>6?stoi(argv[6]):0,group=argc>7?stoi(argv[7]):-1;
        require(workers>=1 && workers<=64 && group>=-1 && group<14,"invalid workers or group");
        string chosen=argv[3];
        require(chosen=="all"||chosen=="pred"||chosen=="base"||chosen=="cut"||
                chosen=="prefix"||chosen=="suffix","unknown stage");
        require(group==-1||chosen=="suffix","group only valid with suffix");
        filesystem::create_directories(argv[2]);
        for(string stage:{"pred","cut","prefix","suffix","base"}){
            if(chosen!=stage && chosen!="all")continue;
            int first=stage=="suffix"?(group<0?0:group):-1;
            int last=stage=="suffix"?(group<0?13:group):-1;
            for(int j=first;j<=last;j++)produce(argv[1],argv[2],stage,workers,s,n,j);
        }
        return 0;
    } catch(exception const& e){ cerr<<e.what()<<endl;return 1; }
}
