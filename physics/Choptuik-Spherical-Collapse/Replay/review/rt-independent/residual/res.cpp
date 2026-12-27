// Two parity folds, exact products over Proth fields, and integer CRT.
// All Fourier and Laurent partners are present during the transform.
#include <gmpxx.h>
#include <array>
#include <algorithm>
#include <atomic>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
using namespace std;
using Z=mpz_class;
using W=unsigned long;
using Wide=__uint128_t;
using V=vector<W>;
static_assert(sizeof(unsigned long)==8);

void demand(bool ok,const char* why){
    if(!ok)throw runtime_error(why);
}
template<class F> void jobs(int n,int workers,F fn){
    atomic<int> next(0);
    vector<thread> pool;
    for(int i=0;i<workers;i++)pool.emplace_back([&](){
        while(true){
            int j=next.fetch_add(1);
            if(j>=n)break;
            fn(j);
        }
    });
    for(auto& t:pool)t.join();
}
struct Pair{Z re,im;};
struct Reference{
    int M,N,scale,base;
    Z mu;
    vector<Pair> fields;
    const Pair& at(int f,int m,int n) const {
        static const Pair zero{};
        if(m>=M||n>=N)return zero;
        return fields[(f*M+m)*N+n];
    }
    Reference(string file,int m,int n,int s,int b):M(m),N(n),scale(s),base(b),fields(4*m*n){
        ifstream f(file,ios::binary);demand(f.good(),"open");
        ostringstream copy;copy<<f.rdbuf();demand(!f.bad(),"read");
        string source=copy.str();
        size_t pos=0;
        auto literal=[&](const string& a){
            demand(source.compare(pos,a.size(),a)==0,"table syntax");
            pos+=a.size();
        };
        auto integer=[&](Z& x){
            size_t a=pos;
            if(source.at(pos)=='-')pos++;
            size_t b=pos;
            while(pos<source.size()&&source[pos]>='0'&&source[pos]<='9')pos++;
            demand(pos>b&&pos-b<=220,"decimal length");
            if(pos==b+1&&source[b]=='0')x=0;
            else x=Z(source.substr(a,pos-a),10);
        };
        literal("mu_MultiField\nDyadicQ\nTwoExp -"+to_string(base)+"\ncoeff ");
        integer(mu);
        literal("\nMultiField\nnum_comp 4\n");
        for(int i=0;i<4;i++){
            literal("Field\nTwoExp -"+to_string(scale)+"\noff_m 0\noff_n 0\nnum_m "+
                    to_string(M)+"\nnum_n "+to_string(N)+"\n(");
            for(int t=0;t<M;t++){
                literal(t?",(":"(");
                for(int j=0;j<N;j++){
                    auto& p=fields[(i*M+t)*N+j];
                    literal(j?",(":"(");integer(p.re);literal(",");integer(p.im);literal(")");
                    if((t%2)!=(i==3)||(!i&&!(j%2)))demand(!p.re&&!p.im,"parity");
                    if(!t)demand(!p.im,"reality");
                    if(i==3&&t==1&&!j)demand(!p.re,"gauge");
                }
                literal(")");
            }
            literal(")\n");
        }
        demand(pos==source.size()&&mu>0,"table end or scale");
    }
};
struct Mod{
    W p,neg_inv,r2,one,z;
    W add(W a,W b)const{W t=a+b;return t<p?t:t-p;}
    W sub(W a,W b)const{return a>=b?a-b:p-(b-a);}
    W twice(W a)const{return add(a,a);}
    W four(W a)const{return twice(twice(a));}
    W mul(W a,W b)const{
        Wide x=Wide(a)*b;
        W v=W(x)*neg_inv;
        W t=W((x+Wide(p)*v)>>64);
        return t>=p?t-p:t;
    }
    W encode(W a)const{return mul(a,r2);}
    W reduce(const Z& x)const{return encode(mpz_fdiv_ui(x.get_mpz_t(),p));}
    W power(W x,W n)const{
        W s=one;
        for(;n;n>>=1,x=mul(x,x))if(n&1)s=mul(s,x);
        return s;
    }
    W root(int n)const{return power(z,(W(1)<<32)/n);}
    Mod(W q,W g):p(q){
        demand((W(1)<<61)<p&&p<(W(1)<<62)&&g<p&&p%2,"modulus");
        neg_inv=1;
        for(int j=0;j<6;j++)neg_inv*=2-p*neg_inv;
        neg_inv=-neg_inv;
        demand(neg_inv*p==~W(0),"inverse");
        one=(Wide(1)<<64)%p;
        r2=(Wide(one)*one)%p;
        z=encode(g);
        // An element of order 2^32 modulo every prime divisor forces primality.
        demand(power(z,W(1)<<31)==p-one,"Proth certificate");
    }
};
struct Plan{
    const Mod& F;
    int N;
    vector<int> bitrev;
    V powers;
    Plan(const Mod& f,int n):F(f),N(n),bitrev(n),powers(n){
        demand(n>1&&!(n&(n-1)),"transform size");
        for(int i=1;i<n;i++)bitrev[i]=(bitrev[i/2]>>1)+(i%2)*(n/2);
        W r=F.root(n);
        powers[0]=F.one;
        for(int i=1;i<n;i++)powers[i]=F.mul(r,powers[i-1]);
        demand(powers[n/2]==F.p-F.one,"root");
    }
    void transform(W* v,bool backward)const{
        for(int i=0;i<N;++i)if(bitrev[i]>i)swap(v[i],v[bitrev[i]]);
        for(int w=1;w<N;w*=2){
            int d=N/(2*w);
            for(int j=0;j<N;j+=2*w){
                for(int k=0;k<w;k++){
                    W a=v[j+k],b=F.mul(v[j+k+w],powers[k*d]);
                    v[j+k]=F.add(a,b);v[j+k+w]=F.sub(a,b);
                }
            }
        }
        if(backward)reverse(v+1,v+N);
    }
};
int rounded_size(int m){
    int k=2;
    while(k<=2*m)k*=2;
    return k;
}
struct Product{
    const Reference& A;
    int M,N,T,D;
    const Mod& F;
    Plan time,space;
    V trans;
    Product(const Reference& r,const Mod& f):A(r),M(A.M),N(A.N),T(rounded_size(M)),
        D(rounded_size(N)),F(f),time(f,T),space(f,D),trans(T*D){
        demand(M%2==0&&N%2==0,"even dimensions");
    }
    void change(V& v,bool inverse){
        // Radial transform then transpose the time lines, transform, transpose back.
        for(int t=0;t<T;t++)space.transform(v.data()+t*D,inverse);
        constexpr int tile=16;
        for(int t=0;t<T;t++)for(int x=0;x<D;x++)trans[x*T+t]=v[t*D+x];
        for(int x=0;x<D;x++)time.transform(trans.data()+x*T,inverse);
        for(int x=0;x<D;x+=tile)for(int t=0;t<T;t++)for(int k=x;k<min(D,x+tile);k++)
            v[t*D+k]=trans[k*T+t];
    }
    void run(V& target){
        W I=F.root(4);
        array<V,7> a;
        for(int row=0;row<7;row++){
            auto& v=a[row];
            v.assign(T*D,0);
            int field=(row+1)/2,mo=field==3,no=!(row&1);
            for(int m=mo;m<M;m+=2)for(int n=no;n<N;n+=2){
                const auto& x=A.at(field,m,n);
                W re=F.reduce(x.re),im=F.mul(I,F.reduce(x.im));
                int t=m/2,j=n/2,rt=(T-t-mo)%T,rj=(D-j-no)%D;
                v[t*D+j]=v[t*D+rj]=F.add(re,im);
                v[rt*D+j]=v[rt*D+rj]=F.sub(re,im);
            }
            change(v,false);
        }
        for(int t=0;t<T;t++)for(int x=0;x<D;x++){
            W u=time.powers[t],v=space.powers[x];
            int j=t*D+x;
            W A0=a[0][j],B=a[1][j],C=a[2][j],L=a[3][j],E=a[4][j],Y=a[5][j],Z0=a[6][j];
            W h=F.mul(v,F.mul(A0,F.sub(A0,F.four(C))));
            W b2=F.four(F.mul(B,B));
            W r1=F.add(F.mul(F.sub(B,L),A0),F.twice(F.sub(F.mul(u,F.mul(Y,Z0)),F.mul(B,E))));
            W r2=F.add(h,F.sub(F.twice(b2),F.four(F.mul(v,F.mul(C,C)))));
            W r3=F.sub(F.four(F.mul(u,F.sub(F.mul(Y,Y),F.mul(v,F.mul(Z0,Z0))))),F.add(h,b2));
            W r4=F.sub(F.mul(B,Y), F.mul(v,F.mul(C,Z0)));
            a[0][j]=F.four(r1);
            a[1][j]=r2;
            a[2][j]=r3;
            a[3][j]=F.four(F.twice(r4));
        }
        target.resize(4*M*N*2);
        W factor=F.power(F.encode(2*T*D),F.p-2);
        demand(F.mul(factor,F.encode(2*T*D))==F.one,"normalization");
        W real=F.mul(factor,1),imag=F.mul(real,F.sub(0,I));
        for(int field=0;field<4;field++){
            V& v=a[field];
            change(v,true);
            for(int t=0;t<M;t++)for(int x=0;x<N;x++){
                int rt=(T-t-(field==3))%T,rx=(D-x-(field==0))%D;
                W y=v[t*D+x],z=v[rt*D+x];
                demand(y==v[t*D+rx],"reflection");
                if((field==3&&t==M-1)||(field==0&&x==N-1))demand(!y&&!z,"outside");
                int j=((field*M+t)*N+x)*2;
                target[j]=F.mul(F.add(y,z),real);
                target[j+1]=F.mul(F.sub(y,z),imag);
            }
        }
    }
};
struct Combine{
    Z product,half;
    vector<Z> coeff;
    Combine(const vector<Mod>& f):product(1){
        for(auto& m:f)product*=m.p;
        half=product>>1;
        for(auto& m:f){
            Z z=m.p,d=product/z,t;
            demand(mpz_invert(t.get_mpz_t(),d.get_mpz_t(),z.get_mpz_t())!=0,"CRT inverse");
            coeff.push_back(t*d);
        }
    }
    void recover(Z& value,const vector<V>& v,int k)const{
        value=0;
        for(size_t i=0;i<v.size();i++)mpz_addmul_ui(value.get_mpz_t(),coeff[i].get_mpz_t(),v[i][k]);
        value%=product;
        if(value>half)value-=product;
    }
};
Z add_weight(const Z& mass,int degree,int highest,int shift){
    return mass<<((degree!=0)+shift*(highest-degree));
}
Z time_sum(const vector<Z>& rows){
    Z total;
    int top=rows.size()-1;
    for(int m=top;m>=0;m--)total=65*total+add_weight(rows[m],m,top,6);
    return total;
}
void bounds(const Reference& B,const Reference& A,const vector<Mod>& fields,int workers,bool trace){
    const int M=B.M,N=B.N,offset=B.scale-A.scale;
    vector<Z> diff(M),unweighted(M),base(M);
    demand(offset>=0&&M>=A.M&&N>=A.N,"coarse alignment");
    jobs(M,workers,[&](int m){
        for(int n=N-1;n>=0;n--){
            Z diff_mass,unweighted_mass,base_mass;
            for(int i=0;i<4;i++){
                const auto& v=B.at(i,m,n);
                const auto& a=A.at(i,m,n);
                diff_mass+=abs(v.re-(a.re<<offset))+abs(v.im-(a.im<<offset));
                base_mass+=abs(a.re)+abs(a.im);
                unweighted_mass+=abs(v.re)+abs(v.im);
            }
            diff[m]=5*diff[m]+add_weight(diff_mass,n,N-1,2);
            base[m]=5*base[m]+add_weight(base_mass,n,N-1,2);
            unweighted[m]+=unweighted_mass<<((m!=0)+(n!=0));
        }
    });
    Z mass;
    for(auto& z:unweighted)mass+=z;
    Combine lift(fields);
    Z cap=24*mass*mass;
    demand(2*cap<lift.product,"CRT range");
    vector<V> modular(fields.size());
    jobs(fields.size(),workers,[&](int i){
        Product(B,fields[i]).run(modular[i]);
    });
    vector<Z> sums[4];
    for(auto& r:sums)r.resize(2*M);
    vector<string> dumps(trace?4*M:0);
    jobs(4*M,workers,[&](int index){
        int f=index/M,t=index%M,m=2*t+(f==3);
        Z radial_tail[2],quotient[2],value;
        Z& norm=sums[f][m];
        ostringstream record;
        for(int n=2*N-1;n>=0;n--){
            Z pair_mass;
            const auto& v=B.at(f,m,n);
            bool quadratic=(n%2)==(f==0);
            for(int k=0;k<2;++k){
                if(quadratic){
                    lift.recover(value,modular,((f*M+t)*N+n/2)*2+k);
                    demand(abs(value)<=cap,"quadratic cap");
                }else value=0;
                if(trace)record<<value<<" ";
                if(n<N&&m<M&&(f||n%2)){
                    const Z& a=k?v.im:v.re;
                    Z lin=(n+1)*a+2*radial_tail[k];
                    if(f&&n%2==0)lin+=2*quotient[k];
                    value+=4*B.mu*lin;
                    value+=(m*(k?v.re:-v.im))<<(B.scale+1);
                    radial_tail[k]+=n*a;
                    if(n%2&&f){
                        const auto& z=B.at(0,m,n);
                        const Z& aa=k?z.im:z.re;
                        if(f==1)quotient[k]=aa+2*a-quotient[k];
                        else if(f==2)quotient[k]=-aa-quotient[k];
                        else quotient[k]=2*a-quotient[k];
                    }
                }
                if(trace)record<<value<<" ";
                pair_mass+=abs(value);
            }
            norm=5*norm+add_weight(pair_mass,n,2*N-1,2);
        }
        if(trace)dumps[index]=record.str();
    });
    cout<<"mu "<<B.mu<<"\nscalar "<<A.mu<<"\nmass "<<mass<<"\ncrt "<<lift.product<<"\n";
    cout<<"diff "<<time_sum(diff)<<"\nbase "<<time_sum(base)<<"\n";
    for(int i=0;i<4;i++)cout<<"row"<<i<<" "<<time_sum(sums[i])<<"\n";
    if(trace)for(int k=0;k<4*M;k++)cout<<"coeff"<<k<<" "<<dumps[k]<<"\n";
}
int integer_arg(char* p,int limit){
    int k=stoi(p);
    demand(k>0&&k<=limit,"argument");return k;
}
int main(int argc,char** argv){
    try{
        demand(argc==11||argc==12,"invocation");
        int workers=integer_arg(argv[4],64);
        Reference B(argv[1],integer_arg(argv[5],450),integer_arg(argv[6],1350),
                    integer_arg(argv[7],650),integer_arg(argv[7],650));
        Reference A(argv[2],integer_arg(argv[8],41),integer_arg(argv[9],101),
                    integer_arg(argv[10],70),32);
        vector<Mod> fields;
        ifstream f(argv[3]);
        W prime,root;
        while(f>>prime>>root)fields.emplace_back(prime,root);
        demand(f.eof()&&fields.size()==22,"moduli");
        demand(argc!=12||(B.M<=32&&B.N<=32),"dump size");
        bounds(B,A,fields,workers,argc==12);
        return 0;
    }catch(const exception& e){
        cerr<<"error: "<<e.what()<<"\n";
        return 1;
    }
}
