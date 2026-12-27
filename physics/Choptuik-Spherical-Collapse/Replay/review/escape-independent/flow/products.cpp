// Closed polynomial residuals from a single raw integer tensor.
// Store the full Laurent row (negative to positive frequencies).
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cctype>
#include <vector>
#include <stdexcept>
#include <string>
#include <sstream>
using namespace std;
using Z=mpz_class;
using Row=vector<Z>;
constexpr int p=PRECISION;
static const Z unit=Z(1)<<p;
void demand(bool b) { if(!b)throw runtime_error("integer invariant"); }
struct Field {
    vector<Row> v;
    Z err;
    Z size()const{Z s;for(auto& r:v)for(auto& x:r)s+=abs(x);return s;}
};
void add(Row& a,const Row& b,long k=1){
    if(b.empty())return;
    if(a.size()<b.size()){
        Row r(b.size());
        move(a.begin(),a.end(),r.begin()+(b.size()-a.size())/2);
        r.swap(a);
    }
    int j=(a.size()-b.size())/2;
    for(auto& x:b)a[j++]+=k*x;
}
Field operator+(Field a,const Field& b){
    a.v.resize(max(a.v.size(),b.v.size()));
    for(size_t i=0;i<b.v.size();++i)add(a.v[i],b.v[i]);
    a.err+=b.err;return a;
}
Field operator*(long k,Field a){
    for(auto& r:a.v)for(auto& x:r)x*=k;
    a.err*=abs(k);return a;
}
Field operator-(Field a,const Field& b){return move(a)+(-1*b);}
Field axis(const Field& a){
    demand(a.err==0);
    Field o;
    for(auto& r:a.v){
        Z x;for(int j=0;j<int(r.size());++j)x+=((j-int(r.size()/2))%2 ? -1:1)*r[j];
        o.v.push_back({x});
    }
    return o;
}
Field dr(const Field& a){
    demand(a.err==0);Field o;
    for(auto& r:a.v){
        int n=r.size()/2; Row d(n?2*n-1:1); Z sums[2];
        for(int j=n;j>=1;--j){
            sums[j%2]+=4*j*r[n+j];
            d[n-j]=d[n+j-2]=sums[j%2];
        }
        o.v.push_back(move(d));
    }return o;
}
Field dt(const Field& a){
    demand(a.err==0);Field o;
    for(size_t i=1;i<a.v.size();++i){
        Row d=a.v[i];for(auto& x:d)x*=i;o.v.push_back(move(d));
    }return o;
}
Field y(const Field& a){
    demand(a.err==0);
    Field o;
    for(auto& r:a.v){
        Row d(r.size()+2);
        for(size_t j=0;j<r.size();++j){
            demand(mpz_divisible_2exp_p(r[j].get_mpz_t(),2));
            d[j]+=r[j]>>2;d[j+1]+=r[j]>>1;d[j+2]+=r[j]>>2;
        }
        o.v.push_back(move(d));
    }return o;
}
// Flatten a signed polynomial into digits. Trailing powers of two are
// common across a whole field. Keep a positive and a negative buffer.
struct Pack {
    struct Piece { Z w,code; int n=0; };
    vector<Piece> pieces;
    int shift=p;
    Z total;
    Pack(const Field& a){
        for(auto& r:a.v){
            for(auto& x:r)if(x!=0)shift=min<unsigned long>(shift,mpz_scan1(x.get_mpz_t(),0));
        }
        for(auto& r:a.v){
            Piece b;
            for(auto& x:r)b.w+=abs(x);
            total+=b.w;
            b.n=r.size()/2;
            while(b.n && !r[r.size()/2+b.n])--b.n;
            pieces.push_back(move(b));
        }
    }
    void fill(const Field& a,int bytes){
        for(unsigned i=0;i<pieces.size();++i){
            auto& b=pieces[i]; if(!b.w)continue;
            auto& r=a.v[i];
            vector<unsigned char> pos((2*b.n+1)*bytes),neg(pos.size());
            Z val;
            for(int j=0;j<=2*b.n;++j){
                val=r[r.size()/2-b.n+j]>>shift;
                demand(mpz_sizeinbase(val.get_mpz_t(),2)<=(unsigned)8*bytes);
                mpz_export((val<0?neg:pos).data()+bytes*j,nullptr,-1,1,0,0,val.get_mpz_t());
            }
            mpz_import(val.get_mpz_t(),neg.size(),-1,1,0,0,neg.data());
            mpz_import(b.code.get_mpz_t(),pos.size(),-1,1,0,0,pos.data());
            b.code-=val;
        }
    }
};
Field operator*(const Field& a,const Field& b){
    Field out;
    Pack u(a),v(b);int sh=u.shift+v.shift;
    Z ab=u.total*v.total;
    out.err=((u.total+a.err)*(v.total+b.err)-ab+unit-1)>>p;
    int bits=mpz_sizeinbase(ab.get_mpz_t(),2);
    int bytes=max(1,(bits-sh+8)/8);
    if(ab==0){out.v={{0}};return out;}
    u.fill(a,bytes);v.fill(b,bytes);
    int hmax=a.v.size()+b.v.size()-1;
    for(int h=0;h<hmax;++h){
        int j0=max(0,h+1-(int)b.v.size()),j1=min(h+1,(int)a.v.size());
        Z prod,temp;
        int R=-1;
        for(int j=j0;j<j1;++j){
            auto& A=u.pieces[j];auto& B=v.pieces[h-j];
            if(!A.w || !B.w)continue;
            // If the row mass product is <2^p, omit it in full.
            if(mpz_sizeinbase(A.w.get_mpz_t(),2)+mpz_sizeinbase(B.w.get_mpz_t(),2)<=p){
                out.err+=1;continue;
            }
            int r=A.n+B.n;
            if(r>R){
                if(R>=0)prod<<=(r-R)*8*bytes;
                R=r;
            }
            temp=A.code*B.code;
            prod+=temp<<((R-r)*8*bytes);
        }
        if(R<0){out.v.push_back({0});continue;}
        demand(R<=1600 && h<140 && bytes<=256);
        vector<unsigned char> buf((2*R+1)*bytes);
        // Balanced digits via sign of the entire product and an incoming
        // carry of 0 or 1. The interval [-base/2,base/2) is unambiguous.
        demand(mpz_sizeinbase(prod.get_mpz_t(),2)<=8*buf.size());
        mpz_export(buf.data(),nullptr,-1,1,0,0,prod.get_mpz_t());
        Z half=Z(1)<<(8*bytes-1),base=2*half;int carry=0;
        Row r(2*R+1);
        for(int j=0;j<=2*R;++j){
            auto& x=r[j];mpz_import(x.get_mpz_t(),bytes,-1,1,0,0,buf.data()+bytes*j);
            x+=carry;carry=x>=half;
            if(carry)x-=base;
            if(prod<0)x=-x;
            if(sh>=p)x<<=sh-p;
            else {
                // Round symmetrically to nearest, ties towards +infinity.
                x+=Z(1)<<(p-sh-1);
                mpz_fdiv_q_2exp(x.get_mpz_t(),x.get_mpz_t(),p-sh);
            }
            if(j>R)demand(x==r[2*R-j]);
        }
        demand(carry==0);
        if(sh<p)out.err+=R+1;
        out.v.push_back(move(r));
    }
    return out;
}
struct Reader{
    const char* q;
    void skip(){while(isspace((unsigned char)*q))++q;}
    void take(char c){skip();demand(*q==c);++q;}
    bool next(){skip();if(*q!=',')return false;++q;return true;}
    Field field(){
        Field a;take('[');
        do {
            Row f;take('[');
            do{
                skip();const char* x=q;if(*q=='-')++q;
                demand(isdigit(*q));while(isdigit(*q))++q;
                demand(q-x<=46 && f.size()<193);
                f.emplace_back(string(x,q),10);
            }while(next());
            take(']');demand(a.v.size()<17);
            int n=f.size()-1;Row r(2*n+1);
            for(int i=0;i<=n;++i)r[n+i]=r[n-i]=f[i]<<(p-104-(i>0));
            a.v.push_back(move(r));
        }while(next());take(']');return a;
    }
};
Z mass(const Field& a){return a.size()+a.err;}
extern "C" int compute(const char* text,long step,long num,long den,char* out,size_t limit){
    try{
        demand(step==250||step==500);
        demand(num>0 && den>0 && num<=1L<<34 && den<=1L<<34);
        Reader r{text};r.take('[');
        array<Field,7> fields;
        for(int i=0;i<7;++i){if(i)r.take(',');fields[i]=r.field();}
        r.take(']');r.skip();demand(!*r.q);
        auto& [l,m,w,k,n,g,d]=fields;
        Field f=k+y(dr(k)), c=axis(l);
        Field nn=n*n;
        Field H=(2*y(k))*((l*g)*nn);
        Field ld=l*d;
        Field metric=axis(g); metric.v[0][0]-=unit;
        Field Lr=(2*step*den)*dt(l)+num*((y(dr(l))-dr(l))+c*ld);
        Field Mr=(2*step*den)*dt(m)+num*((y(dr(m))-dr(m)+m)-(c*(l*n))*(H-3*ld));
        Z z[7]={2*den*mass(f-l),2*den*mass(l*w-m),
                den*mass(k*((2*f)*n+k*y(dr(n))-w)),
                2*den*(mass(metric)+mass(dr(g)-H)),
                den*mass(k*((2*f)*d+k*y(dr(d))-H)),
                2*mass(Lr),2*mass(Mr)};
        string result;
        for(auto& t:z)result+=t.get_str()+" ";
        demand(result.size()<limit);copy(result.begin(),result.end(),out);
        out[result.size()]=0;return 0;
    }catch(...){return -1;}
}
