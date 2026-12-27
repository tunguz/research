// Negative-side nodal residuals. Standalone GMP.
// Each polynomial uses only nonnegative Fourier frequencies in x=cos(theta).
// Pack symmetric rows at multiplication. Every arithmetic error is charged.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cctype>
#include <iostream>
#include <vector>
#include <fstream>
#include <cstring>
#include <stdexcept>
using std::vector;
using Z = mpz_class;
using Row=vector<Z>;
using Word=mp_limb_t;
constexpr int bits=GMP_NUMB_BITS;
static_assert(bits==64 && GMP_NAIL_BITS==0);
int P;
Z unit;
void check(bool b) { if(!b) throw std::runtime_error("invalid nodal calculation"); }
Z ceil_scaled(Z x) { check(x>=0); return (x+unit-1)>>P; }
int width(const Z& x) { return x==0?0:int(mpz_sizeinbase(x.get_mpz_t(),2)); }
struct Field {
    vector<Row> data;
    Z err;
    Field(int n=0):data(n) {}
    int size() const {return (int)data.size();}
    Z mass()const {
        Z m(0);
        for(const auto& r:data)for(int j=0;j<(int)r.size();j++)m+=abs(r[j])*(j?2:1);
        return m;
    }
    Z bound()const {return mass()+err;}
    void trim(){
        for(auto&r:data)while(!r.empty()&&r.back()==0)r.pop_back();
        while(!data.empty()&&data.back().empty())data.pop_back();
    }
    void append(const Field& b,int k=1){
        if(size()<b.size())data.resize(b.size());
        for(int i=0;i<b.size();++i){
            auto& a=data[i];
            const auto& x=b.data[i];
            if(a.size()<x.size())a.resize(x.size());
            for(size_t j=0;j<x.size();++j)a[j]+=k*x[j];
        }
        err+=std::abs(k)*b.err;
    }
};
Field operator+(Field x,const Field& y){x.append(y);return x;}
Field operator-(Field x,const Field& y){x.append(y,-1);return x;}
Field operator*(Field f,int t){
    for(auto&r:f.data)for(auto& x:r)x*=t;
    f.err*=std::abs(t);return f;
}
Field dz(const Field& f){
    check(f.err==0);
    Field v(std::max(0,f.size()-1));
    for(int j=1;j<f.size();j++)for(const auto& x:f.data[j])v.data[j-1].push_back(j*x);
    return v;
}
Field dy(const Field& f){
    check(f.err==0);
    Field v(f.size());
    for(int i=0;i<f.size();i++){
        const auto& a=f.data[i];
        auto& b=v.data[i];b.resize(a.size()+1);
        for(int j=int(a.size())-1;j>=1;--j)b[j-1]=b[j+1]+4*j*a[j];
    }
    v.trim();return v;
}
Field axis(const Field& f){
    check(f.err==0);
    Field z(f.size());
    for(int i=0;i<f.size();i++){
        Z x(0);const auto& a=f.data[i];
        for(int j=0;j<(int)a.size();j++)x+=a[j]*(j==0?1:(j&1?-2:2));
        z.data[i]={x};
    }
    return z;
}
Field ytimes(const Field& f){
    check(f.err==0);
    Field z(f.size());
    for(int i=0;i<f.size();i++){
        const auto& a=f.data[i];
        if(a.empty())continue;
        auto& b=z.data[i];b.resize(a.size()+1);
        for(int j=0;j<(int)a.size();j++){
            check(mpz_divisible_2exp_p(a[j].get_mpz_t(),2));
            Z t=a[j]>>2;
            b[j]+=2*t;
            b[j+1]+=t;
            if(j>0)b[j-1]+=(j==1?2:1)*t;
        }
    }
    return z;
}
struct Meta {
    int shift=10000;
    Z mass=0;
    vector<int> sizes;
    explicit Meta(const Field& f){
        for(const auto& a:f.data){
            Z r(0);
            for(int j=0;j<(int)a.size();j++){
                if(!a[j])continue;
                r+=abs(a[j])*(j?2:1);
                shift=std::min(shift,(int)mpz_scan1(a[j].get_mpz_t(),0));
            }
            mass+=r;sizes.push_back(width(r));
        }
    }
};
// Evaluate the even Laurent row at 2^(64*s), first shifting by its radius.
Z pack(const Row& c,int shift,int s){
    if(c.empty())return 0;
    int d=(int)c.size()-1;
    Z a, b;
    auto n=mp_size_t(2*d+1)*s;
    Word *plus=mpz_limbs_write(a.get_mpz_t(),n), *minus=mpz_limbs_write(b.get_mpz_t(),n);
    std::fill(plus,plus+n,0);std::fill(minus,minus+n,0);
    Z t;
    for(int j=0;j<=d;j++){
        if(!c[j])continue;
        t=c[j]>>shift;
        Word* p=t>0?plus:minus;
        int k=(int)mpz_size(t.get_mpz_t());
        check(k<=s);
        const Word *x=mpz_limbs_read(t.get_mpz_t());
        std::copy_n(x,k,p+(d+j)*s);
        if(j)std::copy_n(x,k,p+(d-j)*s);
    }
    mpz_limbs_finish(a.get_mpz_t(),n);
    mpz_limbs_finish(b.get_mpz_t(),n);
    a-=b;return a;
}
// With coefficients strictly inside half the radix, restore a signed
// digit by looking at the previous digit's high bit (borrow out).
Row unpack(const Z& word,int radius,int s,int scale){
    Row u(radius+1);
    if(word==0)return u;
    size_t n=mpz_size(word.get_mpz_t());
    check(s>0 && s<=9 && n <= size_t(2*radius+1)*s);
    const Word* el=mpz_limbs_read(word.get_mpz_t());
    Z t;
    for(int j=0;j<=radius;j++){
        size_t pos=(radius+j)*s;
        if(pos>n)break;
        Word buf[9]={};
        int count=std::min(size_t(s),n-pos);
        std::copy_n(el+pos,count,buf);
        bool neg=buf[s-1]>>63;
        bool borrow=pos && el[pos-1]>>63;
        if(neg){
            for(int k=0;k<s;k++)buf[k]=~buf[k];
            if(!borrow)check(!mpn_add_1(buf,buf,s,1));
        }else if(borrow)check(!mpn_add_1(buf,buf,s,1));
        if(scale>=0){
            int drop=scale/64;
            if(drop>=s)continue;
            auto& x=u[j];
            auto dest=mpz_limbs_write(x.get_mpz_t(),s-drop);
            if(scale%64)mpn_rshift(dest,buf+drop,s-drop,scale%64);
            else std::copy_n(buf+drop,s-drop,dest);
            mpz_limbs_finish(x.get_mpz_t(),neg!=(word<0)?-(s-drop):s-drop);
        }else {
            auto tbuf=mpz_limbs_write(t.get_mpz_t(),s);
            std::copy_n(buf,s,tbuf);
            mpz_limbs_finish(t.get_mpz_t(),neg!=(word<0)?-s:s);
            u[j]=t<<(-scale);
        }
    }
    return u;
}
Field operator*(const Field& a,const Field& b){
    Meta A(a),B(b);
    Field c;
    c.err=ceil_scaled(A.mass*b.err+B.mass*a.err+a.err*b.err);
    if(!A.mass||!B.mass)return c;
    int scale=P-A.shift-B.shift;
    int stride=(width(A.mass)+width(B.mass)-A.shift-B.shift+64)/64;
    check(stride>0 && stride<=9);
    vector<Z> left,right;
    for(auto& v:a.data)left.push_back(pack(v,A.shift,stride));
    for(auto& v:b.data)right.push_back(pack(v,B.shift,stride));
    Z pair;
    for(int k=0;k<a.size()+b.size()-1;k++){
        int lo=std::max(0,k-b.size()+1),hi=std::min(k+1,a.size());
        int rad=0;
        Z acc(0);
        for(int i=lo;i<hi;i++){
            int j=k-i;
            if(!left[i]||!right[j])continue;
            if(A.sizes[i]+B.sizes[j]<=P){c.err++;continue;}
            int r=int(a.data[i].size()+b.data[j].size())-2;
            if(r>rad){acc<<=bits*stride*(r-rad);rad=r;}
            pair=left[i]*right[j];
            if(rad>r)pair<<=bits*stride*(rad-r);
            acc+=pair;
        }
        if(scale>0 && acc)c.err+=2*rad+1;
        c.data.push_back(unpack(acc,rad,stride,scale));
    }
    c.trim();
    return c;
}
std::array<Z,7> seven(const std::array<Field,7>& v,int h,int beta){
    const auto&[l,m,w,k,n,g,d]=v;
    Field c=axis(l), ge=axis(g);
    Field one(1); one.data[0]={unit}; ge.append(one,-1);
    Field f=k+ytimes(dy(k));
    Field ln=l*n, ld=l*d, H=ytimes(k)*2*(ln*n*g);
    Field ux=dy(l), vx=dy(m);
    return {(f-l).bound()*2,(l*w-m).bound()*2,
            (k*(f*n*2+k*ytimes(dy(n))-w)).bound(),
            (ge.bound()+(dy(g)-H).bound())*2,
            (k*(f*d*2+k*ytimes(dy(d))-H)).bound(),
            (dz(l)*(2*h)+(ytimes(ux)-ux+c*ld)*beta).bound()*2,
            (dz(m)*(2*h)+(ytimes(vx)-vx+m-c*(ln*(H-ld*3)))*beta).bound()*2};
}
struct Reader{
    std::string raw;size_t p=0;
    Reader(int n){
        check(n>0 && n<10000000);raw.resize(n);
        check(std::cin.get()=='\n');
        std::cin.read(raw.data(),n);
        check(std::cin.gcount()==n);
    }
    bool pop(char c){
        while(p<raw.size()&&std::isspace((unsigned char)raw[p]))p++;
        if(p>=raw.size()||raw[p]!=c)return false;
        ++p;return true;
    }
    std::array<Field,7> read(bool shape){
        std::array<Field,7> v;
        check(pop('['));
        for(int i=0;i<7;i++){
            if(i)check(pop(','));
            check(pop('['));
            do{
                Row r;check(pop('['));
                do{
                    pop(' ');
                    size_t k=p;
                    if(p<raw.size()&&raw[p]=='-')p++;
                    auto u=p;
                    while(p<raw.size()&&std::isdigit((unsigned char)raw[p]))p++;
                    check(p>u);
                    r.emplace_back(raw.substr(k,p-k),10);
                    r.back()<<=P-(shape?164:104)-(r.size()>1);
                }while(pop(','));
                check(pop(']'));check(r.size()<=(shape?273:193));
                v[i].data.push_back(std::move(r));
            }while(pop(','));
            check(pop(']'));check(v[i].size()<=(shape?24:17));
            v[i].trim();
        }
        check(pop(']'));pop(' ');check(p==raw.size());
        return v;
    }
};
int main(){
    int n,h,beta,shape;
    while(std::cin>>n>>h>>beta>>shape){
        P=shape?211:(h==250?154:132);
        unit=Z(1)<<P;
        Reader r(n);
        auto vals=seven(r.read(shape),h,beta);
        std::cout<<P+1;
        for(const auto& z:vals)std::cout<<' '<<z.get_str();
        std::cout<<std::endl;
    }
}
