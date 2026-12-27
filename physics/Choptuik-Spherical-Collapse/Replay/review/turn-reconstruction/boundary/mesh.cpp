// Proof kernel for all-phase physical enclosures. Positive and negative products
// take all four corners. Build with signed integer overflow trapping enabled.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <limits>
#include <string>

using I = int64_t;
using H = __int128;
constexpr I D=I(1)<<34, C=I(1)<<44, P=I(1)<<60;
using std::max;
using std::min;
using std::vector;
void check(bool ok,const char* e){if(!ok)throw std::runtime_error(e);}
I narrow(H a) {
    check(a>-(H(1)<<62) && a<(H(1)<<62),"fixed range");
    return I(a);
}
I floor_div(H a,I b){
    check(b>0,"positive divisor");
    return narrow(a>=0?a/b:-((-a+b-1)/b));
}
I ceil_div(H a,I b){return -floor_div(-a,b);}
struct B{
    I a,b;
    B(I l,I h):a(l),b(h){check(l<=h,"ordered endpoints");}
    B(I x=0):a(narrow(H(x)*D)),b(a){}
    I mag() const {return max(-a,b);}
    B operator-() const {return B(-b,-a);}
    B operator+(B y) const {return {narrow(H(a)+y.a),narrow(H(b)+y.b)};}
    B operator-(B y) const {return *this+(-y);}
    B operator*(B y) const {
        H u=H(a)*y.a,v=H(a)*y.b,w=H(b)*y.a,z=H(b)*y.b;
        return {floor_div(min({u,v,w,z}),D),ceil_div(max({u,v,w,z}),D)};
    }
    B operator/(B y) const {
        check(y.a>0,"division by nonpositive interval");
        return {floor_div(H(a)*D,a>0?y.b:y.a),ceil_div(H(b)*D,b>0?y.a:y.b)};
    }
    B times(I k) const {
        return k>=0? B(narrow(H(k)*a),narrow(H(k)*b)):
                     B(narrow(H(k)*b),narrow(H(k)*a));
    }
    B divide(I d) const {return {floor_div(a,d),ceil_div(b,d)};}
    B range(B y) const {return {min(a,y.a),max(b,y.b)};}
    B both(B y) const {return {max(a,y.a),min(b,y.b)};}
    B wide(I r) const {return {narrow(H(a)-r),narrow(H(b)+r)};}
};
B operator+(I n,B b){return B(n)+b;}
B operator-(I n,B b){return B(n)-b;}
B operator*(I n,B b){return b.times(n);}
B operator/(I n,B b){return B(n)/b;}
B square(B x){
    B y=x*x;
    return {max(I(0),y.a),y.b};
}
B exp_one(I u){
    check(-16*D<=u && u<=16*D,"exp disk");
    B x=B(u,u).divide(32),p=1;
    for(int j=15;j>=1;--j)p=1+(x*p).divide(j);
    p=p.wide(1);
    for(int j=0;j<5;++j)p=square(p);
    return p;
}
B expo(B u){return {exp_one(u.a).a,exp_one(u.b).b};}
B around(I m){return B(m-1,m+1);}
B cube(B x){return square(x)*x;}
std::ifstream file;
I read(){
    I x;
    file.read(reinterpret_cast<char*>(&x),8);
    check(bool(file),"short input");
    return narrow(x);
}
struct Complex{I c,s;};
Complex wave(){
    Complex u={read(),read()};
    check(max(std::abs(u.c),std::abs(u.s))<=P,"trig range");
    return u;
}
Complex rotate(Complex u,Complex v){
    return {floor_div(H(u.c)*v.c-H(u.s)*v.s,P),floor_div(H(u.c)*v.s+H(u.s)*v.c,P)};
}
using Jet=std::array<B,5>;
Jet product(const Jet& a,const Jet& b) {
    Jet c{};
    for(int i=0;i<5;++i)
        for(int j=0;j<=i;++j)c[i]=c[i]+a[i-j]*b[j];
    return c;
}
Jet quotient(const Jet& a,const Jet& b,int end=5) {
    Jet c=a;
    for(int i=0;i<end;++i) {
        for(int j=1;j<=i;++j)c[i]=c[i]-b[j]*c[i-j];
        c[i]=c[i]/b[0];
    }
    return c;
}
struct Field{
    Jet a{},v{};
};
struct Values {
    B y,ys,n,w,fr,term;
};
struct Metric{
    std::array<I,12> upper{};
    I low=3*D;
    void take(int i,B x){upper[i]=max(upper[i],x.mag());}
};
Values derive(const Field& f, B T, B E, B l, B lg, B isqrt2, Metric& mx){
    // T=2^(1-z), t=2-T, J=y_s/t_s
    Jet t{},e{},tp{},num{};
    t[0]=2-T;
    tp[0]=lg*T;
    e[0]=E;
    for(int j=1;j<=4;++j){
        t[j]=tp[j-1].divide(j);
        tp[j]=-lg*t[j];
        for(int k=0;k<j;++k)e[j]=e[j]+e[k]*f.a[j-1-k];
        e[j]=(l*e[j]).divide(j);
    }
    Jet Y=product(t,e),ys=product(tp,e),Eprime=product(e,f.a);
    Jet part=product(t,Eprime);
    for(int j=0;j<=4;++j){
        ys[j]=ys[j]+l*part[j];
        num[j]=-isqrt2*l*f.v[j];
    }
    Y[0]=Y[0].both({0,D});
    B J=ys[0]/tp[0];
    mx.low=min(mx.low,J.a);
    Jet n=quotient(num,ys);
    mx.take(0,n[0]);
    B val[4];
    B n0=n[0];
    for(int k=0;k<4;++k){
        Jet dn{};
        for(int j=1;j<=4-k;++j)dn[j-1]=n[j].times(j);
        Jet next=quotient(dn,ys,4-k);
        val[k]=n[0].times(k+2)+Y[0]*next[0];
        mx.take(k+1,val[k]);
        n=next;
    }
    B dd=Y[0]*(1-Y[0])*val[1];
    mx.take(5,dd.times(2));
    return {Y[0],ys[0],n0,val[0],val[1],(2*square(n0)*ys[0])*Y[0]};
}
void physical(Metric& mx, const vector<Field>& ray,const vector<B>& T,B clock,B nu,B l,B lg,B isqrt2){
    const int nr=ray.size();
    B accum=0;
    vector<Values> values(nr);
    for(int j=nr-1;j>=0;--j){
        B step=(l*ray[j].a[0]).divide(nr);
        B E=expo(-(accum+step.range(0)));
        values[j]=derive(ray[j],T[j].range(T[j+1]),E,l,lg,isqrt2,mx);
        accum=accum+step;
    }
    B init=nu*expo(-accum)/clock;
    B logG=0, K=0, B0=0;
    for(int j=0;j<nr;++j){
        auto [y,ys,n,w,fr,term]=values[j];
        B G=init*expo(logG+term.range(0).divide(nr));
        logG=logG+term.divide(nr);
        mx.take(6,G);
        B ratio;
        // Rs = y/z is a mean of y_z on [0,z]. Intersect with the
        // direct ratio away from the axis.
        B next=(B0.times(j)+ys).divide(j+1);
        ratio=j?B0.range(next):next;
        if(j)ratio=ratio.both(y/(B(j).range(B(j+1)).divide(nr)));
        B0=next;
        B row=square(ratio)*ys*G*square(n);
        I a=I(j)*j*j,b=I(j+1)*(j+1)*(j+1);
        B alpha(floor_div(H(a)*D,b),ceil_div(H(a)*D,b));
        B k=K*alpha+row*(1-alpha);
        B S=((j?K.range(k):k).times(2).divide(3))/cube(ratio);
        K=k;
        B by=S*y;
        B avg=(G-y*by).both({init.a,D});
        B wt=(avg-y)*fr+(2*by-1)*w+(2*y)*cube(n)*G-(3*by)*n;
        mx.take(7,by);
        mx.take(8,S);
        mx.take(9,wt);
        mx.take(10,avg);
        mx.take(11,1/clock);
    }
}

void solve(const char* path) {
    file.open(path,std::ios::binary);
    I ny=read(),nx=read();
    check(ny>=128&&ny<=8192&&nx>=128&&nx<=8192&&read()==199&&read()==116,"dimensions");
    int nr=ny,nt=nx;
    constexpr int nn=200,nm=117;
    B nu=around(read()),lg=around(read()),l=around(read()),isqrt2=around(read());
    vector<std::array<Complex,nm>> time(nt+1),shift(nr+1);
    vector<std::array<I,nn>> basis(nr+1);
    vector<B> T(nr+1);
    for(auto& row:time)for(auto& z:row)z=wave();
    for(int j=0;j<=nr;++j){
        for(auto& z:shift[j])z=wave();
        for(auto& x:basis[j]){
            x=read();
            check(std::abs(x)<=P,"Chebyshev");
        }
        T[j]=around(read());
    }
    Complex trace[59];
    for(auto& z:trace)z=wave();
    I ct=read();
    vector<B> clock(nt+1);
    for(int i=0;i<=nt;++i){
        H r=0;
        for(int m=0;m<nm;m+=2){
            auto [a,b]=trace[m/2];
            r+=H(a)*time[i][m].c-H(b)*time[i][m].s;
        }
        I t=floor_div(r,P);
        I u=floor_div(t,C/D);
        clock[i]=nu-B(u,u).wide(ct);
    }
    size_t size=size_t(nt+1)*(nr+1);
    vector<Field> data(size);
    vector<I> center(size);
    auto grid=[nr](int i,int j){return size_t(i)*(nr+1)+j;};
    for(int p=0;p<2;++p)for(int k=0;k<5;++k){
        vector<std::array<Complex,nm>> vec(nr+1);
        for(int m=p;m<nm;m+=2){
            check(read()==m,"mode");
            I a[nn],b[nn];
            for(auto& x:a)x=read();
            for(auto& x:b)x=read();
            for(int j=0;j<=nr;++j){
                H A=0,B=0;
                for(int h=0;h<nn;++h){
                    A+=H(a[h])*basis[j][h];
                    B+=H(b[h])*basis[j][h];
                }
                vec[j][m]=rotate({floor_div(A,P),floor_div(B,P)},shift[j][m]);
            }
        }
        I err=read();
        for(int j=0;j<=nr;++j){
            for(int i=0;i<=nt;++i){
                H val=0;
                for(int m=p;m<nm;m+=2) {
                    auto [a,b]=vec[j][m];
                    val+=H(a)*time[i][m].c-H(b)*time[i][m].s;
                }
                center[grid(i,j)]=floor_div(floor_div(val,P),C/D);
            }
        }
        for(int i=0;i<nt;++i)for(int j=0;j<nr;++j){
            B v(center[grid(i,j)],center[grid(i,j)]);
            for(int dx=0;dx<=1;++dx)for(int dy=0;dy<=1;++dy){
                I c=center[grid(i+dx,j+dy)];
                v=v.range(B(c,c));
            }
            auto& f=data[grid(i,j)];
            (p?f.v:f.a)[k]=v.wide(err);
        }
    }
    check(file.peek()==EOF,"trailing grid bytes");
    Metric ans;
    for(int i=0;i<nt;++i){
        vector<Field> ray(data.begin()+grid(i,0),data.begin()+grid(i,nr));
        physical(ans,ray,T,clock[i].range(clock[i+1]),nu,l,lg,isqrt2);
    }
    std::cout<<"{\"grid\":["<<nt<<","<<nr<<"],\"J_floor\":"<<ans.low<<",\"upper\":[";
    for(int i=0;i<12;++i)std::cout<<(i?",":"")<<ans.upper[i];
    std::cout<<"],\"denominator\":"<<D<<"}\n";
}
int main(int argc,char** argv){
    try {
        check(argc==2,"input");
        solve(argv[1]);
    }catch(std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}

