// Numerical search integrator. The independent check.py supplies all rigorous enclosures.
#include <cmath>
#include <quadmath.h>
#include <cstdlib>
#include <cstdio>
#include <cstring>
#include <algorithm>

template<class T, int d>
struct Jet {
    T a[d+1]{};
    Jet() = default;
    Jet(T v) { a[0]=v; }
    Jet operator+(const Jet& o) const {
        Jet z; for(int i=0;i<=d;i++) z.a[i]=a[i]+o.a[i]; return z;
    }
    Jet operator-(const Jet& o) const {
        Jet z; for(int i=0;i<=d;i++) z.a[i]=a[i]-o.a[i]; return z;
    }
    Jet operator*(const Jet& o) const {
        Jet z; z.a[0]=a[0]*o.a[0]; for(int i=1;i<=d;i++) z.a[i]=a[0]*o.a[i]+a[i]*o.a[0]; return z;
    }
    Jet operator*(const T& v) const {
        Jet z; for(int i=0;i<=d;i++) z.a[i]=a[i]*v; return z;
    }
};
inline double root(double x) {return sqrt(x);}
inline long double root(long double x) {return sqrtl(x);}
inline __float128 root(__float128 x) {return sqrtq(x);}

template<class T, int d, int n>
int flow(T E,T y,T q,int halves,T* output,T h,int rot=0,bool brake=false) {
    using J=Jet<T,d>;
    J x[ n+1 ],v[n+1];
    if(brake) {
        x[0]=y; v[0]=q; x[1]=T(0); v[1]=T(0);
    } else {
        x[0]=T(0); v[0]=y; x[1]=root(2*E-y*y-q*q+2*y*y*y/3); v[1]=q;
        if(!(x[1].a[0]>0)) return -1;
    }
    if constexpr(d==2){
        v[0].a[1]=1; v[1].a[2]=1;
        x[1].a[1]=(y*y-y)/x[1].a[0]; x[1].a[2]=-q/x[1].a[0];
    }
    int count=0;
    if(rot){
        T c=T(-.5), si=rot*root(T(3))/2;
        J yy=v[0], pp=x[1],qq=v[1];
        x[0]=yy*(-si); v[0]=yy*c; x[1]=pp*c-qq*si; v[1]=pp*si+qq*c;
        count=x[0].a[0]<0;
    }
    T t=0, fac[n+1];
    for(int k=0;k<n-1;k++) fac[k]=T(1)/((k+1)*(k+2));
    for(int i=0;i<int(40*halves/double(h));i++) {
        for(int k=0;k<n-1;k++) {
            J xy,xx,yy;
            for(int j=0;j<=k;j++) xy=xy+x[j]*v[k-j];
            for(int j=0;2*j<k;j++){ xx=xx+x[j]*x[k-j]; yy=yy+v[j]*v[k-j]; }
            xx=xx*T(2); yy=yy*T(2);
            if(!(k%2)){xx=xx+x[k/2]*x[k/2]; yy=yy+v[k/2]*v[k/2];}
            x[k+2]=(x[k]+xy*T(2))*(-fac[k]);
            v[k+2]=(yy-xx-v[k])*fac[k];
        }
        T newx=x[n].a[0];
        for(int k=n-1;k>=0;k--) newx=newx*h+x[k].a[0];
        bool cross=(count%2==0 ? newx<0 : newx>=0);
        T tau=h;
        bool last=cross && ++count==halves;
        if(last) {
            tau=h*x[0].a[0]/(x[0].a[0]-newx);
            for(int it=0;it<6;it++){
                T a=x[n].a[0], b=0;
                for(int k=n-1;k>=0;k--){b=b*tau+a; a=a*tau+x[k].a[0];}
                T dt=a/b; tau-=dt;
                if(tau+dt==tau)break;
            }
        }
        J xx=x[n], yy=v[n], px,py;
        for(int k=n-1;k>=0;k--){
            px=px*tau+xx; py=py*tau+yy;
            xx=xx*tau+x[k]; yy=yy*tau+v[k];
        }
        t+=tau;
        if(last){
            output[0]=yy.a[0]; output[1]=py.a[0];
            if constexpr(d==2){
                T f=yy.a[0]*yy.a[0]-yy.a[0];
                for(int j=1;j<=d;j++) {
                    T dt=-xx.a[j]/px.a[0];
                    output[1+j]=yy.a[j]+py.a[0]*dt;
                    output[3+j]=py.a[j]+f*dt;
                }
            }
            output[d==2?6:2]=t;
            return 0;
        }
        x[0]=xx; x[1]=px; v[0]=yy; v[1]=py;
    }
    return -2;
}

extern "C" int mapd(double e,double y,double q,int halves,int jac,double* res) {
    return jac?flow<double,2,23>(e,y,q,halves,res,0.24):flow<double,0,23>(e,y,q,halves,res,0.24);
}
extern "C" int mapq(const char* e,const char* y,const char* q,int halves,int jac,char* res) {
    __float128 a[7]={};
    __float128 E=strtoflt128(e,0), Y=strtoflt128(y,0),Q=strtoflt128(q,0);
    int ret=jac?flow<__float128,2,39>(E,Y,Q,halves,a,0.125Q):flow<__float128,0,39>(E,Y,Q,halves,a,0.125Q);
    for(int j=0;j<(jac?7:3);j++) quadmath_snprintf(res+64*j,64,"%.35Qg",a[j]);
    return ret;
}

extern "C" int rotd(double e,double y,double q,int rot,int jac,double* res) {
    return jac?flow<double,2,23>(e,y,q,2,res,0.24,rot):flow<double,0,23>(e,y,q,2,res,0.24,rot);
}
extern "C" int rotq(const char* e,const char* y,const char* q,int rot,int jac,char* res) {
    __float128 a[7]={};
    __float128 E=strtoflt128(e,0), Y=strtoflt128(y,0),Q=strtoflt128(q,0);
    int ret=jac?flow<__float128,2,39>(E,Y,Q,2,a,0.125Q,rot):flow<__float128,0,39>(E,Y,Q,2,a,0.125Q,rot);
    for(int j=0;j<(jac?7:3);j++) quadmath_snprintf(res+64*j,64,"%.35Qg",a[j]);
    return ret;
}

extern "C" int mapld(const long double* inputs,int halves,int jac,long double* res) {
    return jac?flow<long double,2,28>(inputs[0],inputs[1],inputs[2],halves,res,0.1875L):flow<long double,0,28>(inputs[0],inputs[1],inputs[2],halves,res,0.1875L);
}

extern "C" int braked(double e,double angle,double *res) {
    double r=sqrt(2*e), c=sin(3*angle);
    for(int i=0;i<8;i++)
        r-=(r*r/2+r*r*r*c/3-e)/(r+r*r*c);
    return flow<double,0,23>(e,r*cos(angle),r*sin(angle),1,res,.24,0,true);
}
