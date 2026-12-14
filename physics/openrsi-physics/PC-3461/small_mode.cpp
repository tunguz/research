// Quantitative small-mode exclusion. See SMALL_MODE.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <limits>
#ifdef __FAST_MATH__
#error Unsafe compiler settings
#endif
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && DBL_MANT_DIG == 53 &&
              FLT_EVAL_METHOD == 0);
struct I {
  double l, h;
  I(double x = 0) : l(x), h(x) {}
  I(double lo, double hi) : l(lo), h(hi) { assert(l<=h); }
  double mag() const { return max(abs(l), abs(h)); }
  double mid() const { return .5*(l+h); }
};
I out(double l, double h) {
  double e=max(abs(l),abs(h))*0x1p-48+0x1p-240;
  assert(l<=h && e<1.e50);
  return {l-e,h+e};
}
I operator-(I a){return {-a.h,-a.l};}
I operator+(I a,I b){return out(a.l+b.l,a.h+b.h);}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){
  double x=a.l*b.l,y=a.l*b.h,z=a.h*b.l,t=a.h*b.h;
  return out(min({x,y,z,t}),max({x,y,z,t}));
}
I operator/(I a,I b){
  assert(b.l>0);
  return a*out(1/b.h,1/b.l);
}
I rt(I x){assert(x.l>0); return out(sqrt(x.l),sqrt(x.h));}
I sq(I x){
  double a=x.l*x.l,b=x.h*x.h;
  return out(x.l<=0 && x.h>=0 ? 0 : min(a,b),max(a,b));
}
I sym(double x){return {-x,x};}
I intersect(I x,I y){return {max(x.l,y.l),min(x.h,y.h)};}

// Bounds for each of the four successive antiderivatives of the mode.
using Ints=array<double,4>;
Ints advance(const Ints& h,double step,double Y){
  Ints t{};
  for(int j=0;j<4;j++){
    I c=1,v=h[j];
    for(int i=1;i<=j;i++){c=c*step/i; v=v+c*h[j-i];}
    t[j]=(v+c*step*Y/(j+1)).h;
  }
  return t;
}

// Q and R in the code denote a Q and the volume derivative Q_x.
struct Cut { I G,dx,Q,R,dG; };
struct Axis {
  I m,a,L0,g0,dg,la,g,P,v,mu,b;
  explicit Axis(I mm,I d,I lambda):m(mm),a(3*m-1),L0(2-2*m),g0(1-2*m),dg(d),la(lambda),g(g0+d),b(3*m/(2-m)){}
  bool init() {
    if(g.h<=.00004||g.l>=.375)return false;
    g=intersect(g,I(.00004,.375));
    I K=8*m*m*m*sq(1-m)*(1-2*m), f=la/(2*(1-g))-g;
    P=(rt(sq(f)+K/(g*(1-g)))-f)/2;
    v=P-2*g*(1-g);
    if((v+la.mag()).h<0 || P.l>5.34 || (2*sq(g)*P-m*m*m*L0).l>0)return false;
    // Secant to the exact double axis.
    I P0=sq(1-m), j=g*(1-g);
    I dP=-(4*P0*dg*((1-g-g0)*(P0-g0)-j)+2*g*P*la)/(4*j*(P+P0-g));
    I dv=dP-2*dg*(1-g-g0);
    v=intersect(v,sq(a)+dv);
    mu=intersect((dv+3*a*dg)/sq(a),(v-sq(a)+3*a*dg)/sq(a));
    return true;
  }
  Cut at(I w,const Ints &B) const {
    I z=1-w, k=la/(a*a);
    I dG=-a*z+dg*(1-3*w)+a*mu*w+k*sym(B[1]);
    I G=intersect(m+dG,g+v*w/a+k*sym(B[1]));
    I dx=v+la*sym(B[0])/a;
    I Q=w*(sq(z)+3*dg*w*z/a+mu*sq(w))+6*k/a*sym(B[3]);
    I R=z*(3*z-2)+3*dg*w*(2-3*w)/a+3*mu*sq(w)+6*k/a*sym(B[2]);
    return {G,dx,Q,R,dG};
  }
  // Each positive return value is a violated necessary condition.
  int reject(Cut s, double Y) const {
    auto [G,dx,Q,R,dG]=s;
    if(G.l>1||G.h<=0||Q.h<=0)return 1;
    if(R.h<0 && (a*sq(R)-8*Q).l>0)return 2;
    if(G.l<=0)return 0;
    I deltaL=-2*dG+(R*dx+Q/a*(la*sym(Y)-sq(dx)/G))/G;
    I L=L0+deltaL;
    I excess=dG*((sq(G)+m*G+sq(m))*L0-2*G*sq(G))+sq(G)*(R*dx+Q/a*(la*sym(Y)-sq(dx)/G));
    if(excess.l>0||L.h<=0)return 3;
    if(Q.l<=0) return 0;
    I r=R/2*rt(a/(2*Q)), vv=rt(Q/(2*a))*dx/G;
    if(r.h<0){
      I U=1+(3-b)*dG/(4*m)+(1-b)*deltaL/(4*L0);
      if((r+b*vv/2+rt(a/2)*U).h<0)return 4;
    }
    if(L.l>0 && r.h<=1){
      I p=((L+2)*vv+la*Q/a*((4*r-vv)*sym(Y)/G+rt(5/G)*sym(Y)))/L;
      if((p+1.265625*excess/(sq(G)*G*L)).l>0)return 5;
    }
    return 0;
  }
};

long counts[7]{},steps=0,cells=0;
struct Flow {
  const Axis& u;
  Ints B{};
  double w=0,e=1,b=0;
  explicit Flow(const Axis& axis):u(axis){}
  bool step(double h) {
    assert(h>=0x1p-25 && (w+h)-w==h && w+h<=1);
    double Y=1.08*sqrt(e/(1-b));
    for(int i=0;i<8;i++){
      auto t=advance(B,h,Y);
      auto [G,V,Q,R,dG]=u.at(I(w,w+h),t);
      if(G.l<=0)return false;
      // Nonpositive damping gives the bound with b1=0, also at the axis.
      double b1=0;
      I boost=1;
      if((V*Q-5*R*u.a*G).h>0){
        if(Q.l<=0)return false;
        I freq=rt(10*G/(u.a*Q)), sigma=(V/(u.a*G)-5*R/Q)/2;
        b1=clamp(sigma.mid()/(2*freq.mid()),0.,.8);
        I ds=sigma-2*b1*freq;
        I z=h*(sigma+ds.mag()/rt(1-sq(b1)));
        if(z.h>.1)return false;
        if(z.h>0) boost=1+I(z.h)+.5625*sq(z.h);
      }
      // Pay the exact norm change before the growth of the new norm.
      I factor=b1>=b?(I(1)+b1)/(I(1)+b):(I(1)-b1)/(I(1)-b);
      double e1=(e*factor*boost).h;
      if((sq(Y)*(I(1)-b1)).l>e1){
        e=e1;b=b1;B=t;w+=h;++steps;
        return true;
      }
      Y*=1.125;
    }
    return false;
  }
  bool verify(int precision){
    while(w<1){
      int i=ilogb(max(1-w, max(.00025,sqrt(u.mu.mag()))));
      double h=ldexp(1.,min(ilogb(1-w),min(i,0)-precision));
      if(e>1.e54)return false;
      while(!step(h)){
        h*=.5;
        if(h<0x1p-25)return false;
      }
      Cut c=u.at(w,B);
      double Y=rt(e/(I(1)-b)).h;
      int reason=u.reject(c,Y);
      if(reason){++counts[reason];return true;}
      if(Y>1.e30)return false;
    }
    return false;
  }
};

bool cover(I m,I d,I L,bool wedge,int depth=0){
  if(++cells>1000000)return false;
  if(wedge){
    if(L.l>d.mag()*.25||L.h< -d.mag()*.25){++counts[6];return true;}
    L=intersect(L,sym(.25*d.mag()));
  }
  Axis a(m,d,L);
  if(!a.init()){counts[0]++;return true;}
  Flow f(a);
  if(f.verify(5))return true;
  if(depth>=3&&Flow(a).verify(7))return true;
  if(depth>=8&&Flow(a).verify(8))return true;
  if(depth>22){
    printf("FAIL m[%.10g,%.10g] dg[%.10g,%.10g] L[%.10g,%.10g] mu[%g,%g] w=%g e=%g\n",m.l,m.h,d.l,d.h,L.l,L.h,a.mu.l,a.mu.h,f.w,f.e);return false;
  }
  double q=max(d.mag(),.000001),s1=75*q*(m.h-m.l),s2=d.h-d.l,s3=.5*(L.h-L.l);
  I &x=s1>s2&&s1>s3?m:s2>s3?d:L;
  double lo=x.l,hi=x.h,mid=x.mid();
  x=I(lo,mid);
  if(!cover(m,d,L,wedge,depth+1))return false;
  x=I(mid,hi);
  return cover(m,d,L,wedge,depth+1);
}

void run(bool wedge){
  fill(counts,counts+7,0L);
  steps=cells=0;
  const double start=wedge?0x1p-20:(I(1)/200).l;
  const double amplitude=wedge?(I(1)/100000).h:(I(3)/2500).h;
  I m(447./1024,449./1024);
  for(int sign:{1,-1})
    for(double d=start;d<(sign==1?.265625:.1328125);d*=2)
      assert(cover(m,sign*I(d,2*d),sym(amplitude),wedge));
  printf("PASS %s %ld cells %ld steps, leaves",wedge?"wedge":"coarse",cells,steps);
  for(long n:counts)printf(" %ld",n);
  puts("");
}
int main(){
  assert(fegetround()==FE_TONEAREST);
  volatile double half=numeric_limits<double>::min()/2;
  assert(half>0 && half+half==numeric_limits<double>::min());
  run(false);
  run(true);
}
