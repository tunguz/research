// PC-3461. No return after a violation at a small negative-end cut.
// Uses the same interval arithmetic as mid_cone.cpp. See MID_CONE.md.
#define PC3461_MID_COMMON
#include "mid_cone.cpp"

struct Impossible {};
I clip(I x,I base){
 double l=max(x.l,base.l), h=min(x.h,base.h);
 if(l>h)throw Impossible{};
 return I(l,h);
}
struct Back {
 int side=0,j=0,stage=0;
 long cells=0;
 I k, K, Mlim=q(4,1000), Plim=q(10,1000);
 Back(I a,I b) : k(a),K(b) {}
 bool check(array<I,4> box) {
  try {
   auto [d,n,t,ang]=box;
   Param f(d);
   Circle unit(ang,j);
   // At contact: p=n² X², S=n² X L, max(X,L)=1.
   I a=f.eta/6, X=side?t:I(1),L=side?I(1):t;
   if (n.l>.01) X=clip(X,I(0,(rt(Plim)/n).h));
   I p=clip(sq(n*X),I(0,Plim.h)),nu=a-K*p,s=sq(n)*X*L;
   I R(-q(110).h,q(110).h),x,y,b,D,w;
   I l2=sq(n*L);
   // Reimpose W=κ S²/Y before evaluating the derivative.
   for(int iter=0;iter<3;iter++){
    I alpha=d*R/(2*f.O),B=rt(1-sq(alpha));
    x=unit.x/(f.O*B);y=unit.y-alpha*unit.x/B;
    y=clip(y,I(-(1/B).h,(1/B).h));
    I u=clip(1.5*d*x*unit.y,I(-q(30).h,q(30).h));
    D=clip(1+u*l2,I((k/(k+q(30)*q(211))).l,10));
    w=k*sq(L)/D;
    b=w+nu*sq(X);
    R=clip(-1+sq(n)*b,R);
   }
   I B1=clip(1-d*R*x*y,I(q(81).l,q(128).h));
   I mu=clip(-R+I(1,q(260).h)*l2+I(0,q(2,1000).h)*(q(110)+q(260)*l2),I(0,50));
   if(p.l>.002)mu=clip(mu,I(0,(Mlim/p).h));
   I M=clip(mu*p,I(0,Mlim.h));
   I Q=mu*X;
   I u=sq(n)*X;
   if(n.l>.15)Q=clip(Q,I(0,((q(7)/n)+q(11)).h));
   stage=1;
   if(Q.mag()>4||s.h>.16) return false;
   // Taylor remainders factored by the scale n² X.
   I FF,HH,V;
   for(int i=0;i<4;i++){
    I c=f.c[i], g=f.f[i],l=g*L*x-c*Q;
    I arg=f.z*u*l;
    if(arg.mag()>.99 || l.mag()>4.5)return false;
    Remainder ph(arg);
    I weight=f.v[i]*sq(l);
    FF=FF+.5*c*weight*ph.two; HH=HH+d*g*weight*ph.two/6;
    V=V+weight*l*ph.three;
   }
   mu=clip(-R+1.5*l2*B1+.25*f.eta*M*mu+.5*f.z*sq(n)*u*V,mu);
   Q=mu*X;
   // rdot=R'/n², W0=(W'−(1−R)W)/(n⁴ X²), J=(WY−κ S²)'/(n⁶ X²).
   I rdot=(1-R)*b-sq(X)*(.5*f.eta*mu-f.z*sq(n)*FF), Rp=sq(n)*rdot;
   I W0=a*b+K*(3*R-1)*sq(X) +(.5*f.eta-6*K*p)*sq(L*y)-.75*f.eta*B1*sq(L)
          -sq(f.eta*Q)/8+f.z*FF-f.z*f.eta*u*V/4;
   I J=W0*sq(X)*D + k*b*sq(L)
       +w*((-1.5+.75*f.z*(Rp-sq(R))*sq(x))*sq(L)-1.5*d*u*L*x*HH)
       -k*d*rdot*sq(L)*x*y+2*k*X*L*unit.y*HH;
   stage=2;
   return J.h<0;
  }catch(Impossible&){return true;}
 }
 bool cover(array<I,4> a,int level=0) {
  ++cells;
  if(check(a))return true;
  if(level>44||cells>5e7){
   printf("FAIL side%d j%d stage%d cells%ld ",side,j,stage,cells);
   for(I z:a)printf(" [%g,%g]",z.l,z.h);
   puts("");return false;
  }
  double maxr=0;int k=0;
  double weights[]={5,1,side&&a[1].h>.2?std::max(1.,a[1].h*10):1.,3};
  for(int i=0;i<4;i++){double w=weights[i]*(a[i].h-a[i].l);if(w>maxr){maxr=w;k=i;}}
  double m=(a[k].l+a[k].h)/2;
  auto b=a;a[k].h=m;b[k].l=m;
  return cover(a,level+1)&&cover(b,level+1);
 }
 bool run(){
   for(side=0;side<2;side++)for(j=0;j<4;j++){
    for(int in=0;in<(side?64:2);in++)for(int it=0;it<8;it++)for(int ia=0;ia<8;ia++){
      if(!cover({I(.4375,.59375), I(in/16.,(in+1)/16.),I(it/8.,(it+1)/8.),I(ia*.25-1.,ia*.25-.75)}))return false;
    }
   }
   printf("PASS negative clip %.3f %.3f %ld cells\n",k.h,K.h,cells);
   return true;
 }
};
int main() {
    assert(std::fegetround()==FE_TONEAREST);
    for (int i=0;i<16;i++) {
        Param f(I(.4375+i*5./512,.4375+(i+1)*5./512));
        I alpha=f.d*q(110)/(2*f.O);
        assert(alpha.h<q(215,1000).l);
        assert((.75*f.d/f.O/rt(1-sq(alpha))).h<q(30).l);
        I M(0,q(4,1000).h);
        Data at_zero(f,1,M,0);
        assert(at_zero.A.l>q(35).h && at_zero.A.h<q(60).l);
        I derivative;
        for (int k=0;k<4;k++){
            I u=f.c[k];
            Remainder r(-M*f.z*u);
            derivative=derivative+f.z*f.v[k]*f.f[k]*sq(u)*r.two;
        }
        assert(derivative.mag()<q(30).l);
        for (int j=-8;j<8;j++) {
            I E(q(j,80).l,q(j+1,80).h);
            Data w(f,1,M,E);
            assert(w.F.l>q(97).h && w.F.h<q(103).l);
            I e=3+3*f.d*w.C/sq(f.O);
            assert(e.l>q(245).h && e.h<q(390).l);
        }
    }
    puts("PASS local potential ranges");
    assert(Back(q(80),I(.125)).run());
    assert(Back(q(95),I(1)).run());
}
