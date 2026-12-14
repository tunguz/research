// PC-3461. Finite positive-end cuts for the canonical equations.
// See MID_CONE.md for the variables, assumptions and replay.
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>

#ifdef __FAST_MATH__
#error Fast arithmetic is unsafe here
#endif
#ifdef NDEBUG
#error Enable assertions
#endif
static_assert(std::numeric_limits<double>::is_iec559 && DBL_MANT_DIG == 53 && FLT_EVAL_METHOD == 0);
using namespace std;
constexpr double tol = 0x1p-40;
struct I {
    double l, h;
    I(double x = 0) : l(x), h(x) {}
    I(double lo, double hi) : l(lo), h(hi) { assert(l <= h); }
    double mag() const { return max(abs(l), abs(h)); }
};
I out(double x, double y) {
    assert(x >= -512 && y <= 512 && x <= y);
    return I(x-tol, y+tol);
}
I operator+(I a, I b) { return out(a.l+b.l, a.h+b.h); }
I operator-(I a) { return I(-a.h, -a.l); }
I operator-(I a, I b) { return a+(-b); }
I operator*(I a, I b) {
    double x = a.l*b.l, y = a.l*b.h, z = a.h*b.l, t = a.h*b.h;
    return out(min(min(x,y),min(z,t)),max(max(x,y),max(z,t)));
}
I operator/(I a, I b) {
    assert(b.l > 0);
    return a*out(1/b.h,1/b.l);
}
I sq(I x) {
    double a = x.l*x.l, b = x.h*x.h;
    return out(x.l<=0 && x.h>=0 ? 0 : min(a,b),max(a,b));
}
I rt(I x) {
    assert(x.h >= 0);
    return out(sqrt(max(0.,x.l)),sqrt(x.h));
}
double hyp(I a,I b) { return rt(sq(a)+sq(b)).h; }
I q(int n,int d=100) { return I(n)/I(d); }
// Three normalized exponential remainders on [-1,1].
struct Remainder {
    I one, two, three;
    Remainder(I x) {
        assert(x.mag()<=1);
        // phi_3, through x^12/15!, |tail| <= 2/16! < 2^-40.
        I t(1);
        for(int j=15;j>=4;--j) t = 1+x*t/I(j);
        three = t/6 + I(-tol,tol);
        two = .5+x*three;
        one = 1+x*two;
    }
};
struct Param {
    I d,z,m,O,eta,a,b,rho;
    array<I,4> v,c,f;
    Param(I root) : d(root), z(sq(d)), m((1+z)/3), O(rt(6-8*m)), eta(6*m*(1-m)/(2-m)),
        a(3*m/(4-2*m)), b(sq(a)/6+.125), rho(.5-a/3), v{6*m,2-2*m,2-4*m,-4},
        c{rho+2*b,1-3*rho+2*b,3*rho-2+2*b,2*b}, f{1-2*a,-3-2*a,3-2*a,-2*a} {}
};
// D divided by s^2, its first derivatives and its three normalized
// second derivatives, with U=-mu*s^2 and E=s*x.
struct Data {
    I pot, F, De, A, B, C, H, Des, Bs;
    Data(const Param& p, I s, I mu, I x) {
        I V,F1,De1,uu,ue,ee;
        for(int i=0;i<4;i++) {
            I c=p.c[i], f=p.f[i], l=f*x-c*s*mu;
            Remainder phi(p.z*s*l);
            I w=p.v[i]*l*phi.one, y=p.v[i]*sq(l)*phi.two;
            V=V+p.v[i]*l*sq(l)*phi.three;
            F1=F1+c*y; De1=De1+f*y;
            uu=uu+w*sq(c); ue=ue+w*c*f; ee=ee+w*sq(f);
        }
        pot=-2*mu+.5*p.eta*sq(s*mu)+p.z*s*V; // omit the 3 Omega^2 x^2 term
        F=1+.5*sq(s)*(-p.eta*mu+p.z*F1);
        De=6*sq(p.O)*s*x+p.z*sq(s)*De1;
        A=.5*(p.eta+p.z*s*uu);
        B=p.d*s*ue/6; C=p.d*s*ee/6;
        H=p.d*s*De1/6;
        Des=6*sq(p.O)*x+p.z*s*De1;
        Bs=p.d*ue/6;
    }
};
struct Circle {
    I x,y;
    Circle(I t,int j) {
        I u=(1-sq(t))/(1+sq(t)), v=2*t/(1+sq(t));
        x=I(max(-1.,u.l),min(1.,u.h)); y=I(max(-1.,v.l),min(1.,v.h));
        if(j&1) { swap(x,y); x=-x; }
        if(j&2) { x=-x; y=-y; }
    }
};
struct Block {
    I rmin, smax, N, Y, clip;
    Block(int r,int s,int n,int y,int p) : rmin(q(r)),smax(q(s)),N(q(n)),Y(q(y)),clip(q(p)){}
};
constexpr int width=8;
bool quadratic(I c,I a,I b,I u,I v,I w,int bins=width) {
    // c+a*x+b*y+u*x*x+v*x*y+w*y*y on the unit circle.
    if ((c-hyp(a,b)+(u+w-hyp(u-w,v))/2).l > 0) return true;
    for(int j=0;j<4;j++) for(int i=-bins;i<bins;i++) {
        Circle z(I(double(i)/bins,double(i+1)/bins),j);
        I l=z.x, r=z.y;
        if((c+a*l+b*r+u*sq(l)+v*l*r+w*sq(r)).l<=0) return false;
    }
    return true;
}
using Box=array<I,5>;
struct Tester {
    Block t;
    bool tapered=false;
    long calls=0,accepted=0;
    int stage=0, qtr=0;
    bool ok(Box box) {
        auto [d,R,s,mu,ang]=box;
        Param k(d);
        I alpha=d*R/(2*k.O), Q=rt(1-sq(alpha)), g=alpha/Q;
        Circle unit(ang,qtr);
        I x=unit.x/(k.O*Q), y=unit.y-g*unit.x;
        y=I(max(y.l,-(1/Q).h),min(y.h,(1/Q).h));
        I base=3*(1-d*R*x*y);
        stage=1;
        if(dataM(k,s,x,base).h>=0) return false;
        Data e(k,s,mu,x);
        I P=(base+e.pot)/(2*R);
        if(P.h<0) return true;
        stage=2;
        if(P.h>t.clip.l) return false;
        I p=I(0,1)*I(P.h)*sq(s);
        I Rp=e.F-sq(R),Z=s*y;
        stage=3;
        if(e.F.l<.8 || e.F.h>1.5) return false;
        I decay=R-d*Rp*x*y+2*unit.y*e.H;
        if(decay.l<.01) return false;
        I C=t.N,D=t.Y;
        // When h=S is the taper, use the angular variables h*(eps,zeta).
        // Des and Bs are De/h and B/h continued through h=0.
        I h=tapered?s:I(1), Zs=tapered?y:Z;
        I De=tapered?e.Des:e.De, Bs=tapered?e.Bs:e.B;
        I rate=tapered?.5*decay:I(0);
        I Pa=6*Zs*C*g, Pb=-6*Zs*C;
        stage=4;
        if(!tapered && (R-p*D-I(6)*Z.mag()*C/Q).l<.01) return false;
        I xa=C/(k.O*Q);
        I Xa=(-.5*De*xa+3*Zs*C*g)/e.F, Xb=-3*Zs*C/e.F;
        for(int i:{-1,1}) {
            I Y=i*D;
            I Xo=(R+p*Y)/e.F;
            I bound=D*(3*R+p*Y)-i*e.A*Xo;
            stage=5;
            if(bound.l<=hyp(D*Pa-i*(e.A*Xa+3*d*Bs*xa), D*Pb-i*e.A*Xb)) return false;
            stage=6;
            if(!quadratic(C*(1.5*R+p*Y+rate),C*Pa,C*Pb+h*(Y*Z+e.B*Xo),
                .5*d*Rp*xa*g,(e.C-.5*d*Rp)*xa+h*e.B*Xa,h*e.B*Xb,
                tapered?96:width)) return false;
        }
        return true;
    }
    static I dataM(const Param& p,I s,I x,I base){
        Data e(p,s,q(320),x);
        return base+e.pot;
    }
    bool cover(Box b,int depth=0) {
        ++calls;
        bool pass=ok(b);
        if(pass) {++accepted;return true;}
        if(depth>36 || calls>30000000) {
            fprintf(stderr,"failed stage %d qtr %d ",stage,qtr);
            for (I v:b) fprintf(stderr,"[%g,%g] ",v.l,v.h);
            fprintf(stderr,"\n");
            return false;
        }
        double weight[]={2, 1.5, 6, .12, 3};
        if(stage==1) weight[3]=0;
        double w=0; int j=0;
        for(int i=0;i<5;i++) {
            double s=(b[i].h-b[i].l)*weight[i];
            if(s>w) {w=s;j=i;}
        }
        double mid=(b[j].l+b[j].h)/2;
        assert(b[j].l<mid && mid<b[j].h);
        Box a=b;a[j].h=mid;b[j].l=mid;
        return cover(a,depth+1) && cover(b,depth+1);
    }
    void run() {
        for(qtr=0;qtr<4;qtr++) {
            for(int id=0;id<8;id++)for(int i=0;i<8;i++) {
                I d(id*23./256,(id+1)*23./256);
                if(tapered)d=I(.4375+id*5./256,.4375+(id+1)*5./256);
                assert(cover({d,I(t.rmin.l,1.25),I(0,t.smax.h),I(0,q(320).h),I(i*.25-1,i*.25-.75)}));
            }
        }
        printf("PASS %.2f %.2f %.2f %.2f %.2f %ld leaves %ld cells\n",t.rmin.h,t.smax.h,t.N.h,t.Y.h,t.clip.h,accepted,calls);
        fflush(stdout);
    }
};
#ifndef PC3461_MID_COMMON
int main(){
    assert(std::fegetround()==FE_TONEAREST);
    assert((sq(I(184./256))).l>.5);
    for(int j=0;j<16;j++) {
        Param k(I(j*23./512,(j+1)*23./512));
        assert((q(24)/rt(sq(k.O)-sq(k.d*1.25/2))).h<q(19).l);
        for(int i=0;i<16;i++) {
            Data data(k,1,I(0,q(30).h),I((q(19)*(i-8)/8).l,(q(19)*(i-7)/8).h));
            assert(data.F.l>0);
        }
    }
    printf("PASS potential monotonicity on 256 boxes\n");
    for(Block t:{Block(80,20,40,75,280),Block(45,9,45,75,500),Block(60,14,45,75,400),
        Block(87,24,40,50,280),Block(80,15,65,100,280),Block(80,10,80,150,280)})
        Tester{t}.run();
    for(int j=0;j<16;j++) {
        Param k(I(.4375+j*5./512,.4375+(j+1)*5./512));
        assert((q(38)/rt(sq(k.O)-sq(k.d*1.25/2))).h<q(26).l);
        assert((6*q(16)/(1-sq(k.d/(2*k.O)))).h<1);
        for(int i=0;i<16;i++){
            Data data(k,1,I(0,q(30).h),I((q(26)*(i-8)/8).l,(q(26)*(i-7)/8).h));
            assert(data.F.l>0);
        }
    }
    puts("PASS monotonicity and asymptotic growth for the tapered cones");
    for(Block t:{Block(89,38,16,45,280),Block(89,35,16,60,280),Block(89,30,16,75,280),
        Block(89,24,16,100,280),Block(89,20,16,150,280),Block(85,33,16,55,280),
        Block(85,28,16,75,280),Block(80,25,16,75,280),Block(80,22,16,100,280),
        Block(80,17,16,150,280),Block(70,19,16,100,350),Block(60,15,16,100,400),
        Block(55,13,15,100,420),Block(50,12,13,100,450),Block(45,10,12,100,500),
        Block(40,8,10,100,575),Block(35,7,9,100,650),Block(30,6,7,100,760)})
        Tester{t,true}.run();
}
#endif
