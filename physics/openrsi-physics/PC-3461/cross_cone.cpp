// PC-3461. A transverse direction before the radial turn.
// See CROSS_CONE.md for the hypotheses, formulas and replay.
#define PC3461_MID_COMMON
#include "mid_cone.cpp"

// Write D as a Taylor polynomial in E with exact second-order remainder.
struct Baseline {
    I d0,d1;
    array<I,4> weight;
    Baseline(const Param& k,I M){
        for(int i=0;i<4;i++){
            I c=k.c[i],f=k.f[i],w=k.v[i],u=-c*k.z*M;
            Remainder r(u);
            d0=d0+w*sq(c)*r.two;
            d1=d1+k.z*w*f*sq(c)*r.two;
            weight[i]=w*sq(f)*(1+u*r.one);
        }
    }
    I d2(const Param& k,I E) const {
        I total;
        for(int i=0;i<4;i++)total=total+weight[i]*Remainder(k.z*k.f[i]*E).two;
        return total;
    }
};
void state_test() {
    Param k(I(q(556,1000).l,q(562,1000).h));
    assert(sq(k.O).l>q(249).h);
    assert((.75*k.d/k.O).h<q(27).l);
    for(int i=0;i<16;i++){
        I M(q(i,80).l,q(i+1,80).h);
        Baseline b(k,M);
        assert(b.d0.l>.3 && b.d1.mag()<.5);
        for(int j=-16;j<16;j++){
            I E(j/32.,(j+1)/32.);
            Data D(k,1,M,E);
            assert(D.F.l>.8 && D.F.h<1.2);
            assert((b.d2(k,E)-q(220)*sq(k.O)).l>0);
        }
    }
    puts("PASS state domain");
}
struct Test {
    I R0,smax,am,ap,a1,C,j0,j1=q(127);
    Test(int r,int M,int neg,int pos,int slope,int c,int lower)
       :R0(q(r)),smax(rt(q(M))),am(q(neg)),ap(q(pos)),a1(q(slope)),C(q(c)),j0(q(lower)){}
    int turn=0,stage=0;
    long cells=0,leaves=0;
    bool ok(array<I,4> box){
        auto [R,s,j,angle]=box;
        Param k(I(q(556,1000).l,q(562,1000).h));
        I d=k.d,z=k.z,O=k.O,M=sq(s);
        Baseline base(k,M);
        Circle dir(angle,turn);
        I xx=dir.x/O,yy=dir.y,theta=1.5*d*xx*(yy+.5*d*R*xx);
        // Reimpose the energy identity on the normalized angular radius.
        I t(0,1.8);
        stage=1;
        for(int i=0;i<3;i++){
            I E=t*xx*s;
            I denom=3+2*R*theta+sq(xx)*(base.d2(k,E)-3*sq(O));
            if(denom.l<=.5)return false;
            I u=(2+2*R*j-M*base.d0-s*M*base.d1*t*xx)/denom;
            if(u.h<=0)return true;
            I t1=rt(u);
            double a=max(t.l,t1.l),b=min(t.h,t1.h);
            if(a>b)return true;
            t=I(a,b);
        }
        I x=t*xx,y=t*yy,yt=y+.5*d*R*x,E=s*x;
        I p=j-sq(t)*theta;  // p/M in CROSS_CONE.md
        if(p.h<0)return true;
        Data e(k,s,1,x);
        I F=e.F,A=e.A,B=e.B,Fp=3*d*B,Rp=F-sq(R);
        if((F+R).l<.1)return false;
        // Enclose the derivative of Y-jM on the two j boundaries.
        stage=2;
        if(j.l<=j0.h||j.h>=j1.l){
            I dot=-1+.25*M*k.eta+.75*z*Rp*sq(x)+j*p;
            I correction;
            for(int i=0;i<4;i++){
                I l=k.f[i]*x-k.c[i]*s;
                Remainder r(z*s*l);
                correction=correction+k.v[i]*sq(l)*(.5*l*r.three-.25*x*k.f[i]*r.two);
            }
            dot=dot+z*s*correction;
            if((j.l<=j0.h && dot.h>=0)||(j.h>=j1.l && dot.l<=0))return false;
        }
        // K, P and D are affine functions of T, xi, nu.
        I V=sq(O)-.25*z*sq(R),H=rt(V),den=F+R;
        I Kt=(p+1.5*d*x*y)/den;
        I Kx=(-1.5*z*R*(1+.5*R)*x-.5*e.Des)/(H*den);
        I Ky=-3*yt/den;
        I GU=F-1-1.5*d*E*B+.75*z*sq(E)*A;
        I Gx=(1.5*d*(e.H-x*e.C)+1.5*z*x*(Rp-R-1)+.75*z*s*sq(x)*Fp)/H;
        I Px=Gx+GU*Kx,Py=GU*Ky;
        I Dx=s*Fp/H+M*A*Kx,Dy=M*A*Ky;
        I kap=s*(.5*d*E*A-B);
        I D11=-z*R*Rp/(4*V),D12=(.5*d*Rp-e.C+.5*d*E*Fp)/H;
        // Test both T boundaries. Angular test is affine in T.
        for(int i:{-1,1}){
            I a=i<0?am:ap-a1*R,T=i*a;
            I K0=R/den+Kt*T;
            I P0=1-.75*z*(2*R+1)*sq(x)*T+GU*K0;
            I D0=-(p+2*R)*T+M*A*K0;
            stage=3;
            if((P0-C*hyp(Px,Py)).l<=.05)return false;
            stage=4;
            if((a*P0-i*D0-(i>0?a1*Rp:I(0))-C*hyp(a*Px-i*Dx,a*Py-i*Dy)).l<=0)return false;
            stage=5;
            if(!quadratic(C*(P0+.5*(R+p)),sq(C)*Px+.5*H*x*T,
                    sq(C)*Py+.5*(yt+d*R*x)*T-kap*K0,-C*D11,
                    -C*(D12+kap*Kx),-C*kap*Ky,24))return false;
        }
        return true;
    }
    bool cover(array<I,4> box,int level=0){
        ++cells;
        if(ok(box)){++leaves;return true;}
        if(level>42||cells>30000000){
            printf("FAIL stage %d turn%d cells %ld\n",stage,turn,cells);
            for(I z:box)printf(" [%g,%g]",z.l,z.h);
            puts("");return false;
        }
        double scale[]={2,4,3,4};
        int k=0;double w=0;
        for(int i=0;i<4;i++){
            double t=scale[i]*(box[i].h-box[i].l);
            if(t>w){w=t;k=i;}
        }
        auto other=box;
        double mid=(box[k].l+box[k].h)/2;
        box[k].h=mid;other[k].l=mid;
        return cover(box,level+1)&&cover(other,level+1);
    }
    bool run(){
       for(turn=0;turn<4;turn++)
         for(int i=-8;i<8;i++)
            if(!cover({I(R0.l,q(110).h),I(0,smax.h),I(j0.l,j1.h),I(i/8.,(i+1)/8.)}))return false;
       printf("PASS R %.2f with %ld leaves %ld cells\n",R0.l,leaves,cells);
       return true;
    }
};
int main(){
    assert(fegetround()==FE_TONEAREST);
    state_test();
    if(!Test(-77,4,53,73,15,42,82).run())return 1;
    if(!Test(-70,8,53,73,15,42,81).run())return 1;
    if(!Test(-62,12,45,66,18,42,80).run())return 1;
    if(!Test(-60,10,43,65,27,42,80).run())return 1;
    if(!Test(-59,15,46,66,17,40,79).run())return 1;
    if(!Test(-48,18,34,47,21,35,75).run())return 1;
}
