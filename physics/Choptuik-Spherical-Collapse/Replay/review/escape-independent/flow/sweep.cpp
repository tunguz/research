// All callers supply enclosing data. Sector order: density, scalar.
// Each step builds the actual normalized radial constraints on the whole tube.
#include "../trapping/interval.hpp"

struct Mean{
    int degree;
    I old=I(0);
    explicit Mean(int j):degree(j){}
    I apply(int i,I x){
        int a=i,b=i+1;
        for(int j=1;j<degree;++j){a*=i;b*=i+1;}
        I next=(old*a+x*rat(b-a,degree))/b;
        I val=i?old.hull(next):next;
        old=next;return val;
    }
};
struct Col{I L,N,g,R,J,Y,U,b,d;};
struct Vec{double z,w;};
Vec join(Vec a,Vec b){return {max(a.z,b.z),max(a.w,b.w)};}
Vec plusv(Vec a,Vec b){return {a.z+b.z,a.w+b.w};}
Vec scale(double a,Vec b){return {a*b.z,a*b.w};}
struct Matrix{double d1,d2,p1,p2;};
struct Cover{int first,end;};
// g_* solves the polynomial Volterra equation with zero primitive defect.
// The difference g_*-g_p has magnitude <= delta*g_*.
double expdiff(double v){
    check(v>=0&&v<1,"exponential displacement");
    return v/(-(-1.+v));
}
void constraints(int n,const I* raw,const double* er,double guard,Col* out,Vec* force,double* errors=nullptr){
    double c=raw[0].h;
    Mean mu(2),mg(2),md(3),mw(1),mb(1),mj(3);
    for(int i=0;i<n;++i){
        auto* f=raw+7*i;
        I l=f[0],m=f[1],w=f[2],k=f[3],v=f[4],g=f[5],d=f[6];
        I y=I(double(i)/n,double(i+1)/n);
        check(l.l>0&&k.l>0&&g.l>0&&er[3]<1,"raw positivity");
        // Midpoint forcing only is computed with guard=0.
        double dl=l.h*expdiff(guard);
        I L=l.grow(dl);
        double dk=er[0]+(k.h+er[0])*expdiff(guard);
        I K=k.grow(dk);
        check(L.l>0&&K.l>0,"tube positivity");
        double dw=(er[1]+guard+w.mag()*dl)/L.l;
        I W=w.grow(dw).cross(m.grow(guard)/L);
        double dn=(mu.apply(i, K.h*dw+w.mag()*dk).h+v.mag()*(K.h+k.h)*dk+er[2])/sq(K).l;
        I N=v.grow(dn);
        double N2=sq(N).h;
        double t=K.h*dl+l.h*dk;
        double delta=2*y.h*y.h*mg.apply(i,t*N2+l.h*k.h*(N+v).mag()*dn).h;
        double dg=g.h*(expdiff(delta)+er[3])/(-(-1.+er[3]));
        I G=g.grow(dg);
        double scaleK=(K.h+k.h)*dk;
        double product=(scaleK*L.h+k.h*k.h*dl)*G.h*N2+
            k.h*k.h*l.h*(dg*N2+g.h*(N+v).mag()*dn);
        double dd=(2*y.h*md.apply(i,product).h+d.mag()*scaleK+er[4])/sq(K).l;
        I D=d.grow(dd).cross(I(0,1e100));
        I R=y*K;
        I B=(mb.apply(i,L*G)/K).cross(G-R*D);
        I Y=mw.apply(i,W)/K;
        I J=2*mj.apply(i,sq(K)*L*G*sq(N))/(sq(K)*K);
        if(i)J=J.cross(D/R);
        out[i]={L,N,G,R,J,Y,W/L,B,D};
        if(errors){
            double rates[]={dl,guard,dw,dk,dn,dg,dd,i?0.:dl};
            for(int j=0;j<8;++j)errors[j]=max(errors[j],rates[j]);
        }
        if(force){
            double dF=(2*R*G*(sq(N)+N*v+sq(v))-3*D).mag()*dn+
                 2*y.h*v.mag()*v.mag()*v.mag()*(G.h*dk+k.h*dg)+3*v.mag()*dd;
            force[i]={er[5]/l.l+c*dd,er[6]+c*l.h*l.h*dF};
        }
    }
}

void jac(int n,const Col* a,Matrix* A){
    vector<I> h1(n,0),h2(n,0),b1(n,0),b2(n,0);
    const double dx=1./n,C=a[0].L.h;
    for(int i=0;i<n;++i){
        auto& f=a[i];
        I invR=i?inv(f.R):I(0);
        I invS=i?sq(invR):inv(sq(f.L))*0.5;
        I gn=f.g*sq(f.N),F=f.N*f.R*(2*gn-3*f.J);
        I local=2*(gn-f.J);
        I grad=6*gn-3*f.J;
        I conv=2*f.N*gn*(1+2*sq(f.R*f.N))-3*f.N*local;
        I v=f.Y-2*f.N, u=f.Y-f.U, common=4*dx*f.L*f.N;
        I mult=f.R*f.b;
        double gain=C*f.L.h*f.L.h;
        for(int j=0;j<=i;++j){
            auto& z=a[j];
            I rho=i?inside_unit(z.R*invR):I(0,1);
            I rz=rho*(z.Y+z.U),V1=(v-rz)*z.L,V2=rho/z.L;
            I a1=common*((u-rz)*z.L),a2=common*V2;
            I h=a1.hull(0),k=a2.hull(0);
            I H1=h1[j]+h,H2=h2[j]+k;
            I B1,B2;
            if(i){
                B1=(b1[j]+(a1*mult).hull(0))*invS;
                B2=(b2[j]+(a2*mult).hull(0))*invS;
            }else{
                B1=(h*n*z.L*f.b)*invS;
                B2=(k*n*z.L*f.b)*invS;
            }
            h1[j]=h1[j]+(i==j?h:a1); h2[j]=h2[j]+(i==j?k:a2);
            b1[j]=b1[j]+(i==j?h:a1)*mult;
            b2[j]=b2[j]+(i==j?k:a2)*mult;
            I D1=f.d*H1+B1+local*z.L;
            I D2=f.d*H2+B2;
            I P1=grad*V1+F*H1-3*f.N*B1+conv*z.L;
            I P2=grad*V2+F*H2-3*f.N*B2;
            A[i*(i+1)/2+j]={dx*C*D1.mag(),dx*C*D2.mag(),dx*gain*P1.mag(),dx*gain*P2.mag()};
        }
        A[i*(i+1)/2].d1+=C*f.d.mag();
        A[i*(i+1)/2].p1+=gain*F.mag();
        A[i*(i+1)/2+i].p1+=2*gain*F.mag();
    }
}

Vec maxbox(const Vec* v,Cover a){
    Vec x={0,0};
    for(int j=a.first;j<a.end;++j)x=join(x,v[j]);
    return x;
}
void solve(int n,int origins,Matrix* A,Vec* source,Vec* data,const Cover* pixels,
           I length, Vec* bound,int count,double slope){
    // Independent columns. Positive linear domination permits superposition.
    vector<Vec> old(n),tmp(n),g(origins);
    for(int i=0;i<n;++i){
        old[i]=maxbox(data,pixels[i]);
        tmp[i]=old[i];
    }
    I damping=exponential(-length);
    double h=length.h;
    for(int it=0;it<36;++it){
        fill(g.begin(),g.end(),Vec{0,0});
        for(int i=0;i<n;++i){
            Vec price=count==0?source[i]:count==1?Vec{0,slope}:count==3?Vec{1,1}:Vec{0,0};
            auto row=A+i*(i+1)/2;
            for(int j=0;j<=i;++j){
                price.z+=row[j].d1*tmp[j].z+row[j].d2*tmp[j].w;
                price.w+=row[j].p1*tmp[j].z+row[j].p2*tmp[j].w;
            }
            auto range=pixels[i];
            for(int j=range.first;j<range.end;++j)g[j]=join(g[j],price);
        }
        bool accepted=true;
        for(int i=0;i<n;++i){
            auto G=maxbox(g.data(),pixels[i]);
            Vec next=plusv(old[i],scale(h,G));
            if(!(next.z<=tmp[i].z && next.w<=tmp[i].w)){
                accepted=false;
                tmp[i]=join(tmp[i],scale(it<5?1.002:1.02,next));
            }
        }
        if(!accepted && it==6){
            Vec top=maxbox(tmp.data(),{0,n});
            double pad=max(top.z,top.w)*0x1p-27;
            for(auto& v:tmp)v=plusv(v,{pad,pad});
        }
        if(accepted){
            for(int i=0;i<n;++i){
                auto G=maxbox(g.data(),pixels[i]);
                bound[i]=plusv(old[i],scale(h,G));
            }
            for(int j=0;j<origins;++j){
                data[j].z+=h*g[j].z;
                data[j].w=damping.h*data[j].w+(1-damping.l)*g[j].w;
            }
            return;
        }
    }
    throw runtime_error("tube iteration");
}
extern "C" int sweep(int n,int o,int sub,int col,const I* bounds,const double* costs,
                     const I* beginend,const double* guard,const double* weights,
                     Vec* state,Vec* terminal,double *stats,int start){
  try{
    prepare();
    check(n>0 && !(n&(n-1)) && n<=1024 && o<=16384 && o>0 && col>0&&col<=4,"size");
    vector<Col> unit(n),f(n);
    vector<Vec> force(n),end(n);
    vector<Matrix> matrix(n*(n+1)/2);
    vector<Cover> foot(n);
    for(int s=0;s<sub;++s){
        auto* b=bounds+s*n*7;
        const I *times=beginend+3*s;
        I first=times[0],last=times[1],length=times[2];
        check(length.l>0&&first.l>=0&&last.h>first.l,"time");
        I f0=exponential(-first),f1=exponential(-last);
        double minimum=1e100;
        for(int i=0;i<n;++i){
            minimum=min(minimum,b[i*7].l);
            int left=max(0,int(ceil(((1-(1-I(double(i)/n))*f0)*o).l))-1);
            int right=min(o,int(floor(((1-(1-I(double(i+1)/n))*f1)*o).h))+1);
            check(left<right&&right<=o,"empty incidences");
            foot[i]={left,right};
        }
        if(s==0){
            double delta=costs[7];
            check(delta>=0&&minimum>delta,"jump");
            for(int k=0;k<o;++k){
                state[k].z+=delta/(-(-minimum+delta));
                state[k].w+=costs[8];
                if(col>1)state[k+o].w+=costs[10];
            }
        }
        constraints(n,b,costs,0,unit.data(),force.data());
        constraints(n,b,costs,*guard,f.data(),nullptr);
        jac(n,f.data(),matrix.data());
        vector<Vec> combined(n);
        for(int j=0;j<col;++j){
            solve(n,o,matrix.data(),force.data(),state+j*o,foot.data(),length,end.data(),j,costs[9]);
            for(int i=0;i<n;++i){
                terminal[j*n+i]=join(terminal[j*n+i],end[i]);
                stats[2*j]=max(stats[2*j],end[i].z);
                stats[2*j+1]=max(stats[2*j+1],end[i].w);
                combined[i]=plusv(combined[i],scale(weights[j],end[i]));
            }
        }
        for(int i=0;i<n;++i){
            double e=max(combined[i].z,combined[i].w);
            stats[8]=max(stats[8],e);
            if(e>=*guard){finish();return 2;}
            auto& z=f[i];
            stats[9]=min(stats[9],z.L.l);
            stats[10]=max(stats[10],z.N.mag());
            stats[11]=max(stats[11],z.U.mag());
            stats[12]=max(stats[12],z.g.mag());
            if(start){
                stats[22]=max(stats[22],z.J.mag());
                stats[23]=max(stats[23],z.d.mag());
            }
            if(i==n-1){
                I Q=z.R*z.U,q=z.R*z.N,k=(z.g/z.b-1).cross(z.R*z.d/z.b);
                stats[13]=max(stats[13],Q.mag());
                stats[14]=max(stats[14],q.mag());
                stats[15]=max(stats[15],k.h);
                stats[16]=min(stats[16],k.l);
                // Closed strips. Each active condition must hold, also at an exact knot.
                double knots[]={0,470,490,500,510,520,525,530,536};
                double low[]={0,124,150,165,180,197,208,221};
                double high[]={202,178,169,162,155,144,137,128};
                if(1000*k.h>536||1000*q.mag()>340)stats[17]=1;
                for(int j=0;j<8;++j)if(1000*k.h>=knots[j]&&-1000*k.l>=-knots[j+1]){
                    if(1000*Q.mag()>high[j] || (low[j] && -1000*max(q.l,-q.h)>-low[j]))stats[17]=1;
                }
            }
            if(s+1==sub){
                stats[18]=max(stats[18],(z.R*z.U).mag());
                stats[19]=max(stats[19],z.U.mag());
                if(i==n-1){
                    stats[20]=min(stats[20],(f1*z.R).l);
                    stats[21]=max(stats[21],(f1*z.R).h);
                }
            }
        }
    }
    finish();return 0;
  }catch(const exception& e){
    fprintf(stderr,"sweep: %s\n",e.what());fesetround(FE_TONEAREST);
    return 1;
  }
}
