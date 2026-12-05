/* Integer kernels for screening candidate windows. The submitted input is checked by check.py. */
#include <stdint.h>

typedef signed __int128 S;
typedef unsigned __int128 U;
typedef signed _BitInt(256) W;
typedef struct { uint64_t lo, hi; } Word;
typedef struct { S c[6], r, norm; } Model;
typedef struct { S l,h; } Interval;
enum { MAX_N=29 };
static inline S get(Word v) { return (S)(((U)v.hi<<64)|v.lo); }
static inline Word put(S x) { U v=(U)x;return (Word){(uint64_t)v,(uint64_t)(v>>64)}; }
static inline S ab(S x) { return x<0?-x:x; }
static inline W wab(W x){return x<0?-x:x;}
static inline W mul(S a,S b){return (W)a*b;}
static inline W ceilshift(W x,int q){return -((-x)>>q);}
static inline S narrow(W x,int *ok) {
    const W bound=(W)1<<116;
    if(x<=-bound||x>=bound){*ok=0;return 0;} return (S)x;
}
static inline S down(S x,int k){return x>=0?x/k:-((-x+k-1)/k);}
static inline S up(S x,int k){return -down(-x,k);}
static inline S times(S x,S h,int Q,int *ok){return narrow(mul(x,h)>>Q,ok);}
static inline W minimum(W x,W y){return x<y?x:y;}
static inline W maximum(W x,W y){return x>y?x:y;}

static inline void convolve(W *acc,W *rad,const Model*a,const Model*b,int d,int factor){
    for(int k=0;k<d;k++) if(a->c[k]) for(int l=0;l<d;l++)
        acc[k+l]+=factor*mul(a->c[k],b->c[l]);
    *rad+=factor*(mul(a->r,b->norm)+mul(b->r,a->norm)+mul(a->r,b->r));
}
static void update_norm(Model*m,int d){m->norm=0;for(int k=0;k<d;k++)m->norm+=ab(m->c[k]);}
static void time_models(Model M[][4],int Q,int d,int n,int *ok){
    for(int j=0;j<n&&*ok;j++){
        W sum[3][11]={{0}},r[3]={0};
        for(int k=0;k<=j;k++)convolve(sum[0],r,&M[k][0],&M[j-k][1],d,1);
        for(int k=0;2*k<=j;k++){
            int f=(k*2==j)?1:2;
            for(int xy=0;xy<2;xy++)convolve(sum[1+xy],&r[1+xy],&M[k][xy],&M[j-k][xy],d,f);
        }
        for(int xy=0;xy<2;xy++){
            Model *z=&M[j+1][xy],*p=&M[j+1][xy+2];
            for(int k=0;k<d;k++)z->c[k]=down(M[j][2+xy].c[k],j+1);
            z->r=up(M[j][2+xy].r,j+1)+d;update_norm(z,d);
            W rad=(xy?r[1]+r[2]:2*r[0])+((W)M[j][xy].r<<Q);
            for(int k=0;k<2*d-1;k++){
                W v=xy?sum[2][k]-sum[1][k]:-2*sum[0][k];
                if(k<d){
                    v-=((W)M[j][xy].c[k]*((W)1<<Q));
                    p->c[k]=down(narrow(v>>Q,ok),j+1);
                }else rad+=wab(v);
            }
            p->r=up(narrow(ceilshift(rad,Q),ok)+d,j+1)+d;
            update_norm(p,d);
        }
    }
}
static inline void prod(Interval a,Interval b,int square,W *lo,W *hi){
    if(square){
        W x=mul(a.l,a.l),y=mul(a.h,a.h);
        *lo=(a.l<0&&a.h>0)?0:minimum(x,y);
        *hi=maximum(x,y);
    }else{
        W x=mul(a.l,b.l),y=mul(a.l,b.h),z=mul(a.h,b.l),w=mul(a.h,b.h);
        *lo=minimum(minimum(x,y),minimum(z,w));*hi=maximum(maximum(x,y),maximum(z,w));
    }
}
static void time_bounds(Interval M[][4],int Q,int n,int *ok){
    for(int j=0;j<=n&&*ok;j++){
        W l[3]={0},h[3]={0};
        for(int k=0;k<=j;k++){
            W a,b;prod(M[k][0],M[j-k][1],0,&a,&b);l[0]+=a;h[0]+=b;
            if(2*k<=j){
                int same=(2*k==j),f=same?1:2;
                for(int xy=0;xy<2;xy++){
                    prod(M[k][xy],M[j-k][xy],same,&a,&b);l[1+xy]+=f*a;h[1+xy]+=f*b;
                }
            }
        }
        for(int xy=0;xy<2;xy++){
            Interval x=M[j][xy],p=M[j][xy+2];
            M[j+1][xy]=(Interval){down(p.l,j+1),up(p.h,j+1)};
            W a=(-(W)x.h*((W)1<<Q))+(xy?l[2]-h[1]:-2*h[0]);
            W b=(-(W)x.l*((W)1<<Q))+(xy?h[2]-l[1]:-2*l[0]);
            M[j+1][xy+2]=(Interval){down(narrow(a>>Q,ok),j+1),up(narrow(ceilshift(b,Q),ok),j+1)};
        }
    }
}
/* mode 0 computes a full scalar-time step. Modes 1 and 2 expose the coefficients for the crossing. */
int hh_series(int Q,int degree,int n,int mode,const Word *in,int ni,Word *out){
    if(Q>110||Q<64||degree<1||degree>5||n<8||n>28)return 0;
    int ok=1,d=degree+1,at=0,w=0;
    Model m[MAX_N][4]={0};Interval iv[MAX_N+1][4]={0};
    for(int i=0;i<ni;i++) if(get(in[i])<=-((S)1<<116)||get(in[i])>=((S)1<<116))return 0;
    if(mode!=2){
        for(int i=0;i<4;i++){
            for(int k=0;k<d;k++)m[0][i].c[k]=get(in[at++]);
            m[0][i].r=get(in[at++]);update_norm(&m[0][i],d);
        }
        time_models(m,Q,d,n,&ok);
        if(!ok)return 0;
        if(mode==1){
            for(int i=0;i<4;i++)for(int j=0;j<=n;j++){
                for(int k=0;k<d;k++)out[w++]=put(m[j][i].c[k]);
                out[w++]=put(m[j][i].r);
            }return 1;
        }
    }
    for(int i=0;i<4;i++){iv[0][i].l=get(in[at++]);iv[0][i].h=get(in[at++]);}
    time_bounds(iv,Q,n,&ok);if(!ok)return 0;
    if(mode==2){
        for(int i=0;i<4;i++){out[w++]=put(iv[n+1][i].l);out[w++]=put(iv[n+1][i].h);}return 1;
    }
    S h=get(in[at++]);Interval hp={get(in[at]),get(in[at+1])};
    for(int i=0;i<4;i++){
        Model z=m[n][i];
        for(int j=n-1;j>=0;j--){
            for(int k=0;k<d;k++)z.c[k]=m[j][i].c[k]+times(z.c[k],h,Q,&ok);
            z.r=m[j][i].r+narrow(ceilshift(mul(z.r,h),Q),&ok)+d;
        }
        W a,b;prod(iv[n+1][i],hp,0,&a,&b);
        S l=narrow(a>>Q,&ok),r=narrow(ceilshift(b,Q),&ok),v=(l+r)>>1;
        z.c[0]+=v;z.r+=r-v;
        for(int k=0;k<d;k++)out[w++]=put(z.c[k]);
        out[w++]=put(z.r);
    }
    return ok;
}

static void poly_product(const S*a,const S*b,S*c,int d,int Q,int*ok){
    for(int k=0;k<d;k++){
        W z=0;
        for(int i=0;i<=k;i++)z+=mul(a[i],b[k-i]);
        c[k]=narrow(z>>Q,ok);
    }
}
static S reciprocal_head(S a,int Q,int*ok){
    W num=(W)1<<(2*Q),den=(W)a;int shift=0;
    if(a<=0){*ok=0;return 0;}
    while(den<=num/2){den*=2;shift++;}
    if(shift>=116){*ok=0;return 0;}
    S q=0;
    for(;shift>=0;shift--,den>>=1)if(num>=den){num-=den;q|=(S)1<<shift;}
    return q;
}
int hh_time_poly(int Q,int degree,int n,const Word*in,Word*out){
    if(Q>110||Q<64||degree<1||degree>5||n<8||n>28)return 0;
    int d=degree+1,ok=1;
    S C[29][6],T[6]={0},tx[6],dx[6],r[6],aa[6],bb[6],delta[6];
    for(int j=0;j<=n;j++)for(int k=0;k<d;k++)C[j][k]=narrow((W)get(in[j*d+k]),&ok);
    T[0]=narrow((W)get(in[(n+1)*d]),&ok);
    for(int it=0;it<12&&ok;it++){
        for(int k=0;k<d;k++){tx[k]=C[n][k];dx[k]=0;}
        for(int j=n-1;j>=0;j--){
            poly_product(tx,T,aa,d,Q,&ok);
            poly_product(dx,T,bb,d,Q,&ok);
            for(int k=0;k<d;k++){
                tx[k]=narrow((W)aa[k]+C[j][k],&ok);
                dx[k]=narrow((W)bb[k]+(j+1)*C[j+1][k],&ok);
            }
        }
        r[0]=reciprocal_head(dx[0],Q,&ok);for(int k=1;k<d;k++)r[k]=0;
        for(int j=0;j<6&&ok;j++){
            poly_product(dx,r,aa,d,Q,&ok);
            for(int k=0;k<d;k++)aa[k]=(k?0:((S)2<<Q))-aa[k];
            poly_product(r,aa,bb,d,Q,&ok);
            for(int k=0;k<d;k++)r[k]=bb[k];
        }
        poly_product(tx,r,delta,d,Q,&ok);
        for(int k=0;k<d;k++)T[k]=narrow((W)T[k]-delta[k],&ok);
    }
    for(int k=0;k<d;k++)out[k]=put(T[k]);
    return ok;
}
