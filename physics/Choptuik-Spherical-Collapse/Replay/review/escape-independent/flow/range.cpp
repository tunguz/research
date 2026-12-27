// Simultaneous closed-cell enclosure from the raw 9-node polynomial tensor.
#include "../trapping/interval.hpp"
#include <cstring>
namespace range_solver {
constexpr int K=17,J=193,L=K*J;
constexpr double pad=0x1p-32;
using Big=__int128_t;
static vector<double> basis(int n){
    prepare();
    vector<double> ts(J*(n+1));
    for(int i=0;i<=n;i++){
        I t[J]; t[0]=1; t[1]=(2*i-n)/double(n);
        for(int j=2;j<J;j++)
            t[j]=(2*t[j/2]*t[(j+1)/2]-t[j%2]).cross(I(-1,1));
        for(int j=0;j<J;j++){
            check((t[j].h-t[j].l)<=0x1p-34,"Chebyshev basis");
            ts[j*(n+1)+i]=t[j].l;
        }
    }
    finish();
    return ts;
}
}
#pragma STDC FENV_ACCESS OFF
namespace range_solver {
static void matrix(int p,int d,double (&m)[9][9]){
    for(int h=0;h<9;h++){
        Big row[9]={1},den=1;
        for(int j=0;j<9;j++)if(j!=h){
            int u=4*(2*p+1)-d*j;
            for(int a=8;a>=1;a--)row[a]=u*row[a]+4*row[a-1];
            row[0]*=u;
            den*=d*(h-j);
        }
        for(int a=0;a<=8;a++)m[a][h]=double(row[a])/double(den);
    }
}
struct Reader{
    const char *s;
    void skip(){while(*s&&*s<=32)s++;}
    bool end(){skip();if(*s!=']')return false;s++;return true;}
    void need(char c){skip();check(*s==c,"bad proposal format");s++;}
    double coeff(){
        skip(); bool neg=*s=='-';s+=neg;
        const char *q=s;
        double v=0;
        while(*s>='0'&&*s<='9'){v=10*v+(*s-'0');s++;}
        check(s>q&&s-q<=46,"bad integer");
        return (neg?-v:v)*0x1p-104;
    }
    void field(double* a){
        need('[');int k=0;
        while(!end()){
            check(k<K,"time degree");
            if(k)need(',');
            need('[');int j=0;
            while(!end()){
                check(j<J,"radial degree");
                if(j)need(',');
                a[k*J+j]=coeff();j++;
            }
            k++;
        }
    }
};
struct Chart{
    int n=0,b=0;
    array<string,9> names;
    vector<double> coefficients,vertices,weights,ts;
    double mass[7][9];
    void load(const char **raw,int count,int sub){
        bool same=n==count&&b==sub;
        for(int r=0;same&&r<9;r++)same=names[r]==raw[r];
        if(same) return;
        if(n!=count)ts=basis(count);
        n=0;b=0; // do not reuse on failure
        int size=(count+1)*(sub+1);
        coefficients.assign(7*9*L,0);
        vertices.assign(7*9*size,0);
        weights.resize(L);
        for(int k=0;k<K;k++)for(int j=0;j<J;j++)
            weights[k*J+j]=k*(k-1)/(2.*sub*sub)+j*j*(j*j-1.)/(6.*count*count);
        for(int h=0;h<9;h++){
            names[h]=raw[h];
            Reader r{raw[h]};
            r.need('[');
            for(int f=0;f<7;f++){
                if(f)r.need(',');
                auto *a=coefficients.data()+L*(f*9+h);
                r.field(a);
                double sum=0;
                for(int t=0;t<L;t++)sum+=abs(a[t]);
                mass[f][h]=sum;
                for(int k=0;k<=sub;k++){
                    double u=(2*k-sub)/double(sub);
                    double *dest=vertices.data()+size*(f*9+h)+(count+1)*k;
                    for(int j=0;j<J;j++){
                        double x=0;
                        for(int i=K-1;i>=0;i--)x=x*u+a[i*J+j];
                        if(!x)continue;
                        const double *T=ts.data()+j*(count+1);
                        for(int i=0;i<=count;i++)dest[i]+=x*T[i];
                    }
                }
            }
            r.need(']');r.skip();check(!*r.s,"proposal trailing data");
        }
        n=count;b=sub;
    }
    void restrict_phase(int part,int parts,I *dest){
        double m[9][9];matrix(part,parts,m);
        int size=(b+1)*(n+1);
        vector<double> x(max(size,L)),y(max(size,L)),mid(size),rad(size);
        for(int f=0;f<7;f++){
            double total=0;
            fill(rad.begin(),rad.end(),0.);
            fill(y.begin(),y.end(),0.);
            for(int a=0;a<9;a++){
                const auto sum=[&](const double* source,int len){
                    fill_n(x.data(),len,0.);
                    for(int h=0;h<9;h++){
                        double mul=m[a][h];if(!mul)continue;
                        const double *p=source+h*len;
                        for(int i=0;i<len;i++)x[i]+=mul*p[i];
                    }
                };
                for(int h=0;h<9;h++)total+=abs(m[a][h])*mass[f][h];
                sum(coefficients.data()+f*9*L,L);
                for(int i=0;i<L;i++)y[i]+=abs(x[i]);
                sum(vertices.data()+f*9*size,size);
                if(a==0)copy_n(x.begin(),size,mid.begin());
                else for(int i=0;i<size;i++)rad[i]+=abs(x[i]);
            }
            double curvature=0;
            for(int j=0;j<L;j++)curvature+=weights[j]*y[j];
            double extra=curvature*(1+0x1p-34)+total*pad+0x1p-920;
            for(int j=0;j<size;j++){
                double e=rad[j]+extra;
                x[j]=mid[j]-e;
                y[j]=mid[j]+e;
            }
            for(int k=0;k<b;k++)for(int i=0;i<n;i++){
                int a=k*(n+1)+i,c=a+n+1;
                dest[(k*n+i)*7+f]=I(min(min(x[a],x[a+1]),min(x[c],x[c+1])),
                                      max(max(y[a],y[a+1]),max(y[c],y[c+1])));
            }
        }
    }
};
}
#pragma STDC FENV_ACCESS ON
extern "C" int ranges(const char **raw,int n,int sub,int part,int parts,I *dest){
    static thread_local range_solver::Chart chart;
    try{
        check(raw&&dest&&(n==512||n==1024)&&sub>=1&&sub<=32&&!(sub&(sub-1))
              &&0<=part&&part<parts&&parts<=4096,"range parameters");
        for(int j=0;j<9;j++)check(raw[j],"null");
        prepare();finish();
        chart.load(raw,n,sub);
        chart.restrict_phase(part,parts,dest);
        check(fegetround()==FE_TONEAREST&&!fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW),"range fp");
        return 0;
    }catch(const exception& e){
        fprintf(stderr,"ranges: %s\n",e.what());fesetround(FE_TONEAREST);
        return 1;
    }
}
