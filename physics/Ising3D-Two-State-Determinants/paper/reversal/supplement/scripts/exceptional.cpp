#include <cassert>
#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
using namespace std;
// GF(3)[s] / (s^4+s+2), little-endian base 3
int add[81][81],mul[81][81], neg[81], inv[81], Q[13][13];
int power(int x,int n){ return n==0?1:mul[x][power(x,n-1)]; }
void init(){
    for(int a=0;a<81;a++)for(int b=0;b<81;b++){
        int p[7]={},r=0;
        int ti[4]={1,3,9,27};
        for(int i=0;i<4;i++){
            r+=ti[i]*((a/ti[i]+b/ti[i])%3);
            for(int j=0;j<4;j++)p[i+j]+=((a/ti[i])%3)*((b/ti[j])%3);
        }
        for(int i=6;i>=4;i--){p[i-4]+=p[i];p[i-3]+=2*p[i];}
        add[a][b]=r;
        for(int i=0;i<4;i++)mul[a][b]+=ti[i]*(p[i]%3);
        if(!r)neg[a]=b;
        if(mul[a][b]==1)inv[a]=b;
    }
    for(int a=1;a<81;a++)assert(inv[a] && power(a,80)==1);
    for(int t=0;t<13;t++){// interpolation basis
        int s[13]={1};
        for(int j=0;j<13;j++)if(j!=t){
            int d=inv[add[t][neg[j]]];
            for(int i=12;i>=0;i--)s[i]=mul[d][add[i?s[i-1]:0][mul[neg[j]][s[i]]]];
        }
        for(int i=0;i<13;i++)Q[t][i]=s[i];
    }
}
struct M{int a,b,c,d;};
int tr(M a){return add[a.a][a.d];}
int det(M a){return add[mul[a.a][a.d]][neg[mul[a.b][a.c]]];}
int prod(M a,M b){return add[add[mul[a.a][b.a]][mul[a.b][b.c]]][add[mul[a.c][b.b]][mul[a.d][b.d]]];}
using R=array<int,73>;
R product(R p,R q){
    R r={};
    for(int i=0;i<73;i++)if(p[i])for(int j=0;i+j<73;j++)
        r[i+j]=add[r[i+j]][mul[p[i]][q[j]]];
    return r;
}
int matrix[12][12];
R charpoly(int i,int j,int k){
    int ray[]={i,inv[i],j,inv[j],k,inv[k]};
    R p={};
    for(int t=0;t<13;t++){
        int L[12][12],d=1;
        for(int a=0;a<12;a++){
            int x=mul[neg[t]][ray[a/2]];
            for(int b=0;b<12;b++)L[a][b]=add[a==b][mul[x][matrix[a][b]]];
        }
        for(int a=0;a<12;a++){
            int b=a;
            while(b<12&&!L[b][a])b++;
            if(b==12){d=0;break;}
            if(a!=b){swap(L[b],L[a]);d=neg[d];}
            d=mul[d][L[a][a]];
            for(int c=a+1;c<12;c++)if(L[c][a]){
                int z=mul[neg[L[c][a]]][inv[L[a][a]]];
                for(int l=a+1;l<12;l++)L[c][l]=add[L[c][l]][mul[z][L[a][l]]];
            }
        }
        for(int l=0;l<=12;l++)p[l]=add[p[l]][mul[d][Q[t][l]]];
    }
    assert(p[0]==1);return p;
}
int main(){
    init();
    int pts[][7]={{0,0,0,0,0,1,0},{0,0,0,0,0,2,0},{2,0,1,1,1,1,1},{0,1,0,0,0,2,1},{0,2,0,2,2,2,0},{2,2,2,2,0,0,0},{1,2,0,2,1,1,0}};
    vector<int> h,ph;
    for(int i=0;i<81;i++){ if(power(i,9)==i)h.push_back(i); if(i&&i<=inv[i])ph.push_back(i);}
    assert(h.size()==9&&ph.size()==41);
    M C={1,1,2,1};assert(tr(C)==2&&det(C)==2);
    for(auto [a,b,d,e,g,h1,i] : pts){
        vector<M> av,bv;
        for(int x:h)for(int y:h)for(int z:h)for(int w:h){
            M S={x,y,z,w};
            if(tr(S)==a && det(S)==d && prod(S,C)==h1)av.push_back(S);
            if(tr(S)==b && det(S)==e && prod(S,C)==i)bv.push_back(S);
        }
        bool found=false;
        for(auto A:av)for(auto B:bv)if(!found&&prod(A,B)==g){
            found=true;
            for(int j=0;j<6;j++)for(int k=0;k<6;k++){
                M S=j==k?A:(j/2==k/2?C:B);
                matrix[2*j][2*k]=S.a;matrix[2*j][2*k+1]=S.b;
                matrix[2*j+1][2*k]=S.c;matrix[2*j+1][2*k+1]=S.d;
            }
        }
        assert(found);
        R result={1};int count=0;
        for(int x:ph)for(int y:ph)if(y<=x)for(int z:ph)if(z<=y){
            int n=(x==z?1:x==y||y==z?3:6);
            for(int r:{x,y,z})if(inv[r]!=r)n*=2;
            count+=n;
            R p=charpoly(x,y,z);
            while(n){if(n&1)result=product(result,p);n>>=1;if(n)p=product(p,p);}
        }
        assert(count==80*80*80);
        R coef={1}; // 80^3 = -1 mod 81, take reciprocal
        for(int n=1;n<=72;n++){
            for(int j=1;j<=n;j++)coef[n]=add[coef[n]][neg[mul[result[j]][coef[n-j]]]];
            if(coef[n])cout<<n<<'='<<coef[n]<<' ';
        }
        cout<<endl;
    }
}
