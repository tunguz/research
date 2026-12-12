#include "canon.hpp"
#include <fstream>
#include <set>
set<Key> ok;
#include <map>
struct Extra:Graph{
    int phase;
    U used=0,priv=0,avail=0;
    bool match(int i,U y){
        if(y&hub && profile[i]=='3')return true;
        for(int j=3*i;j<3*i+3;j++){
            if(bool(y&hub)!=bool(a[j]&hub))continue;
            U rest=0;for(int l=0;l<15;l++)if(l!=j)rest|=a[l];
            if(wt(y&rest&~hub)<wt(a[j]&rest&~hub))return false;
            U v=a[j];a[j]=y;fill(adj,adj+15,0);
            Key k=canon();a[j]=v;
            if(!ok.count(k))return false;
        }
        return true;
    }
    int classify(int i,U y,U* w,int k){
        int count=0;
        for(int j=0;j<k;j++){
            U z=w[j]|y;
            bool hit=false;
            for(int b=0;b<d;b++)if(!(chosen[b]&~z)){hit=true;break;}
            if(hit)continue;
            U rem=z&(~used|hub);
            if(d==8||wt(rem)<3)return -1;
            if(wt(rem)==3&&(rem&hub)&&((rem&forbid)||(conflict[__builtin_ctz(rem^hub)]&rem)))return -1;
            sets[d][count++]=rem;
        }
        if(!count)return 0;
        return possible(d,count,forbid)?1:-1;
    }
    bool possible(int depth,int count,U f){
        if(!count)return true;
        if(depth==8)return false;
        U* src=sets[depth],*dst=sets[depth+1];
        U p=src[0];
        for(int i=1;i<count;i++)if(wt(src[i])<wt(p))p=src[i];
        for(U t=p;t;t=(t-1)&p){
            if(wt(t)!=3)continue;
            U nf=f;
            if(t&hub){
                U z=t^hub;
                if(t&f || conflict[__builtin_ctz(z)]&z)continue;
                nf|=conflict[__builtin_ctz(z)]|conflict[__builtin_ctz(z&(z-1))];
            }
            int j=0;
            for(int i=0;i<count;i++){
                if(!(t&~src[i]))continue;
                U r=src[i]&(~t|hub);
                if(wt(r)<3 || (wt(r)==3&&(r&hub)&&(r&nf))){j=-1;break;}
                dst[j++]=r;
            }
            if(j>=0&&possible(depth+1,j,nf))return true;
        }
        return false;
    }
    int d=0;
    U forbid=0;
    void check(){
        string line=raw;
        int sep=line.find(':');
        raw=line.substr(0,sep);parse();
        istringstream in(line.substr(sep+1));
        in>>phase;
        U t;
        while(in>>t){
            if(t&hub)priv|=t^hub;
            used|=t;
            chosen[d]=t;++d;
        }
        cout<<line;
        used|=hub;
        for(U z=priv;z;z&=z-1)forbid|=conflict[__builtin_ctz(z)];
        for(U v:a)avail^=(v&~hub);
        for(int i=0;i<5;i++){
            U w[81];w[0]=0;
            int k=1;
            for(int j=0;j<5;j++)if(i!=j){
                for(int l=0;l<k;l++)for(int b=2;b>=0;--b)
                    w[l+k*b]=w[l]|a[3*j+b];
                k*=3;
            }
            int n=0;bool safe=true;
            for(int j=0;j<k;j++){
                U z=w[j];bool covered=false,withx=false;
                for(int b=0;b<d;b++){
                    U miss=chosen[b]&~z;
                    if(!miss)covered=true;
                    if(!(miss&~hub))withx=true;
                }
                if(!withx)safe=false;
                if(!covered)w[n++]=z;
            }
            k=n;
            cout<<" ;";
            for(int tx=0;tx<=1;tx++){
                if(!tx&&profile[i]!='3')continue;
                if(tx&&safe)cout<<" s";
                for(U q=avail;;q&=q-1){
                    U b=one(q);
                    for(U l=(tx?0:q&(q-1));;l&=l-1){
                        U c=one(l);
                        U y=b|c|(tx?hub:0);
                        if(!(b&conflict[c?__builtin_ctz(c):30])&&wt(y&priv)<=1){
                            if(wt(y)<2)y|=hub<<1;
                            if(wt(y)<2)y|=hub<<2;
                            int r=classify(i,y,w,k);
                            if(r>=0 && match(i,y))cout<<' '<<(r?-int(y):int(y));
                        }
                        if(!l)break;
                    }
                    if(!q)break;
                }
            }
        }
        cout<<'\n';
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    string line;
    if(argc!=2)return 2;
    ifstream projections(argv[1]);
    while(getline(projections,line)){
        Graph g;g.raw=line;g.parse();ok.insert(g.canon());
    }
    while(getline(cin,line)){
        Extra g;g.raw=line;g.check();
    }
}
