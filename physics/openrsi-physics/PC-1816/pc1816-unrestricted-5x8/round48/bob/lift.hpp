// Replay all full Bob covers for surviving marked incidence graphs.
#include <algorithm>
#include <cstdint>
#include <string>
#include <iostream>
#include <sstream>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint32_t;
inline int wt(U x){return __builtin_popcount(x);}
inline U one(U x){return x&-x;}
uint64_t cases=0,nodes=0,dead=0,more=0;
struct Lift{
    U a[15]{},hub=0,conflict[31]{},chosen[8]{},xperp=0;
    U sets[9][243]{};
    string profile,raw;
    int least=2;
    void parse(){
        istringstream row(raw);string parts,word;
        row>>parts>>word;
        if(parts=="direct"){
            profile=word;
            if(!(row>>hub))throw range_error("missing x");
            for(auto &v:a){
                if(!(row>>v)||wt(v)!=2)throw range_error("bad pair");
                if(!(v&hub)){
                    conflict[__builtin_ctz(v)]|=v^one(v);
                    conflict[__builtin_ctz(v&(v-1))]|=one(v);
                }
            }
            return;
        }
        replace(parts.begin(),parts.end(),',',' ');
        istringstream in(parts);in>>profile;
        int h=0,l,j=0,c=0;
        int size[5]={};
        while(in>>l){
            if(l>0 && l%3==2)++c;
            for(int i=0;i<abs(l);i++){
                U z=(1u<<(h+i))|(1u<<(h+(l<0?i+1:(i+1)%l)));
                int k=word.at(j++)-'0';
                a[3*k+size[k]++]=z;
                conflict[__builtin_ctz(z)]|=z^one(z);
                conflict[__builtin_ctz(z&(z-1))]|=one(z);
            }
            h+=abs(l)+(l<0);
        }
        least=max(2,3-c);
        hub=1u<<(h+15-j);
        for(int i=0;i<5;i++){
            if(size[i]!=profile[i]-'0')throw range_error("colour count");
            if(size[i]==2)xperp|=a[3*i]&a[3*i+1];
            if(size[i]==1)xperp|=a[3*i];
            for(int s=size[i];s<3;s++){
                U e;if(!(row>>e)||wt(e)!=1||e>=hub)throw range_error("bad endpoint");
                a[3*i+s]=e|hub;
            }
        }
    }
    void emit(int d,int phase){
        ++dead;
        cout<<raw<<" : "<<phase;
        bool big=false;
        for(int i=0;i<d;i++){cout<<' '<<chosen[i];big|=wt(chosen[i])>3;}
        more+=big;cout<<'\n';
    }
    void cover(int d,int k,int nh,U ban,int phase){
        ++nodes;
        if(!k){emit(d,phase<0?d:phase);return;}
        if(d>=8)return;
        U *src=sets[d], *dst=sets[d+1],p=src[0];
        for(int i=1;i<k;i++){
            U v=src[i];
            if((v&hub)<(p&hub)||((v&hub)==(p&hub)&&wt(v)<wt(p)))p=v;
            if(!(p&hub)&&wt(p)==3)break;
        }
        if(p&hub){if(phase<0)phase=d;}
        else if(8-d<=least-nh)return;
        for(U t=p;t;t=(t-1)&p){
            if(wt(t)<3)continue;
            U next=ban;
            if(t&hub){
                if(wt(t)>3 || t&ban)continue;
                U e=t^hub,f=conflict[__builtin_ctz(e)];
                if(e&f)continue;
                next|=f|conflict[__builtin_ctz(e&(e-1))];
            }else if(8-d<=least-nh || (phase<0 && !(t&~xperp)))continue;
            int j=0;
            for(int i=0;i<k;i++){
                if(!(t&~src[i]))continue;
                U r=src[i]&(~t|hub);
                if(wt(r)<3 || (wt(r)==3&&(r&hub)&&(r&next))){j=-1;break;}
                dst[j++]=r;
            }
            if(j<0)continue;
            chosen[d]=t;
            cover(d+1,j,nh+!!(t&hub),next,phase);
        }
    }
    void run(){
        ++cases;parse();
        U *w=sets[0];w[0]=0;
        for(int i=0,k=1;i<5;i++,k*=3)
            for(int j=0;j<k;j++)for(int s=2;s>=0;s--)
                w[j+k*s]=w[j]|a[3*i+s];
        sort(w,w+243,[](U a,U b){return wt(a)!=wt(b)?wt(a)<wt(b):a<b;});
        int k=unique(w,w+243)-w;
        cover(0,k,0,0,-1);
    }
};
