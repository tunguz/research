// The unique repeated direction on Bob is also the only high-degree direction.
// Enumerate the words avoiding it first, then extend by one incidence per neighbour.
#include <algorithm>
#include <cstdint>
#include <string>
#include <iostream>
#include <sstream>
#include <set>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint32_t;
inline int wt(U x){return __builtin_popcount(x);}
inline U one(U x){return x&-x;}
uint64_t words=0,nodes=0,found=0,added=0,late=0,dead=0;
struct Solver {
    static constexpr int m=5,n=8;
    int shard=0,mod=1,least=2;
    vector<int> shape;
    string word,profile;
    U a[5][3]{}, sets[10][244]{},chosen[9]{},conflict[31]{};
    int sz[5]{},need[15]{},neigh=0;
    U xperp=0,leaves=0,fresh=0,hub=0;
    void build(){
        int h=0,j=0,b=0;
        leaves=0;
        for(int l:shape) {
            if(l>0 && l%3==2)++b;
            if(l<0)leaves|=(1u<<h)|(1u<<(h-l));
            for(int i=0;i<abs(l);i++){
                U z=(1u<<(h+i))|(1u<<(h+(l<0?i+1:(i+1)%l)));
                int k=word[j++]-'0';
                a[k][sz[k]++]=z;
            }
            h+=abs(l)+(l<0);
        }
        if(h+neigh>=31)throw range_error("mask length");
        fresh=1u<<h;hub=fresh<<neigh;
        least=max(2,3-b);
    }
    void emit(int d) {
        ++dead;
        cout<<profile;
        for(int l:shape)cout<<','<<l;
        cout<<' '<<word;
        for(int i=0;i<m;i++)for(int j=profile[i]-'0';j<3;j++)cout<<' '<<(a[i][j]^hub);
        cout<<" :";
        for(int i=0;i<d;i++)cout<<' '<<chosen[i];
        cout<<'\n';
    }
    int product(U* dest,int omit=-1){
        dest[0]=0;
        int c=1;
        for(int i=0;i<m;i++)if(i!=omit){
            for(int j=0;j<c;j++)for(int s=sz[i]-1;s>=0;--s)
                dest[j+s*c]=dest[j]|a[i][s];
            c*=sz[i];
        }
        return c;
    }
    bool done(U w,int d){
        for(int i=0;i<d;i++)if(!(chosen[i]&~w))return true;
        return false;
    }
    // All remaining words hit the hub. True triples using it can reuse
    // this answer but their two other positions have disjoint contacts.
    void finish(int d,int k,int nh,U forbidden,int step,U avail,U used){
        ++late;
        if(!k){extend(d,step,avail,used,nh,forbidden);return;}
        if(d>=n)return;
        U *src=sets[d], *dst=sets[d+1],p=src[0];
        for(int i=1;i<k && wt(p)>2;i++)if(wt(src[i])<wt(p))p=src[i];
        for(U t=p;t;t=(t-1)&p){
            int l=wt(t);
            if(l<2 || l>3)continue;
            U f=forbidden;
            if(l==2){
                if(t&forbidden)continue;
                U a1=conflict[__builtin_ctz(t)],a2=conflict[__builtin_ctz(t&(t-1))];
                if(a1&t)continue;
                f|=a1|a2;
            }else if(n-d<=least-nh)continue;
            int j=0;
            for(int i=0;i<k;i++){
                U r=src[i]&~t;
                if(!(t&~src[i]))continue;
                if(wt(r)<2 || (wt(r)==2 && r&f)){j=-1;break;}
                dst[j++]=r;
            }
            if(j<0)continue;
            chosen[d]=t|(l==2?hub:0);
            finish(d+1,j,nh+(l==2),f,step,avail,used|t);
        }
    }
    // Introduce one x-neighbour only after covering the previous lists.
    // On each word using it, an old group can be missing just its other
    // incidence. A new group needs at least two unused columns.
    void extend(int d,int step,U avail,U used,int nh,U f){
        ++added;
        if(step==neigh){emit(d);return;}
        int i=need[step];
        U options=avail|(fresh<<step);
        U w[81]; int k=product(w,i),count=0;
        for(int j=0;j<k;j++){
            U v=w[j]|hub;
            if(done(v,d))continue;
            w[count++]=v;
            int free=wt(v&~(used|hub));
            if(free>=2 && d<n)continue;
            U keep=(free&&d<n)?(~(used|v)):0;
            for(int b=0;b<d;b++){
                U miss=chosen[b]&~v;
                if(wt(miss)==1)keep|=miss;
            }
            options&=keep;
            if(!options)return;
        }
        int slot=sz[i]++;
        if(slot==2 && profile[i]=='1' && (a[i][slot-1]^hub)<fresh)
            options&=~((a[i][slot-1]^hub)-1);
        for(;options;options&=options-1){
            U e=one(options);
            a[i][slot]=e|hub;
            int j=0;
            for(int h=0;h<count;h++){
                U v=w[h]|e;
                if((e&used)&&done(v,d))continue;
                U r=v&~(used|hub);
                if(wt(r)<2 || (wt(r)==2 && (r&f || r&conflict[__builtin_ctz(r)]))){j=-1;break;}
                sets[d][j++]=r;
            }
            if(j>=0)finish(d,j,nh,f,step+1,avail&~e,used);
        }
        --sz[i];
    }
    // Before using any neighbour of x, need groups avoiding x.
    void search(int d,int k,U used){
        ++nodes;
        if(!k){++found;extend(d,0,leaves,used,0,0);return;}
        if(n-d<=least)return;
        U *src=sets[d], *dst=sets[d+1],p=src[0];
        for(int i=1;i<k && wt(p)>3;i++)if(wt(src[i])<wt(p))p=src[i];
        for(U t=p;t;t=(t-1)&p){
            if(!(t&~xperp))continue;
            if(wt(t)<3||wt(t)>3)continue;
            int j=0;
            for(int i=0;i<k;i++){
                U r=src[i]&~t;
                if(!(t&~src[i]))continue;
                if(wt(r)<3){j=-1;break;}
                dst[j++]=r;
            }
            if(j<0)continue;
            chosen[d]=t;
            search(d+1,j,used|t);
        }
    }
    void run() {
        if((words++)%mod!=shard)return;
        go();
    }
    void go() {
        fill(sz,sz+5,0);build();
        fill(conflict,conflict+31,0);
        U required=0;
        for(int i=0;i<m;i++){
            U both=~0u;
            for(int j=0;j<sz[i];j++){
                U v=a[i][j];both&=v;
                conflict[__builtin_ctz(v)]|=v^one(v);
                conflict[__builtin_ctz(v&(v-1))]|=one(v);
            }
            if(i>0 && profile[0]=='1' && sz[i]==2 && both)return;
            if(sz[i]<3)required|=both;
        }
        xperp=required;
        int k=product(sets[0]);
        search(0,k,0);
    }
    // Generate cyclic or linear words with canonical input names.
    static string canonical(string w,bool cycle) {
        string best=w;
        for(int i=0;i<2;i++,reverse(w.begin(),w.end())){
            for(int j=0;j<(cycle?(int)w.size():1);j++)best=min(best,w.substr(j)+w.substr(0,j));
        }
        return best;
    }
    void color(int pos,string left,vector<string> perms,string prev) {
        if(pos==(int)shape.size()){run();return;}
        int len=shape[pos];bool cycle=len>0;
        int l=abs(len);
        set<string> seen;
        auto rec=[&](auto& self,string w)->void{
            if((int)w.size()==l){
                if(w!=canonical(w,cycle)||seen.count(w))return;
                if(pos>0&&shape[pos-1]==len&&w<prev)return;
                vector<string> next;
                for(auto p:perms){
                    string v=w;
                    for(char&c:v)c=p[c-'0'];
                    v=canonical(v,cycle);
                    seen.insert(v);
                    if(v==w)next.push_back(p);
                }
                word+=w;
                color(pos+1,left,next,w);
                word.resize(word.size()-w.size());return;
            }
            for(int j=0;j<m;j++)if(left[j]){
                if(w.size() && cycle && ('0'+j)<w[0])continue;
                if((int)w.size()==l-1 && w.size() && ('0'+j)<w[0])continue;
                --left[j];self(self,w+char('0'+j));++left[j];
            }
        };
        rec(rec,"");
    }
    void shapes(int rem,int start){
        if(!rem){
            string left,p;
            for(int i=0;i<m;i++){left+=char(profile[i]-'0');p+=char('0'+i);}
            vector<string> perms;
            do{
                bool ok=true;
                for(int i=0;i<m;i++)if(profile[i]!=profile[p[i]-'0'])ok=false;
                if(ok)perms.push_back(p);
            }while(next_permutation(p.begin(),p.end()));
            color(0,left,perms,"");return;
        }
        for(int i=start;i<=rem*2+1;i++){
            int len=(i&1)?i/2:-i/2;
            if(len>0&&len<3)continue;
            shape.push_back(len);shapes(rem-abs(len),i);shape.pop_back();
        }
    }
    void setup(string s) {
        profile=s;neigh=0;
        for(int i=0;i<m;i++)for(int j=profile[i]-'0';j<3;j++)need[neigh++]=i;
    }
};
int main(int argc,char**argv){
    Solver s;
    if(argc!=4)return 2;
    s.shard=stoi(argv[1]);s.mod=stoi(argv[2]);s.setup(argv[3]);
    s.shapes(15-s.neigh,2);
    cerr<<s.profile<<" "<<words<<" "<<nodes<<" "<<found<<" "<<added<<" "<<late<<" "<<dead<<"\n";
}
