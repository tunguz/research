// Build from C++17. Classically dead partitions in the one-copy-direction problem.
#include <algorithm>
#include <cstdint>
#include <vector>
#include <string>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
using namespace std;
using U=uint32_t;
inline int wt(U x){return __builtin_popcount(x);}
inline U one(U x){return x&-x;}
uint64_t nodes=0,dead=0,cases=0,words=0;
struct Solver {
    static constexpr int m=5,n=8;
    int minimum=2,shard=0,mod=1;
    string word;
    bool lift=false;
    U try_repeat; // Bob positions outside the marked cycle
    vector<int> shape; // cycle sizes on Alice (>0), path sizes (<0)
    U adj[19]{};
    U sets[17][730]{};
    U chosen[17]{};
    void build() {
        int j=0,h=0;
        try_repeat=0;
        for(int len:shape){
            int l=abs(len);
            for(int i=0;i<l;i++){
                int e=h+(len<0?i+1:(i+1)%l);
                adj[j++]=(1u<<(h+i))|(1u<<e);
            }
            if(h) try_repeat|=((1u<<(l+(len<0)))-1)<<h;
            h+=l+(len<0);
        }
        if(h>31)throw range_error("too many slots");
    }
    void emit(int depth,U dup){
        ++dead;
        for(int l:shape)cout<<l<<',';
        cout<<' '<<word<<' '<<dup;
        for(int i=0;i<depth;i++)cout<<' '<<chosen[i];
        cout<<'\n';
    }
    U ends[32]{};
    // Prioritize words avoiding the repeated Bob position. The marked
    // bit may appear in several triples. All other bits occur at most once.
    // 'taken' marks Alice positions hitting a private slot already used.
    void search(int d,int k,U dup,int nd,U taken=0) {
        ++nodes;
        if(!k){emit(d,dup);return;}
        if(d>=n)return;
        if(nd<minimum && n-d==minimum-nd){
            for(int i=0;i<k;i++)if(!(sets[d][i]&dup))return;
        }
        U* src=sets[d], *dst=sets[d+1];
        U pivot=src[0];
        for(int i=1;i<k;i++) {
            U q=src[i];
            if((q&dup)<(pivot&dup) || ((q&dup)==(pivot&dup)&&wt(q)<wt(pivot))) pivot=q;
            if(!(pivot&dup)&&wt(pivot)==3)break;
        }

        for(U t=pivot;t;t=(t-1)&pivot){
            if(wt(t)<3 || (minimum==3 && !lift && wt(t)!=3))continue;
            if((t&dup)&&wt(t)!=3)continue;
            U next=taken;
            if(t&dup){
                U p=t^dup, e=ends[__builtin_ctz(p)], f=ends[__builtin_ctz(p&(p-1))];
                if((e&f)||((e|f)&taken))continue;
                next|=e|f;
            }else if(nd<minimum && n-d<=minimum-nd)continue;
            U keep=~t|dup;
            int j=0;
            for(int i=0;i<k;i++) {
                U q=src[i];
                if((q&t)==t)continue;
                q&=keep;
                if(wt(q)<3){j=-1;break;}
                dst[j++]=q;
            }
            if(j<0)continue;
            chosen[d]=t;search(d+1,j,dup,nd+!!(t&dup),next);
        }
    }
    void run() {
        if((words++)%mod!=shard)return;
        for(auto& v:ends)v=0;
        for(int i=0;i<15;i++)for(U p=adj[i];p;p&=p-1)ends[__builtin_ctz(p)]|=1u<<i;
        int count=1;
        U *src=sets[0];src[0]=0;
        for(int j=0;j<m;j++){
            U opt[3]{};
            int k=0;
            for(int i=0;i<int(word.size());i++){
                if(word[i]=='0'+j)opt[k++]=adj[i];
            }
            if(k!=3)throw range_error("wrong input");
            for(int i=0;i<count;i++)for(int h=2;h>=0;--h)
                src[i+h*count]=src[i]|opt[h];
            count*=3;
        }
        sort(src,src+count,[](U a,U b){return wt(a)!=wt(b)?wt(a)<wt(b):a<b;});
        count=unique(src,src+count)-src;
        {
            for(U z=try_repeat;z;z&=z-1) {
                ++cases;search(0,count,one(z),0);
            }
        }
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
                if(pos>1&&shape[pos-1]==len&&w<prev)return;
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
    void shapes(int rem,int start,int need){
        if(!rem){
            if(need>0)return;
            if(minimum==3 && need!=0)return;
            build();
            string left,p;
            for(int i=0;i<m;i++){left+=char(3);p+=char('0'+i);}
            vector<string> perms;
            do {
                perms.push_back(p);
            }while(next_permutation(p.begin(),p.end()));
            color(0,left,perms,"");return;
        }
        for(int i=start;i<=rem*2+1;i++){
            int len=(i&1)?i/2:-i/2;
            if(len>0&&len<3)continue;
            shape.push_back(len);shapes(rem-abs(len),i,need-(len>0&&len%3==2));shape.pop_back();
        }
    }
    void start(int need) {
        for(int l=5;l<=3*m;l+=3){
            shape={l};
            shapes(3*m-l,2,need-1);
        }
        cerr<<m<<"x"<<n<<" min="<<minimum<<" "<<words<<" words "<<cases<<" candidates "<<nodes<<" nodes "<<dead<<" dead\n";
    }
};
int main(int argc,char**argv) {
    if(argc==2 && string(argv[1])=="lift"){
        Solver s;
        s.minimum=3;s.lift=true;
        string parts;
        U dup;
        while(cin>>parts>>s.word>>dup) {
            s.shape.clear();
            replace(parts.begin(),parts.end(),',',' ');
            istringstream in(parts);
            int x;
            while(in>>x)s.shape.push_back(x);
            s.build();
            if(!(s.try_repeat&dup))throw range_error("invalid repeated position");
            s.try_repeat=dup;
            s.run();
        }
        return 0;
    }
    if(argc!=4)return 2;
    Solver s;
    s.shard=stoi(argv[1]);s.mod=stoi(argv[2]);s.minimum=stoi(argv[3]);
    if(s.minimum!=2 && s.minimum!=3)return 2;
    s.start(4-s.minimum);
}
