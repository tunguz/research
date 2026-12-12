// Build from C++17. Classically dead partitions in the one-copy-direction problem.
#include <algorithm>
#include <cstdint>
#include <vector>
#include <string>
#include <iostream>
#include <set>
#include <stdexcept>
using namespace std;
using U=uint32_t;
inline int wt(U x){return __builtin_popcount(x);}
inline U one(U x){return x&-x;}
uint64_t nodes=0,dead=0,cases=0,words=0;
struct Solver {
    int m,n,r; // r positive = one ray occurs in r Alice inputs, r zero = Bob ray
    string word;
    U try_repeat; // if no Alice duplicate, possible Bob directions
    vector<int> shape; // cycle sizes on Alice (>0), path sizes (<0)
    U adj[19]{};
    U sets[17][730]{};
    U chosen[17]{};
    // Positions on each path include a Bob leaf at either end.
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
    // d inputs chosen, k remaining words, dup the reusable Bob bit
    // (or zero), nd the number of uses of that bit.
    void search(int d,int k,U dup, int nd) {
        ++nodes;
        if(!k){emit(d,dup);return;}
        if(d>=n)return;
        U* src=sets[d], *dst=sets[d+1];
        U pivot=src[0];
        for(int i=1;i<k;i++) {
            U q=src[i];
            if((q&dup)<(pivot&dup) || ((q&dup)==(pivot&dup)&&wt(q)<wt(pivot))) pivot=q;
            if(!(pivot&dup)&&wt(pivot)==3)break;
        }
        if(nd<2 && !r && n-d<=2-nd) pivot=(pivot&dup)?pivot:0;
        for(U a=pivot;a;a&=a-1)
        for(U b=a&(a-1);b;b&=b-1)
        for(U c=b&(b-1);c;c&=c-1) {
            U t=one(a)|one(b)|one(c);
            if(nd<2 && !r && n-d<=2-nd && !(t&dup))continue;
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
            chosen[d]=t;search(d+1,j,dup,nd+!!(t&dup));
        }
    }
    void run() {
        ++words;
        int count=1;
        U *src=sets[0];src[0]=0;
        for(int j=0;j<m;j++){
            U opt[3]{};
            int k=0;
            for(int i=0;i<int(word.size());i++){
                if(word[i]=='0'+j || (j<r&&word[i]=='x'))opt[k++]=adj[i];
            }
            if(k!=3)throw range_error("wrong input");
            for(int i=0;i<count;i++)for(int h=2;h>=0;--h)
                src[i+h*count]=src[i]|opt[h];
            count*=3;
        }
        sort(src,src+count,[](U a,U b){return wt(a)!=wt(b)?wt(a)<wt(b):a<b;});
        count=unique(src,src+count)-src;
        if(r){
            ++cases;search(0,count,0,0);
        }else{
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
                    for(char&c:v)if(c!='x')c=p[c-'0'];
                    v=canonical(v,cycle);
                    seen.insert(v);
                    if(v==w)next.push_back(p);
                }
                word+=w;
                color(pos+1,left,next,w);
                word.resize(word.size()-w.size());return;
            }
            for(int j=(pos==0?r:0);j<=m;j++)if(left[j] && (j!=m||pos)){
                --left[j];self(self,w+char(j==m?'x':'0'+j));++left[j];
            }
        };
        rec(rec,"");
    }
    // Partition the remaining Alice positions. Each unit of need
    // requires an additional exceptional cycle.
    void shapes(int rem,int start,int need){
        if(!rem){
            if(need>0)return;
            build();
            string left,p;
            for(int i=0;i<m;i++){left+=char(i<r?2:3);p+=char('0'+i);}
            left+=char(!!r);
            vector<string> perms;
            do {
                if(r && !all_of(p.begin(),p.begin()+r,[&](char c){return c<'0'+r;}))continue;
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
        // A marked long cycle survives selection of the common ray.
        for(int l=5;l<=3*(m-r);l+=3){
            shape={l};
            shapes(3*m-r+!!r-l,2,need-1);
        }
        cerr<<m<<"x"<<n<<" r="<<r<<" "<<words<<" words "<<cases<<" candidates "<<nodes<<" nodes "<<dead<<" dead\n";
    }
};
int main(int argc,char**argv) {
    if(argc!=2)return 2;
    Solver s;
    s.m=4;s.n=11;s.r=stoi(argv[1]);
    if(s.r!=2 && s.r!=0)return 2;
    s.start(s.r?2:1);
}
