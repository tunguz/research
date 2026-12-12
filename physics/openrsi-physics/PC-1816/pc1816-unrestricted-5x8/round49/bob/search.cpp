// Two possible high-degree columns, all Alice rows have degree at most two.
// Each padded Alice row is an edge of the simple graph on Bob columns.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using Count=uint64_t;
inline int wt(U x){return __builtin_popcount(x);}
inline U low(U x){return x&-x;}
struct Solver {
    Count graphs=0,processed=0,nodes=0,leaves=0;
    int shard=0,mod=1,high=2;
    // k=0 circle, 1 leaf-leaf, 2 x-leaf, 3 y-leaf, 4 xx, 5 xy, 6 yy.
    struct Part{int n,k;};
    vector<Part> shape;
    string word;
    U pos[15]{},a[15]{},sets[10][243]{},chosen[9]{};
    static constexpr int m=5;
    bool lift=false;
    U cycA=0,cycB=0,cycles=0;
    vector<U> opts[1<<15];
    int stamp[1<<15]{},current=0;
    U label[5]{};
    // For each path or cycle, subgraphs induced on a fixed set of Alice slots
    // and an arbitrary set of Bob columns. Every remaining run is 0 mod 3.
    struct Piece {
        U A=0,B=0;
    };
    vector<Piece> pieces;
    void build(){
        int j=0,c=high;
        ++current;
        pieces.clear();cycles=0;cycA=cycB=0;
        for(auto p:shape){
            int l=p.n,k=p.k;
            Piece t;
            int u= k<=1?c++:k==3||k==6?1:0;
            int b=u;
            for(int i=0;i<l;i++){
                int v=i+1<l?c++:k==0?b:k<=3?c++:k==4?0:1;
                t.A|=1u<<j;
                t.B|=(1u<<u)|(1u<<v);
                pos[j++]=(1u<<u)|(1u<<v);u=v;
            }
            t.B&=~((1u<<high)-1);
            if(!k&&l%3==2){++cycles;cycA|=t.A;cycB|=t.B;}
            else pieces.push_back(t);
        }
        if(c>21||j!=15)throw range_error("wrong shape");
    }
    bool runs(U A,U B){
        while(A){
            U f=low(A),g=0;
            while(true){
                U next=g;
                for(U i=f;i;i&=i-1)next|=B&pos[__builtin_ctz(i)];
                if(next==g)break;
                g=next;
                for(U i=A&~f;i;i&=i-1)if(pos[__builtin_ctz(i)]&g)f|=low(i);
            }
            if((wt(f)+wt(g))%3)return false;
            A&=~f;B&=~g;
        }
        return !B;
    }
    vector<U>& possible(U S){
        auto& dest=opts[S];
        if(stamp[S]==current)return dest;
        stamp[S]=current;dest.clear();
        dest.push_back(cycB|3);
        for(auto& t:pieces){
            U W=t.A&S;
            vector<U> pool;
            for(U h=t.B;;h=(h-1)&t.B){
                if((wt(W)+wt(h))%3==0 && runs(W,h))pool.push_back(h);
                if(!h)break;
            }
            if(pool.empty()){dest.clear();break;}
            int n=dest.size();
            dest.resize(n*pool.size());
            for(int j=pool.size()-1;j>=0;j--)for(int i=0;i<n;i++)dest[n*j+i]=dest[i]|pool[j];
        }
        return dest;
    }
    // In the one-cycle case each candidate witness must contain the entire
    // exceptional cycle and both high columns. No chosen Bob group can
    // straddle the witness and its complement.
    U inside=0;
    bool cover(int depth,int count){
        ++nodes;
        if(!count){
            ++leaves;
            for(U v:a)cout<<v<<' ';
            if(lift){
                cout<<':';
                for(int i=0;i<depth;i++)cout<<' '<<chosen[i];
            }
            cout<<'\n';
            return true;
        }
        if(depth>=7)return false; // At most 21 incident columns.
        U *src=sets[depth],*dst=sets[depth+1],p=src[0];
        for(int i=1;i<count&&wt(p)>3;i++)if(wt(src[i])<wt(p))p=src[i];
        bool got=false;
        for(U u=p;u;u&=u-1)for(U v=u&(u-1);v;v&=v-1)
          for(U w=v&(v-1);w;w&=w-1){
            U base=low(u)|low(v)|low(w);
            if(inside && (base&inside) && (base&~inside))continue;
            U free=lift?w&(w-1):0;
            for(U extra=free;;extra=(extra-1)&free){
                U t=base|extra;
                int j=0;
                for(int i=0;i<count;i++){
                    U q=src[i];
                    if((t&~q)==0)continue;
                    q&=~t;
                    if(wt(q)<3){j=-1;break;}
                    dst[j++]=q;
                }
                if(j>=0){
                    chosen[depth]=t;
                    if(cover(depth+1,j)){
                        if(!lift)return true;
                        got=true;
                    }
                }
                if(!extra)break;
            }
        }
        return got;
    }
    void solve(){
        ++processed;
        U used=0;
        for(int i=0;i<15;i++){
            if(wt(a[i])!=2)throw range_error("unpadded edge");
            used|=a[i];
        }
        if(wt(used)>21)throw range_error("too many columns");
        U* s=sets[0];s[0]=0;
        for(int j=0,c=1;j<5;j++,c*=3){
            for(int i=0;i<c;i++)for(int z=2;z>=0;--z)s[i+z*c]=s[i]|a[3*j+z];
        }
        // Bucket in order of cardinality.
        int b[12]{};
        for(int i=0;i<243;i++)b[wt(s[i])+1]++;
        for(int i=1;i<11;i++)b[i]+=b[i-1];
        U copy[243];
        for(int i=0;i<243;i++)copy[b[wt(s[i])]++]=s[i];
        std::copy(copy,copy+243,s);
        if(inside==0){cover(0,243);return;}
        U required=0;int m=0,other[5];
        for(int i=0;i<5;i++){
            if(label[i]&cycA)required|=label[i];
            else other[m++]=i;
        }
        U seen[2048];int n=0;
        for(int z=0;z<1<<m;z++){
            U mask=required;
            for(int i=0;i<m;i++)if(z>>i&1)mask|=label[other[i]];
            for(U v:possible(mask)){
                if(find(seen,seen+n,v)!=seen+n)continue;
                if(n>=2048)throw range_error("too many witnesses");
                seen[n++]=inside=v;
                if(cover(0,243))return;
            }
        }
    }
    void run(){
        ++graphs;
        int size[5]={};
        fill(label,label+5,0);
        for(int i=0;i<15;i++){
            int j=word[i]-'0';label[j]|=1u<<i;
            a[3*j+size[j]++]=pos[i];
        }
        // All three positions cannot have a common neighbour in our selection.
        for(int i=0;i<15;i+=3)if(a[i]&a[i+1]&a[i+2])return;
        inside=high==2&&cycles==1;
        solve();
    }
    static string canonical(string w,int k){
        if(k==1||k==4||k==6)return min(w,string(w.rbegin(),w.rend()));
        if(k)return w;
        string best=w;
        for(int i=0;i<2;i++,reverse(w.begin(),w.end()))
            for(int j=0;j<(int)w.size();j++)best=min(best,w.substr(j)+w.substr(0,j));
        return best;
    }
    void color(int step,string left,vector<string> perms,string prev){
        if(step==(int)shape.size()){run();return;}
        int k=shape[step].k,l=shape[step].n;
        set<string> seen;
        auto rec=[&](auto& self,string w)->void{
            if((int)w.size()==l){
                if(w!=canonical(w,k)||seen.count(w))return;
                if(step&&shape[step-1].n==l&&shape[step-1].k==k&&w<prev)return;
                vector<string> next;
                for(auto &p:perms){
                    string v=w;
                    for(char&c:v)c=p[c-'0'];
                    v=canonical(v,k);
                    seen.insert(v);
                    if(v==w)next.push_back(p);
                }
                word+=w;color(step+1,left,next,w);word.resize(word.size()-w.size());
                return;
            }
            for(int j=0;j<m;j++)if(left[j]){
                if(k==0&&w.size()&&'0'+j<w[0])continue;
                --left[j];self(self,w+char('0'+j));++left[j];
            }
        };
        rec(rec,"");
    }
    vector<string> perms;
    void shapes(int rem,int start,int x,int y,bool shared,int need){
        if(!rem){
            if(need>0||(high>=1&&x<3)||(high==2&&y<3))return;
            // Swap x and y if the relabelled collection comes first.
            if(high==2){
                vector<int> src,dst;
                int flip[7]={0,1,3,2,6,5,4};
                for(auto p:shape){src.push_back(7*p.n+p.k);dst.push_back(7*p.n+flip[p.k]);}
                sort(dst.begin(),dst.end());
                if(src>dst)return;
            }
            static int sh=0;if((sh++)%mod!=shard)return;
            build();
            color(0,string(5,3),perms,"");
            return;
        }
        if(rem<5*need)return;
        for(int i=start;i<7*(rem+1);i++){
            int n=i/7,k=i%7;
            if(high==0&&k>1)continue;
            if(high==1&&k!=0&&k!=1&&k!=2&&k!=4)continue;
            if((k==0||k==4||k==6)&&n<3)continue;
            if(k==5&&n==1&&shared)continue;
            int dx=(k==4?2:k==2||k==5),dy=(k==6?2:k==3||k==5);
            shape.push_back({n,k});
            shapes(rem-n,i,x+dx,y+dy,shared||(k==5&&n==1),need-(k==0&&n%3==2));
            shape.pop_back();
        }
    }
    void generate(){
        string p="01234";do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
        shapes(15,7,0,0,false,3-high);
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    static Solver s;
    if(argc==2&&string(argv[1])=="lift"){
        s.lift=true;
        while(cin>>s.a[0]){
            for(int i=1;i<15;i++)cin>>s.a[i];
            s.solve();
        }
    }else{
        if(argc!=4)return 2;
        s.shard=stoi(argv[1]);s.mod=stoi(argv[2]);s.high=stoi(argv[3]);s.generate();
    }
    cerr<<s.graphs<<' '<<s.processed<<' '<<s.nodes<<' '<<s.leaves<<'\n';
}
