// Enumerate whole Bob groups, covering all 81 Alice words.
// X,Y are reusable placeholders for slots only hit by an Alice hub.
// W denotes the unique possible common perpendicular to the hubs.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <stdexcept>
using namespace std;
using U=uint32_t;
static inline int wt(U z){return __builtin_popcount(z);}
static inline int pos(U z){return __builtin_ctz(z);}
struct Solver{
    static constexpr U X=1u<<25,Y=X<<1,W=Y<<1,priv=X|Y|W;
    U sets[19][81]{},cols[32]{},group[18]{},hit[12]{};
    U sg[19]{},paircovered[19][12]{},pairmiss[19][12]{};
    int ah;
    string word;
    uint64_t cases=0,nodes=0,leaves=0;
    void emit(int d){
        ++leaves;cout<<word;
        for(int i=0;i<d;i++){
            U g=group[i];
            for(U z=g;z;z&=z-1)cout<<' '<<cols[pos(z)];
            if(wt(g)==2)cout<<' '<<cols[pos(g&(X|Y))];
            cout<<" 0";
        }
        cout<<'\n';
    }
    void visit(int d,int k){
        ++nodes;
        if(!k){emit(d);return;}
        if(d>=17)throw range_error("depth");
        U *src=sets[d],*dst=sets[d+1];
        U pivot=src[0];
        for(int i=1;i<k;i++){
            U z=src[i];
            if(!(z&priv)&&(pivot&priv))pivot=z;
            else if(bool(z&priv)==bool(pivot&priv)&&wt(z)<wt(pivot))pivot=z;
            if(!(pivot&priv)&&wt(pivot)==3)break;
        }
        // Private singleton masks compress many columns. A two-bit group
        // may represent a full input exactly when X or Y could be doubled.
        for(U t=pivot;t;t=(t-1)&pivot){
            if(wt(t)<3&&(wt(t)<2||!(t&(X|Y))))continue;
            // A residual singleton forces a unique direction.
            U bitmask=0;bool bad=false;
            for(int i=12-ah;i<12;i++){
                U a=t&~hit[i];
                if(!a){bad=true;break;}
                if(wt(a)==1 && !(a&(X|Y)))bitmask|=1u<<i;
            }
            if(bad || (bitmask&sg[d]))continue;
            int n=0;
            for(int i=0;i<k;i++){
                if(!(t&~src[i]))continue;
                U z=src[i]&(~t|X|Y);
                if(wt(z)<3&&(wt(z)<2||!(z&(X|Y)))){bad=true;break;}
                dst[n++]=z;
            }
            if(bad)continue;
            // A pair blocked by any input cannot have a unique
            // jointly positive unmerged column anywhere else.
            for(int i=0;i<12;i++){
                U c=paircovered[d][i],s=pairmiss[d][i];
                U a=t&~hit[i];
                // Check a subset of these implications to save work.
                if(wt(a)<=2||(wt(a&~priv)<=2&&ah)){
                    for(int j=i+1;j<12;j++){
                        U b=a&~hit[j];
                        if(!b)c|=1u<<j;
                        else if(wt(b)==1&&!(b&(X|Y)))s|=1u<<j;
                    }
                }
                if(c&s){bad=true;break;}
                paircovered[d+1][i]=c;pairmiss[d+1][i]=s;
            }
            if(bad)continue;
            sg[d+1]=sg[d]|bitmask;
            group[d]=t;
            visit(d+1,n);
        }
    }
    void run(string line){
        ++cases;
        istringstream in(line);
        in>>word;
        if(word.size()!=12)throw range_error("word");
        fill(hit,hit+12,0);
        U m;int count=0;
        while(in>>m){
            if(count>=25||m>=4096)throw range_error("column");
            cols[count]=m;
            for(U z=m;z;z&=z-1)hit[pos(z)]|=1u<<count;
            count++;
        }
        if(ah){
            hit[11]|=X;
            cols[pos(X)]=2048;
        }
        if(ah==2){
            hit[10]|=Y|W;hit[11]|=W;
            cols[pos(Y)]=1024;cols[pos(W)]=3072;
        }
        // Each word gives one bit set of all hit columns. Group the twelve
        // positions into four inputs using their input labels.
        U *a=sets[0];a[0]=0;
        int k=1;
        for(int j=0;j<4;j++){
            int b=0;
            for(int l=0;l<12;l++)if(word[l]=='0'+j){
                for(int i=0;i<k;i++)a[i+(2-b)*k]=a[i]|hit[l];
                ++b;
            }
            if(b!=3)throw range_error("input");
            k*=b;
        }
        visit(0,k);
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    Solver s;
    s.ah=stoi(argv[1]);
    string line;
    ios::sync_with_stdio(false);cin.tie(nullptr);
    while(getline(cin,line))s.run(line);
    cerr<<s.cases<<' '<<s.nodes<<' '<<s.leaves<<'\n';
}

