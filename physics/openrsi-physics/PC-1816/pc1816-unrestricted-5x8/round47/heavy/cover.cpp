// Classical obstructions on five triples with one high-degree vertex.
// Each B slot is specified by the bit-mask of its A neighbours.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <stdexcept>
using namespace std;
using U = unsigned;
static inline int size_of(U s){return __builtin_popcount(s);}
static inline int position(U s){return __builtin_ctz(s);}
struct Cover {
    U missed[13][729]{}, columns[32]{}, group[12]{}, lone=0, hub=0, hubcol=0;
    int m,n,cycle;
    string word;
    uint64_t tested=0,nodes=0,leaves=0;
    void visit(int count,int depth, bool twice) {
        ++nodes;
        if(!count) {
            ++leaves;
            cout<<word;
            for(int j=0;j<depth;j++)
                for(U a=group[j];a;a&=a-1) cout<<' '<<columns[position(a)]<<(a&(a-1)?"":" 0");
            cout<<'\n';
            return;
        }
        if(depth==n)return;
        U *src=missed[depth], *dst=missed[depth+1];
        U pivot=src[0];
        for(int j=1;j<count&&size_of(pivot)>3;++j)
            if(size_of(src[j])<size_of(pivot)) pivot=src[j];
        if(lone && (pivot&lone)) {
            // All hub-only columns are interchangeable. Only one input
            // may have two columns adjacent to this same A slot.
            U spare=pivot&lone, ordinary=pivot&~lone;
            U one=ordinary| (spare&-spare);
            pivot=one;
            if(!twice) {
                U left=spare&~one;
                if(left)pivot|=left&-left;
            }
        }
        for(U a=pivot;a;a&=a-1)
        for(U b=a&(a-1);b;b&=b-1)
        for(U c=b&(b-1);c;c&=c-1) {
            U t=(a&-a)|(b&-b)|(c&-c);
            if((t&lone)&&!(t&lone&-(pivot&lone)))continue;
            consider(t,depth,count,twice,src,dst);
            // Larger B inputs can use only slots outside the marked cycles.
            if(t&((1u<<cycle)-1))continue;
            U rem=c&(c-1);
            for(U z=rem;z;z=(z-1)&rem) {
                U s=t|z;
                if(size_of(s&lone)>1)continue;
                if((s&lone)&&!(s&lone&-(pivot&lone))) continue;
                consider(s,depth,count,twice,src,dst);
            }
        }
    }
    void consider(U t,int depth,int count,bool twice,U *src,U *dst) {
            bool more=size_of(t&~hubcol)==1;
            if(!(t&~hubcol) || (more && twice))return;
            int k=0;
            for(int j=0;j<count;++j) {
                U s=src[j];
                if((s&t)==t)continue;
                U u=s&~t;
                if(size_of(u)<3){k=-1;break;}
                dst[k++]=u;
            }
            if(k<0)return;
            group[depth]=t;
            visit(k,depth+1,twice||more);
    }
    void run(string input,bool alice) {
        istringstream stream(input);
        stream>>word;
        m=word.size()/3;
        if(m!=5||m*3!=int(word.size())) throw runtime_error("bad input");
        ++tested;
        int len=0;U v; hubcol=lone=hub=0;
        while(stream>>v) {
            if(len>=31||v==0||v>=(1u<<(m*3)))throw runtime_error("bad column");
            columns[len++]=v;
        }
        if(alice) {
            hub=1u<<(m*3-1);
            int extra=n+1;
            for(int j=0;j<len;j++) if(columns[j]&hub) {
                hubcol|=1u<<j;
            }
            if(len+extra>32)throw runtime_error("too wide");
            while(extra--) {
                columns[len]=hub;lone|=1u<<len;hubcol|=1u<<len;len++;
            }
        } else {
            int high=0;
            for(int j=0;j<len;j++)if(size_of(columns[j])>2){
                ++high;
            }
            if(high!=1)throw runtime_error("missing hub");
        }
        U adj[18]{};
        for(int j=0;j<len;j++)
            for(U t=columns[j];t;t&=t-1)adj[position(t)]|=1u<<j;
        U *f=missed[0];f[0]=0;int count=1;
        for(int j=0;j<m;j++) {
            U e[3];int i=0;
            for(int a=0;a<3*m;a++)if(word[a]=='0'+j) {
                if(i==3)throw runtime_error("long group");
                e[i++]=adj[a];
            }
            if(i!=3) throw runtime_error("short group");
            for(int k=0;k<count;k++)for(int x=2;x>=0;x--) f[k+x*count]=f[k]|e[x];
            count*=3;
        }
        sort(f,f+count,[](U a,U b){return size_of(a)==size_of(b)?a<b:size_of(a)<size_of(b);});
        count=int(unique(f,f+count)-f);
        visit(count,0,false);
    }
};
int main(int argc,char** argv) {
    if(argc!=4)return 2;
    string line,side=argv[1];
    Cover solver;
    solver.n=stoi(argv[2]);solver.cycle=stoi(argv[3]);
    if(solver.n>8 || solver.n<1 || (side!="A"&&side!="B"))return 2;
    while(getline(cin,line))solver.run(line,side=="A");
    cerr<<solver.tested<<' '<<solver.nodes<<' '<<solver.leaves<<'\n';
}
