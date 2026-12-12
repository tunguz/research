// Exhaustive ordinary triple covers for a shared Bob direction on four by n.
#include <algorithm>
#include <array>
#include <stdexcept>
#include <cstring>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using U=unsigned;
using Words=__uint128_t;
using u64=unsigned long long;
static const int A=12,N=81;
static const Words all=(Words(1)<<N)-1;
static int pop(Words z){return __builtin_popcountll(z)+__builtin_popcountll(z>>64);}
static int wt(U z){return __builtin_popcount(z);}
static U low(U z){return z&-z;}
static int idx(U z){return __builtin_ctz(z);}
static constexpr U full=(1<<A)-1;
using Map=array<U,1<<A>;
using Pair=pair<U,U>;
Words hit[1<<A];
U word[N];
struct Ord {
    U slot[3],once,twice;
    Words kill;
    int cost;
};
vector<Ord> ordinary;
vector<int> byword[N];
vector<Pair> pairs;
vector<Map> group;
U X;
void init(){
    U sizes[4]={};
    for(int i=0;i<4;i++)sizes[i]=wt(X&(7u<<(3*i)));
    group.clear();pairs.clear();ordinary.clear();
    for(int i=0;i<N;i++){
        word[i]=0;
        for(int j=0,t=i;j<4;j++,t/=3)word[i]|=1u<<(3*j+t%3);
        byword[i].clear();
    }
    for(U p=0;p<=full;p++){
        hit[p]=0;
        for(int i=0;i<N;i++)if(word[i]&p)hit[p]|=Words(1)<<i;
    }
    // Permutations of inputs and answers preserving X.
    array<int,4> pi={0,1,2,3};
    do{
        bool ok=true;
        for(int i=0;i<4;i++)if(sizes[i]!=sizes[pi[i]])ok=false;
        if(!ok)continue;
        U v[A];
        auto rec=[&](auto &self,int i)->void{
            if(i==4){
                group.emplace_back(); auto &g=group.back();
                g[0]=0;for(U p=1;p<=full;p++)g[p]=g[p-low(p)]|v[idx(p)];
                return;
            }
            array<int,3> pj={0,1,2};
            do{
                bool same=true;
                for(int j=0;j<3;j++){
                    v[3*i+j]=1u<<(3*pi[i]+pj[j]);
                    if(bool(X&(1u<<(3*i+j)))!=bool(X&v[3*i+j]))same=false;
                }
                if(same)self(self,i+1);
            }while(next_permutation(pj.begin(),pj.end()));
        };
        rec(rec,0);
    }while(next_permutation(pi.begin(),pi.end()));
    vector<U> slots;
    for(U p=1;p<=full;p++)if(wt(p)<=2&&wt(X&p)<=1)slots.push_back(p);
    for(U a:slots)for(U b:slots)if(a<b || (a==b&&wt(a)==1)){
        if(!((a&b))&&(hit[a]&hit[b]&hit[X]))pairs.emplace_back(a,b);
        for(U c:slots)if((b<c || (b==c&&wt(b)==1))&&!(a&b&c)){
            Words k=hit[a]&hit[b]&hit[c];
            // An x-free triple is selected with an answer nonorthogonal to x.
            // If all words avoiding X are hit, x must itself be available.
            if((k|hit[X])==all)k&=hit[X];
            if(!k)continue;
            U once=a|b|c,twice=(a&b)|(b&c)|(a&c);
            if(twice&X)continue;
            ordinary.push_back({{a,b,c},once,twice,k,wt(once)+wt(twice)});
        }
    }
    sort(ordinary.begin(),ordinary.end(),[](const Ord &a,const Ord&b){return pop(a.kill)*b.cost>pop(b.kill)*a.cost;});
    int mx[7]={};
    for(int i=0;i<int(ordinary.size());i++){
        auto &t=ordinary[i]; mx[t.cost]=max(mx[t.cost],pop(t.kill));
        for(int j=0;j<N;j++)if(t.kill&(Words(1)<<j))byword[j].push_back(i);
    }
    for(int i=3;i<=6;i++)if(2*mx[i]>9*i)throw logic_error("cost bound");
}
u64 seen,nodes,leaves;
vector<Pair> pset;
vector<int> oset;
int tag(U a,U b){return int(min(a,b)*4096+max(a,b));}
U block[1<<A]={};
// used and fulluse mark Alice positions with at least one and two hits.
// block forbids repeating a two-element Bob neighbourhood.
void cover(int t,Words left,U used,U fulluse){
    if(!left){
        if(oset.size()<2)throw logic_error("missing ordinary groups");
        leaves++;
        cout<<"X "<<X<<" t "<<t;
        for(auto p:pset)cout<<" "<<p.first<<","<<p.second;
        cout<<" ord";
        for(auto i:oset){auto &v=ordinary[i];cout<<" "<<v.slot[0]<<","<<v.slot[1]<<","<<v.slot[2];}
        cout<<endl;
        return;
    }
    int cap=24-wt(used)-wt(fulluse),target=pop(left);
    if(cap<3||2*target>9*cap)return;
    nodes++;
    U free=full^fulluse;
    int score=100,point=-1;
    for(int i=0;i<N;i++)if((left>>i)&1){
        int k=wt(word[i]&free)+wt(word[i]&~used);
        if(k<score){score=k;point=i;}
    }
    if(score<3)return;
    for(int j:byword[point]){
        auto &v=ordinary[j];
        if((v.once&fulluse)||(v.twice&used))continue;
        if(block[v.slot[0]]||block[v.slot[1]]||block[v.slot[2]])continue;
        if(2*pop(left&~v.kill)>9*(cap-v.cost))continue;
        oset.push_back(j);
        for(U p:v.slot)if(wt(p)==2)block[p]++;
        cover(t,left&~v.kill,used|v.once,fulluse|(used&v.once)|v.twice);
        for(U p:v.slot)if(wt(p)==2)block[p]--;
        oset.pop_back();
    }
}
void place(int ix,U taken,Words left){
    int t=pset.size();
    if(t>=1){
        seen++;
        cover(t,left,X|taken,X&taken);
    }
    if(t==6)return;
    for(int j=ix;j<int(pairs.size());j++){
        auto p=pairs[j];
        U a=p.first,b=p.second;
        if((a|b)&taken)continue;
        pset.push_back(p);
        bool keep=true;
        // Canonical unordered collection.
        for(auto &g:group){
            int q[6];
            for(int i=0;i<=t;i++)q[i]=tag(g[pset[i].first],g[pset[i].second]);
            sort(q,q+t+1);
            for(int i=0;i<=t;i++){
                int r=tag(pset[i].first,pset[i].second);
                if(q[i]!=r){if(q[i]<r)keep=false;break;}
            }
            if(!keep)break;
        }
        if(keep){
            if(wt(a)==2)block[a]++;
            if(wt(b)==2)block[b]++;
            place(j+1,taken|a|b,left&~(hit[a]&hit[b]&hit[X]));
            if(wt(a)==2)block[a]--;
            if(wt(b)==2)block[b]--;
        }
        pset.pop_back();
    }
}
int main(int argc,char**argv){
    for(int k=1;k<argc;k++){
        X=stoi(argv[k]);init();
        seen=nodes=leaves=0;
        place(0,0,all);
        cerr<<X<<" "<<seen<<" "<<nodes<<" "<<leaves<<endl;
    }
}
