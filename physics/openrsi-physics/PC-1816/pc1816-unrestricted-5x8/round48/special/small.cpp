// Alice has exactly two occurrences of x, both on true triples.
#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <stdexcept>
#include <cstdint>
using namespace std;
using W=uint64_t;
using U=unsigned;
int wt(W x){return __builtin_popcountll(x);}
U low(U x){return x&-x;}
constexpr U P=30,F=2047;
constexpr W without=(W(1)<<36)-1, all=(W(1)<<45)-1;
struct Triple{U a,b,c,once,twice;W kill;int cost;};
vector<Triple> choices;
vector<int> list[45];
U word[45];W hit[2048];
vector<int> chosen;
U used[2048]={};
uint64_t seen[12]={};
int maxes[7]={};
bool valid(U a,U b){return a!=b||wt(a)==1;}
vector<array<U,2048>> perms;
bool canonical(Triple v){
    array<U,3> w={v.a,v.b,v.c};
    for(auto &g:perms){
        array<U,3> u={g[v.a],g[v.b],g[v.c]};
        sort(u.begin(),u.end());
        if(u<w)return false;
    }
    return true;
}
void init(){
    // Stabilizer of the first x-word, whose other labels have bits 32 and 256.
    array<U,4> p={2,4,8,16};
    do{
        if((p[0]|p[1])!=6&&(p[0]|p[1])!=24)continue;
        array<U,6> q={32,64,128,256,512,1024};
        do{
            if((q[0]|q[1]|q[2])!=224&&(q[0]|q[1]|q[2])!=1792)continue;
            if((q[0]|q[3])!=288)continue;
            perms.emplace_back();auto &g=perms.back();
            g[1]=1;
            for(int i=0;i<4;i++)g[2<<i]=p[i];
            for(int i=0;i<6;i++)g[32<<i]=q[i];
            for(int i=1;i<=F;i++)if(wt(i)==2)g[i]=g[low(i)]|g[i-low(i)];
        }while(next_permutation(q.begin(),q.end()));
    }while(next_permutation(p.begin(),p.end()));
    if(perms.size()!=64)throw logic_error("root symmetry");
    int n=0;
    for(U p:{2,4})for(U q:{8,16})for(U a:{32,64,128})for(U b:{256,512,1024})word[n++]=p|q|a|b;
    for(U a:{32,64,128})for(U b:{256,512,1024})word[n++]=1|a|b;
    // Each Bob slot hits at most two Alice directions, at most one private.
    vector<U> slots;
    for(U p=1;p<=F;p++)if(wt(p)<=2&&wt(p&P)<=1){
        for(int i=0;i<n;i++)if(word[i]&p)hit[p]|=W(1)<<i;
        slots.push_back(p);
    }
    for(U a:slots)for(U b:slots)if(a<=b&&valid(a,b))for(U c:slots)if(b<=c&&valid(b,c)&&!(a&b&c)){
        W kill=hit[a]&hit[b]&hit[c];
        if(!kill)continue;
        U once=(a|b|c)&~1u,twice=((a&b)|(a&c)|(b&c));
        int cost=wt(once)+wt(twice&~1u);
        if(wt(kill&without)>3*cost)throw logic_error("cost bound");
        choices.push_back({a,b,c,once,twice,kill,cost});
        maxes[cost]=max(maxes[cost],wt(kill&without));
    }
    sort(choices.begin(),choices.end(),[](auto &u,auto &v){return wt(u.kill)*v.cost>wt(v.kill)*u.cost;});
    for(int j=0;j<int(choices.size());j++)for(int i=0;i<n;i++)if(choices[j].kill>>i&1)list[i].push_back(j);
    cout<<choices.size();
    for(int x:maxes)cout<<" "<<x;
    cout<<"\n";
}
// once and twice record used incidences of every ordinary Alice ray.
// The low bit of the twice mask marks the unique group with two x hits.
void search(W left,U once,U twice){
    int d=chosen.size();seen[d]++;
    if(!left)throw logic_error("unexpected cover");
    int cap=20-wt(once)-wt(twice&~1u);
    if(cap<1||wt(left&without)>cap*3)return;
    int i=-1,score=100;
    for(int k=0;k<45;k++)if(left>>k&1){
        int f=wt(word[k]&~once)+wt(word[k]&~twice);
        if(f<3)return;
        if(f<score)i=k,score=f;
    }
    if(!d&&i!=36)throw logic_error("root word");
    for(int j:list[i]){
        auto &v=choices[j];
        if(!d&&!canonical(v))continue;
        if((v.once&twice)||(v.twice&(once|twice)))continue;
        if(used[v.a]||used[v.b]||used[v.c])continue;
        W rem=left&~v.kill;
        if(wt(rem&without)>3*(cap-v.cost))continue;
        if(wt(v.a)==2)used[v.a]=1;
        if(wt(v.b)==2)used[v.b]=1;
        if(wt(v.c)==2)used[v.c]=1;
        chosen.push_back(j);
        search(rem,once|v.once,twice|(once&v.once)|v.twice);
        chosen.pop_back();
        used[v.a]=used[v.b]=used[v.c]=0;
    }
}
int main(){
    init();search(all,0,0);
    for(int i=0;i<12;i++)cout<<seen[i]<<" ";
    cout<<"\n";
}
