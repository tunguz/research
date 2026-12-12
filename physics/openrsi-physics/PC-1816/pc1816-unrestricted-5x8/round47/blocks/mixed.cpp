// Mixed binary and ternary inputs, at most one forbidden cell per question pair.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Row = array<int,3>;
using Perm = array<int,7>;
struct Split {
    vector<Row> rows;
    vector<vector<int>> maps;
    void init(int n,int k,bool allowEmpty,const vector<Perm>& perms){
        // All partitions into k parts up to part order.
        int full=(1<<n)-1;
        for(int a=0;a<=full;a++)
            for(int b=a;b<=full;b++)if(!(a&b)){
                int c=full^a^b;
                if((k==2?c!=0:b>c) || (!allowEmpty && !a))continue;
                rows.push_back({a,b,c});
            }
        for(auto& p:perms){
            vector<int> f;
            for(auto x:rows) {
                Row y{};
                for(int i=0;i<k;i++)
                    for(int j=0;j<n;j++)if(x[i]>>j&1)y[i]|=1<<p[j];
                sort(y.begin(),y.begin()+k);
                auto pos=lower_bound(rows.begin(),rows.end(),y);
                if(pos==rows.end()||*pos!=y)throw runtime_error("bad permutation");
                f.push_back(pos-rows.begin());
            }
            maps.push_back(std::move(f));
        }
    }
};
// m,n exclude the matched pair. a,b count shortened rows and columns.
int m,n,a,b,ids[5],rord[5];
Row source[5];
Split A[4],B[4];
uint64_t countAll=0,hard=0,visits=0;
// Start with one virtual touch at binary targets.
bool light(int i,int once,int twice){
    if(i==m)return true;
    for(int j=0;j<rord[i];j++){
        int t=source[i][j];
        if(!(t&twice)&&light(i+1,once|t,twice|(once&t)))return true;
    }
    return false;
}
using Bits=array<uint64_t,4>;
vector<Bits> killed[7];
// Branch on an as yet uncovered word. Use a different target at every step.
bool search(Bits left,int avail){
    ++visits;
    int s=0;
    while(s<4&&!left[s])s++;
    if(s==4)return true;
    if(!avail)return false;
    uint64_t pick=left[s]&-left[s];
    for(int h=avail;h;h&=h-1){
        int z=__builtin_ctz(h);
        for(auto& row:killed[z])if(row[s]&pick){
            Bits next;
            for(int i=0;i<4;i++)next[i]=left[i]&~row[i];
            if(search(next,avail^(1<<z)))return true;
        }
    }
    return false;
}
bool verify(){
    Bits all{};
    // Only words already touching at least one target enough times reach this step.
    int size=1, hit[243][7]{};
    for(int i=0;i<m;i++)size*=rord[i];
    for(int i=0;i<size;i++){
        all[i/64]|=uint64_t(1)<<(i%64);
        int t=i;
        for(int j=0;j<m;j++) {
            int q=source[j][t%rord[j]];t/=rord[j];
            while(q){hit[i][__builtin_ctz(q)]|=1<<j;q&=q-1;}
        }
    }
    for(int j=0;j<n;j++){
        int k=j<b?2:3;
        auto& opts=killed[j];opts.clear();
        for(auto p:B[k].rows){
            Bits mask{};
            for(int i=0;i<size;i++){
                int v=hit[i][j];
                if((p[0]&v)&&(p[1]&v)&&(k==2||(p[2]&v)))
                    mask[i/64]|=uint64_t(1)<<(i%64);
            }
            if(mask!=Bits{})opts.push_back(mask);
        }
        sort(opts.begin(),opts.end());opts.erase(unique(opts.begin(),opts.end()),opts.end());
    }
    // Remove choices not killing a word whose only possible killer is that input.
    for(int i=0;i<size;i++){
        int can=0,s=i/64; uint64_t pick=uint64_t(1)<<(i%64);
        for(int j=0;j<n;j++)for(auto& row:killed[j])if(row[s]&pick){can|=1<<j;break;}
        if(!can)return false;
        if(!(can&(can-1))){
            auto& v=killed[__builtin_ctz(can)];
            v.erase(remove_if(v.begin(),v.end(),[&](const Bits& t){return !(t[s]&pick);}),v.end());
        }
    }
    return search(all,(1<<n)-1);
}


// Simultaneously test every way to connect the two other matched labels.
// Each remaining Alice word has a set of ordinary targets that can
// still cover it when their distinguished cell is touched.
Split large;
uint64_t covers=0,restores=0,tests=0;
int wordCount, original[243][7],trigger[243];
bool needed[243];

vector<Row> options[7];
int choices[7];
bool hits(const Row& p,int v){return (p[0]&v)&&(p[1]&v)&&(p[2]&v);}
int fullTarget,firstTargets;
// Each source row contributes exactly one forbidden cell to B0.
// Thus a still uncovered word must hit one of the listed forbidden cells.
bool possibleHits(const vector<int>& sets,int chosen,int free){
    int pivot=0,k=m+1;
    for(int s:sets)if(!(s&chosen)){
        int t=s&free,n=__builtin_popcount(t);
        if(!t)return false;
        if(n<k){k=n;pivot=t;if(k==1)break;}
    }
    if(!pivot)return true;
    for(int q=pivot;q;q&=q-1){
        int j=__builtin_ctz(q);
        if(possibleHits(sets,chosen|(1<<j), free&~(63<<(6*(j/6)))))return true;
    }
    return false;
}
bool completion(){
    ++tests;
    bool may[7][64]{};
    for(int j=0;j<n;j++){
        auto& opts=options[j];
        for(int v=0;v<(1<<(m+1));v++) {
            if(choices[j]>=0)may[j][v]=hits(opts[choices[j]],v);
            else for(auto p:opts)if(hits(p,v)){may[j][v]=true;break;}
        }
    }
    vector<pair<int,int>> pending;
    for(int i=0;i<wordCount;i++){
        int t=0;
        for(int j=0;j<n;j++){
            int mask=original[i][j];
            if(may[j][mask]){t=-1;break;}
            if(j>=b&&may[j][mask|(1<<m)])t|=1<<j;
        }
        if(t>=0) pending.emplace_back(t,trigger[i]);
    }
    // Try every partition of the remaining ordinary columns according
    // to their forbidden label at A0. The two parts are interchangeable.
    int z=fullTarget^firstTargets;
    vector<int> sets;
    for(int y=z;y;y=(y-1)&z)if(y>(z^y)){
        sets.clear();
        for(auto [t,l]:pending){
            if(!(t&y))sets.push_back(l);
            if(!(t&(y^z)))sets.push_back(l<<3);
        }
        if(possibleHits(sets,0,(1<<(6*(m-a)))-1))return true;
    }
    return false;
}
// Choose ordinary target partitions, prioritizing the words for label zero.
bool selectSplits(){
    int pivot=-1,best=10000,next=-1,small=10000;
    for(int j=0;j<n;j++)if(choices[j]<0 && int(options[j].size())<small){
        small=options[j].size();next=j;
    }
    for(int i=0;i<wordCount;++i)if(needed[i]){
        bool done=false;
        int amount=0;
        for(int j=0;j<n;j++){
            int v=original[i][j]|((j<b)<<m);
            if(choices[j]>=0) {
                if(hits(options[j][choices[j]],v)){done=true;break;}
            }else if(__builtin_popcount(v)>=3) {
                for(auto& p:options[j])amount+=hits(p,v);
            }
        }
        if(!done && amount<best) {
            if(!amount)return false;
            best=amount;pivot=i;
        }
    }
    if(!completion())return false;
    if(next<0)return true;
    for(int j=0;j<n;j++)if(choices[j]<0 && (pivot>=0||j==next)){
        for(int k=0;k<int(options[j].size());k++){
            if(pivot>=0&&!hits(options[j][k],original[pivot][j]|((j<b)<<m)))continue;
            choices[j]=k;
            if(selectSplits())return true;
            choices[j]=-1;
        }
    }
    return false;
}
void restore(int i){
    if(i==a){
        ++restores;
        for(int j=0;j<n;j++){choices[j]=-1;options[j]=large.rows;}
        wordCount=m==4?81:243;fullTarget=(1<<n)-1;firstTargets=(1<<b)-1;
        for(int h=0;h<wordCount;h++){
            int t=h;trigger[h]=0;needed[h]=true;
            for(int j=0;j<n;j++)original[h][j]=0;
            for(int j=0;j<m;j++){
                int d=t%3;t/=3;
                if(j<a){if(d==2)needed[h]=false;}
                else trigger[h]|=1<<(6*(j-a)+d);
                for(int w=source[j][d];w;w&=w-1)
                    original[h][__builtin_ctz(w)]|=1<<j;
            }
            if(!needed[h])continue;
            int can=0;
            for(int j=0;j<n;j++)if(__builtin_popcount(original[h][j]|((j<b)<<m))>=3)
                can|=1<<j;
            if(!can)throw runtime_error("light in restored base");
            if(!(can&(can-1))){
                int j=__builtin_ctz(can);
                int v=original[h][j]|((j<b)<<m);
                auto& o=options[j];
                o.erase(remove_if(o.begin(),o.end(),[&](auto p){return !hits(p,v);}),o.end());
                if(o.empty())return;
            }
        }
        if(selectSplits())throw runtime_error("restoration survived");
        return;
    }
    Row saved=source[i];
    for(int v=0;v<(1<<n);v++){
        source[i]={saved[0]&~v,saved[1]&~v,v};
        if(!v||(!light(0,(1<<b)-1,0)&&verify()))restore(i+1);
    }
    source[i]=saved;
}
void visit(int i,const vector<int>& sym){
    if(i==m){
        countAll++;
        if(light(0,(1<<b)-1,0))return;
        hard++;
        if(verify()){
            if(a+b!=3)throw runtime_error("short case failed");
            ++covers;
            restore(0);
        }
        return;
    }
    int k=rord[i],from=i&&rord[i-1]==k?ids[i-1]:0;
    auto& r=A[k];
    vector<bool> seen(r.rows.size());
    vector<int> stab;
    for(int t=from;t<(int)r.rows.size();t++){
        if(seen[t])continue;
        stab.clear();bool least=true;
        for(int p:sym){
            int j=r.maps[p][t];
            if(j<t)least=false;
            if(j==t)stab.push_back(p);
            seen[j]=true;
        }
        if(!least)continue;
        ids[i]=t;source[i]=r.rows[t];
        visit(i+1,stab);
    }
}
int main(int argc,char** argv){
    if(argc!=4)return 2;
    m=stoi(argv[1]);a=stoi(argv[2]);n=11-m;b=stoi(argv[3])-a;
    if((m!=4&&m!=5)||a<0||a>3||b<0||b>3||a+b>3)return 2;
    Perm p{};iota(p.begin(),p.end(),0);
    vector<Perm> perms;
    do {
        do{perms.push_back(p);}while(next_permutation(p.begin()+b,p.begin()+n));
    }while(next_permutation(p.begin(),p.begin()+b));
    vector<int> sym(perms.size());iota(sym.begin(),sym.end(),0);
    for(int i=0;i<m;i++)rord[i]=i<a?2:3;
    for(int k:{2,3}) {
        A[k].init(n,k,true,perms);B[k].init(m,k,false,{});
    }
    large.init(m+1,3,false,{});
    visit(0,sym);
    cout<<m<<" "<<n<<" "<<a<<" "<<b<<" "<<countAll<<" "<<hard<<" "<<visits<<" "<<covers<<" "<<restores<<" "<<tests<<endl;
}
