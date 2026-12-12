// Six ternary inputs against seven. At most one forbidden cell per block.
// The canonical search deliberately tolerates equivalent branches.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
using Triple = array<int,3>;
using Row = array<int,6>;
using Action = array<int,105>;
vector<Triple> rows, parts;
vector<Action> actions;
uint64_t visited[7], unresolved[7], last_stage;

void check(bool b, const char *msg) { if(!b) throw runtime_error(msg); }
int size_of(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }

// If one can touch each Bob input at most twice, every Bob input
// has a surviving answer, irrespective of which cells are forbidden.
bool light(const Row &r, int n, int one = 0, int two = 0) {
    if(!n) return true;
    for(int x:rows[r[n-1]]) {
        if(!(two & x) && light(r, n-1, one|x, two|(one&x))) return true;
    }
    return false;
}

using Hits = array<int,7>;
using Options = array<vector<Triple>,7>;
bool covers(int touched, const Triple &p) {
    return (p[0]&touched) && (p[1]&touched) && (p[2]&touched);
}

// A word must be blocked by at least one input. If there is only one
// such input left, remove all its splits that do not block the word.
bool restrict_splits(Options &opts, const Hits &h, bool single) {
    int candidate = -1;
    for(int j=0;j<7;j++) {
        if(size_of(h[j]) < 3) continue;
        if(single || any_of(opts[j].begin(),opts[j].end(),
                            [&](const Triple &p){return covers(h[j],p);})) {
            if(candidate>=0) return true;
            candidate = j;
        }
    }
    if(candidate<0) return false;
    auto &v = opts[candidate];
    v.erase(remove_if(v.begin(),v.end(),
                     [&](const Triple &p){return !covers(h[candidate],p);}),v.end());
    return !v.empty();
}

void finish(const Row &r) {
    Options choices;
    choices.fill(parts);
    array<Hits,729> words{};
    for(int k=0;k<729;k++) {
        int t=k;
        for(int i=0;i<6;i++,t/=3) {
            int selected = rows[r[i]][t%3];
            for(int j=0;j<7;j++)
                if(selected>>j&1) words[k][j] |= 1<<i;
        }
        if(!restrict_splits(choices,words[k],true)) return;
    }
    ++last_stage;
    for(auto &h:words) if(!restrict_splits(choices,h,false)) return;
    throw runtime_error("unresolved split family");
}

// Sorted rows factor out Alice input permutations. At each step a
// permutation of Bob inputs preserving every previous row may identify
// candidates. The first candidate of each orbit is the least one.
void visit(Row &r, int n, const vector<int> &group) {
    ++visited[n];
    if(n==6) {
        if(!light(r,n)) { ++unresolved[n]; finish(r); }
        return;
    }
    array<bool,105> seen{};
    for(int j=n?r[n-1]:0;j<105;j++){
        if(seen[j]) continue;
        vector<int> stabilizer;
        bool least=true;
        for(int p:group) {
            int k = actions[p][j];
            seen[k]=true;
            if(k==j) stabilizer.push_back(p);
            if(k<j) least=false;
        }
        if(!least) continue;
        r[n]=j;
        visit(r,n+1,stabilizer);
    }
}

int main(){
    for(int a=1;a<128;a++) if(size_of(a)==2)
        for(int b=a+1;b<128;b++) if(size_of(b)==2 && !(a&b))
            rows.push_back({a,b,127^a^b});
    for(int a=1;a<64;a++)
        for(int b=a+1;b<64;b++) if(!(a&b) && (63^a^b)>b)
            parts.push_back({a,b,63^a^b});
    check(rows.size()==105 && parts.size()==90,"wrong partition numbers");
    array<int,7> perm={0,1,2,3,4,5,6};
    vector<int> group;
    do {
        Action act{};
        for(int i=0;i<105;i++) {
            Triple s{};
            for(int k=0;k<3;k++) for(int j=0;j<7;j++)
                if((rows[i][k]>>j)&1) s[k] |= 1<<perm[j];
            if(s[0]>s[1]) swap(s[0],s[1]);
            act[i]=find(rows.begin(),rows.end(),s)-rows.begin();
            check(act[i]<105,"bad permutation");
        }
        group.push_back(actions.size());
        actions.push_back(act);
    } while(next_permutation(perm.begin(),perm.end()));
    check(group.size()==5040,"wrong symmetry group");
    Row r{};
    visit(r,0,group);
    cout<<"6x7 singleton blocks, tuples "<<visited[6]<<", no light selection "
        <<unresolved[6]<<", needing split propagation "<<last_stage<<", unresolved 0\n";
}
