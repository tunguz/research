// Canonical colored graphs for the 5 x 6 ternary-output games.
// Input vertices 0..10, outcome vertices 11..43, with a color for each side
// and vertex role. Every outcome has an edge to its unique parent input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Mask=std::uint64_t;
using Graph=std::array<Mask,44>;
using Partition=std::vector<Mask>;
using Key=std::array<Mask,44>;

static Mask bit(int i) { return Mask{1}<<i; }
static int first(Mask m) { return __builtin_ctzll(m); }
static int size(Mask m) { return __builtin_popcountll(m); }
static void require(bool ok) { if(!ok) throw std::runtime_error("invalid census"); }
static void connect(Graph &g,int a,int b) { g[a]|=bit(b); g[b]|=bit(a); }

static Partition refine(const Graph &g,Partition cells) {
    // Split each cell by its vector of neighbour counts in all current cells.
    // The ordering of these signature vectors is invariant under relabelling.
    for(;;) {
        Partition next;
        for(Mask cell:cells) {
            if(size(cell)==1) { next.push_back(cell); continue; }
            std::map<std::array<unsigned char,44>,Mask> groups;
            for(Mask rest=cell;rest;rest&=rest-1) {
                int v=first(rest);
                std::array<unsigned char,44> signature{};
                for(std::size_t j=0;j<cells.size();++j)
                    signature[j]=size(g[v]&cells[j]);
                groups[signature]|=bit(v);
            }
            for(const auto &entry:groups) next.push_back(entry.second);
        }
        if(next.size()==cells.size()) return next;
        cells=std::move(next);
    }
}

static Key canonical(const Graph &g,const Partition &p) {
    Partition cells=refine(g,p);
    int chosen=-1;
    for(std::size_t j=0;j<cells.size();++j)
        if(size(cells[j])>1 && (chosen<0 || size(cells[j])<size(cells[chosen])))
            chosen=static_cast<int>(j);
    if(chosen<0) {
        Key key{};
        for(int i=0;i<44;++i)
            for(int j=0;j<44;++j)
                if(g[first(cells[i])]&cells[j]) key[i]|=bit(j);
        return key;
    }
    Mask cell=cells[chosen];
    Key best{};
    bool have=false;
    for(Mask rest=cell;rest;rest&=rest-1) {
        Mask single=bit(first(rest));
        Partition branch=cells;
        branch[chosen]=single;
        branch.insert(branch.begin()+chosen+1,cell^single);
        Key key=canonical(g,branch);
        if(!have || key<best) { best=key; have=true; }
    }
    return best;
}

int main() {
    int mandatory,optional,count;
    require(bool(std::cin>>mandatory>>optional>>count) && mandatory==26 && optional==40 && count==23705);
    Graph base{};
    for(int k=0;k<33;++k) connect(base,k/3,11+k);
    std::vector<std::pair<int,int>> edges;
    for(int i=0;i<mandatory+optional;++i) {
        int x,a,y,b;
        require(bool(std::cin>>x>>a>>y>>b) && 0<=x && x<5 && 0<=a && a<3 &&
                0<=y && y<6 && 0<=b && b<3);
        const int u=11+3*x+a,v=26+3*y+b;
        if(i<mandatory) connect(base,u,v);
        else edges.emplace_back(u,v);
    }
    const Partition colors={(bit(5)-1),(bit(11)-bit(5)),(bit(26)-bit(11)),(bit(44)-bit(26))};
    std::map<Key,std::pair<Mask,int>> classes;
    for(int t=0;t<count;++t) {
        Mask mask;
        require(bool(std::cin>>mask) && mask<bit(optional));
        Graph g=base;
        for(Mask rest=mask;rest;rest&=rest-1) {
            auto [u,v]=edges[first(rest)];
            connect(g,u,v);
        }
        // Verify each input has a forbidden pair and no two outcomes of
        // that input have identical sets of forbidden neighbouring outcomes.
        constexpr Mask outcomes=(Mask{1}<<44)-(Mask{1}<<11);
        for(int j=0;j<11;++j) {
            int u=11+3*j;
            require((g[u]|g[u+1]|g[u+2])&outcomes);
            require(g[u]!=g[u+1] && g[u]!=g[u+2] && g[u+1]!=g[u+2]);
        }
        auto &group=classes[canonical(g,colors)];
        if(group.second==0 || mask<group.first) group.first=mask;
        ++group.second;
    }
    std::vector<std::pair<Mask,int>> ordered;
    for(const auto &entry:classes) ordered.push_back(entry.second);
    std::sort(ordered.begin(),ordered.end());
    for(auto [mask,count]:ordered) std::cout<<mask<<' '<<count<<'\n';
}
