// Exact C^3 orthogonality inference on 15 Alice and 18 Bob outcome slots.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using Mask = std::uint64_t;
constexpr int N = 33;
using Slots = std::array<Mask,N>;
static Mask bit(int i) { return Mask(1)<<i; }
static void require(bool b) { if (!b) throw std::runtime_error("invalid lift check input"); }

struct Graph {
    Slots orth{}, equal{};
    Graph() { for(int i=0;i<N;i++) equal[i]=bit(i); }

    void add_edge(int i,int j) {
        for(int k=0;k<N;k++) {
            if(equal[i]&bit(k)) orth[k]|=equal[j];
            if(equal[j]&bit(k)) orth[k]|=equal[i];
        }
    }

    void identify(int i,int j) {
        Mask group=equal[i]|equal[j], neighbours=orth[i]|orth[j];
        for(int k=0;k<N;k++) {
            if(group&bit(k)) {equal[k]=group; orth[k]=neighbours;}
            if(neighbours&bit(k)) orth[k]|=group;
        }
    }

    bool edge(int i,int j) const {return orth[i]&bit(j);}
    bool representative(int i) const {return __builtin_ctzll(equal[i])==i;}

    bool contraction_applies() const {
        // Basis 0 has e1,e2,e3 at slots 0,1,2. Slots 3 (A),6 (B)
        // lie in e2-perp; 14 (C),11 (D) lie in e1-perp=W.
        // 16 and 20 are the orthogonal partners of C and D inside W.
        return !(equal[14]&bit(11)) && edge(3,1) && edge(6,1) && edge(14,0) && edge(11,0)
            && edge(16,0) && edge(16,14) && edge(20,0) && edge(20,11)
            && edge(4,11) && edge(5,16) && edge(7,14) && edge(8,20);
    }

    bool independent_pair(Mask common) const {
        while(common) {
            int k=__builtin_ctzll(common);
            common &= common-1;
            if(orth[k]&common) return true;
        }
        return false;
    }

    bool propagate() {
        while(true) {
            for(int i=0;i<N;i++) if(edge(i,i)) return false;
            bool changed=false;
            for(int i=0;i<N;i++) if(representative(i))
                for(int j=i+1;j<N;j++) if(representative(j) && independent_pair(orth[i]&orth[j])) {
                    identify(i,j);
                    changed=true;
                }
            if(changed) continue;
            if(!contraction_applies()) return true;
            identify(14,11);
        }
    }
};

bool refute(Graph g, int& nodes) {
    ++nodes;
    if(!g.propagate()) return true; // A unit ray would be perpendicular to itself.
    Mask reps=0;
    for(int i=0;i<N;i++) if(g.representative(i)) reps|=bit(i);
    for(int i=0;i<N;i++) if(reps&bit(i)) {
        for(int j=i+1;j<N;j++) if(reps&bit(j)) {
            Mask common=g.orth[i]&g.orth[j]&reps;
            if(__builtin_popcountll(common)<2) continue;
            int u=__builtin_ctzll(common);
            common &= common-1;
            int v=__builtin_ctzll(common);
            // i,j both lie in span(u,v)^perp. If u and v differ, i=j.
            Graph alternative=g;
            g.identify(i,j);
            alternative.identify(u,v);
            return refute(g,nodes) && refute(alternative,nodes);
        }
    }
    return false; // This leaf supplies no contradiction.
}

int main() {
    int mandatory,optional,cores;
    require(bool(std::cin>>mandatory>>optional>>cores) && mandatory==26 && optional==40 && cores>0);
    Graph base;
    for(int k=0;k<11;k++) for(int i=0;i<3;i++) for(int j=0;j<i;j++) base.add_edge(3*k+i,3*k+j);
    std::vector<std::pair<int,int>> other;
    for(int k=0;k<mandatory+optional;k++) {
        int a,x,b,y;
        require(bool(std::cin>>a>>x>>b>>y) && a>=0 && a<5 && b>=0 && b<6 && x>=0 && x<3 && y>=0 && y<3);
        int i=3*a+x,j=15+3*b+y;
        if(k<mandatory) base.add_edge(i,j);
        else other.push_back({i,j});
    }
    int max_nodes=0,total=0;
    for(int k=0;k<cores;k++) {
        Mask mask; require(bool(std::cin>>mask) && mask<bit(optional));
        Graph g=base; int nodes=0;
        for(int i=0;i<optional;i++) if(mask&bit(i)) g.add_edge(other[i].first,other[i].second);
        if(!refute(g,nodes)) throw std::runtime_error("complex projective lift remains open");
        total+=nodes;
        max_nodes=std::max(max_nodes,nodes);
    }
    std::cout<<"Refuted "<<cores<<" minimal covers in "<<total<<" inference nodes, maximum "<<max_nodes<<".\n";
}
