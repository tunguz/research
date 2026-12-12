// Staged rank-two support test for eight Bob settings. The field arithmetic,
// sharp support bounds and weight budget follow the Round 21 joint checker.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Mask = std::array<std::uint64_t,4>;
using Row = std::array<int,9>;
using Space = std::vector<Row>;
constexpr int prime=998244353, settings=8;

int multiply(int a,int b) { return std::int64_t(a)*b % prime; }
int subtract(int a,int b) { return a>=b ? a-b : a+(prime-b); }
int inverse(int a) {
    int result=1;
    for (int p=prime-2;p;p>>=1,a=multiply(a,a))
        if (p&1) result=multiply(result,a);
    return result;
}

Mask intersect(Mask a,const Mask& b) {
    for (int j=0;j<4;++j) a[j]&=b[j];
    return a;
}
Mask unite(Mask a,const Mask& b) {
    for (int j=0;j<4;++j) a[j]|=b[j];
    return a;
}
bool contains(const Mask& a,const Mask& b) { return intersect(a,b)==b; }
int count(Mask a) {
    int size=0;
    for (auto part:a) size+=__builtin_popcountll(part);
    return size;
}

struct Flat {
    unsigned labels;
    Mask words;
    Space matrices;
};

Space annihilator(const std::vector<Flat>& flats,const std::vector<int>& indices) {
    std::array<Row,9> basis{};
    for (int i:indices) for (Row row:flats[i].matrices) {
        for(int j=0;j<9;++j) if(row[j]) {
            if(!basis[j][j]) {
                const int scale=inverse(row[j]);
                for(int t=j;t<9;++t) basis[j][t]=multiply(scale,row[t]);
                break;
            }
            const int scale=row[j];
            for(int t=j;t<9;++t) row[t]=subtract(row[t],multiply(scale,basis[j][t]));
        }
    }
    // Canonical nullspace basis, with rightmost pivots in increasing order.
    Space dual;
    for (int j=0;j<9;++j) if (!basis[j][j]) {
        Row v{};
        v[j]=1;
        for (int i=j-1;i>=0;--i) if (basis[i][i])
            for (int t=i+1;t<9;++t) v[i]=subtract(v[i],multiply(basis[i][t],v[t]));
        dual.push_back(v);
    }
    return dual;
}

int pivot(const Row& h) {
    for(int j=8;j>=0;--j) if(h[j]) return j;
    throw std::runtime_error("zero normal");
}

// Projective direction of b modulo a fixed, normalized anchor a. Two
// distinct points have equal direction precisely when their joins with a agree.
Row direction(const Row& a,int i,Row b) {
    const int c=b[i];
    if(c) for(int j=0;j<=i;++j) b[j]=subtract(b[j],multiply(c,a[j]));
    const int k=pivot(b);
    if(b[k]!=1) {
        const int scale=inverse(b[k]);
        for(int j=0;j<=k;++j) b[j]=multiply(scale,b[j]);
    }
    return b;
}

bool in_plane(const Row& h,const Space& plane,int i,int j) {
    for(int t=0;t<9;++t) {
        const int x=subtract(h[t],multiply(h[i],plane[0][t]));
        if (x!=multiply(h[j],plane[1][t])) return false;
    }
    return true;
}

struct Group {
    std::vector<Mask> masks;
    int maximum=0;
    int union_weight=0;
};

class Checker {

    int n, light, total;
    std::vector<Flat> flats;
    std::vector<std::pair<int,Mask>> levels;
    std::map<Space,Group> groups;
    std::uint64_t visited=0,rank_checked=0,spaces_checked=0;
    std::set<Space> survivors;
    using Gain = std::pair<int,Mask>;

    int weight(const Mask& words) const {
        int result=0;
        for(const auto& level:levels) result+=level.first*count(intersect(level.second,words));
        return result;
    }

    void classify(const Mask& words) {
        unsigned planes=0;
        std::vector<int> allowed,lines;
        for(int i=0;i<n;++i) if(contains(flats[i].words,words)) {
            planes |= flats[i].labels;
            allowed.push_back(i);
        }
        const int np=__builtin_popcount(planes);
        if(np>=3) {
            groups[Space{}].masks.push_back(words);
            return;
        }
        unsigned common=planes ? planes : ~0u;
        for(int i=n;i<static_cast<int>(flats.size());++i)
            if(!(flats[i].labels&planes) && contains(flats[i].words,words)) {
                allowed.push_back(i);
                lines.push_back(i);
                common &= flats[i].labels;
            }
        if(np<=1 && common) return; // All terms lie in one perpendicular plane (dimension <=4).
        int upper=(np==2 ? 7 : 4*np) + static_cast<int>(lines.size());
        const auto plane_bound=[&](int a,int b,unsigned pair) {
            int cap=a==b ? 4 : 7;
            for (int i:lines) cap+=!(flats[i].labels&pair);
            return cap;
        };
        for(int a=0;a<n && upper>=7;++a) for(int b=a;b<n && upper>=7;++b) {
            const unsigned pair=(1u<<a)|(1u<<b);
            if(!(planes&~pair) && (a==b ? 4 : 7)<upper)
                upper=std::min(upper,plane_bound(a,b,pair));
        }
        if(upper<=6) return; // Its own support already supplies >=3 constraints.
        if(upper>8) {
            groups[Space{}].masks.push_back(words);
            return;
        }
        Space dual=annihilator(flats,allowed);
        // Enlarge line spans to the one- or two-plane envelope that supplied
        // the upper bound, if needed to exhibit a saturated specialization.
        for(int a=0;a<n && int(dual.size())!=9-upper;++a)
            for(int b=a;b<n && int(dual.size())!=9-upper;++b) {
                const unsigned pair=(1u<<a)|(1u<<b);
                if((planes&~pair) || plane_bound(a,b,pair)!=upper) continue;
                std::vector<int> envelope{a};
                if(a!=b) envelope.push_back(b);
                for(int i:lines) if(!(flats[i].labels&pair)) envelope.push_back(i);
                Space candidate=annihilator(flats,envelope);
                if(int(candidate.size())==9-upper) dual=std::move(candidate);
            }
        if(int(dual.size())!=9-upper) {
            // Keep the mask available to every candidate if no sharp envelope
            // was verified at this specialization.
            groups[Space{}].masks.push_back(words);
            return;
        }
        ++rank_checked;
        groups[dual].masks.push_back(words);
    }

    void visit(const Mask& words,int begin) {
        ++visited;
        classify(words);
        for(int i=begin;i<static_cast<int>(flats.size());++i) {
            const Mask child=intersect(words,flats[i].words);
            if(child==words || weight(child)<=light) continue;
            bool canonical=true;
            for(int j=0;j<i && canonical;++j)
                if(contains(flats[j].words,child) && !contains(flats[j].words,words)) canonical=false;
            if(canonical) visit(child,i+1);
        }
    }

    void summarize(Group& group) const {
        std::vector<Gain> ordered;
        Mask all{};
        for (const Mask& m:group.masks) {
            ordered.emplace_back(weight(m),m);
            all=unite(all,m);
        }
        std::sort(ordered.rbegin(),ordered.rend());
        group.maximum=ordered.front().first;
        group.union_weight=weight(all);
        group.masks.clear();
        for (const auto& g:ordered)
            if (std::none_of(group.masks.begin(),group.masks.end(),
                             [&](const Mask& m){return contains(m,g.second);}))
                group.masks.push_back(g.second);
    }

    // Below the cap each remaining setting can contribute at most light, even
    // if we allow it to choose arbitrary words. A real mask whose additional
    // weight is <=light can also be replaced by this allowance.
    bool can_cover(const Mask& taken,const std::vector<Mask>& pool,int slots) const {
        const int used=weight(taken);
        if(used+slots*light>=total) return true;
        if(!slots) return false;
        std::vector<Gain> gains;
        for(const auto& m:pool) {
            const int extra=weight(unite(taken,m))-used-light;
            if(extra>0) gains.emplace_back(extra,m);
        }
        std::sort(gains.rbegin(),gains.rend());
        int bound=used+slots*light;
        for(int i=0;i<std::min(slots,int(gains.size()));++i) bound+=gains[i].first;
        if(bound<total) return false;
        for(int i=0;i<int(gains.size());++i) {
            if(used+slots*(light+gains[i].first)<total) break;
            std::vector<Mask> rest;
            for(int j=i+1;j<int(gains.size());++j) rest.push_back(gains[j].second);
            if(can_cover(unite(taken,gains[i].second),rest,slots-1)) return true;
        }
        return false;
    }

    void check_cover(const std::vector<const Group*>& available,const Space& candidate) {
        if(std::none_of(available.begin(),available.end(),
             [&](const Group* g){return settings*g->maximum>=total;})) return;
        ++spaces_checked;
        std::array<int,settings+1> bounds{};
        for(int h=0;h<=settings;++h) bounds[h]=h*light;
        for(const Group* g:available) {
            const auto old=bounds;
            for(int h=1;h<=settings;++h) for(int j=1;j<=h;++j)
                bounds[h]=std::max(bounds[h],old[h-j]+std::min(j*g->maximum,g->union_weight));
        }
        if(bounds[settings]<total) return;
        std::vector<Mask> pool;
        for(const Group* g:available) pool.insert(pool.end(),g->masks.begin(),g->masks.end());
        if(can_cover(Mask{},pool,settings)) {
            if(candidate.size()!=2)
                throw std::runtime_error("rank zero or one remains possible in the seed pass");
            survivors.insert(candidate);
        }
    }

    void check_dual_spaces(bool refine) {
        using Point=std::pair<Row,const Group*>;
        std::vector<Point> points;
        const Group* unrestricted=nullptr;
        std::map<Space,const Group*> planes;
        for(auto& item:groups) {
            summarize(item.second);
            if(item.first.empty()) unrestricted=&item.second;
            else if(item.first.size()==1) points.emplace_back(item.first[0],&item.second);
            else planes.emplace(item.first,&item.second);
        }
        if(refine) {
            int size;
            if(!(std::cin>>size) || size<0) throw std::runtime_error("missing plane count");
            for(int k=0;k<size;++k) {
                Space plane(2);
                for(Row& row:plane) for(int& entry:row)
                    if(!(std::cin>>entry) || entry<0 || entry>=prime) throw std::runtime_error("plane entry");
                const int i=pivot(plane[0]),j=pivot(plane[1]);
                if(i>=j || plane[0][i]!=1 || plane[1][j]!=1 || plane[1][i])
                    throw std::runtime_error("noncanonical plane");
                std::vector<const Group*> available;
                if(unrestricted) available.push_back(unrestricted);
                auto group=planes.find(plane);
                if(group!=planes.end()) available.push_back(group->second);
                for(const Point& p:points)
                    if(in_plane(p.first,plane,i,j)) available.push_back(p.second);
                check_cover(available,plane);
            }
            return;
        }
        if(unrestricted) check_cover({unrestricted},{});
        const bool unrestricted_heavy=unrestricted && settings*unrestricted->maximum>=total;
        const int size=int(points.size());
        std::vector<bool> eligible(size);
        std::vector<std::set<Row>> actual_directions(size);
        for(int a=0;a<size;++a)
            eligible[a]=unrestricted_heavy || settings*points[a].second->maximum>=total;

        // Check planes which already occur as groups and record their
        // directions at eligible incident points to skip them in the pair pass.
        std::vector<const Group*> available;
        for(const auto& item:planes) {
            const Space& space=item.first;
            const int i=pivot(space[0]), j=pivot(space[1]);
            available.clear();
            if(unrestricted) available.push_back(unrestricted);
            available.push_back(item.second);
            for(int a=0;a<size;++a) {
                const Point& point=points[a];
                if(!in_plane(point.first,space,i,j)) continue;
                available.push_back(point.second);
                if(eligible[a]) {
                    const Row& other=space[point.first==space[0] ? 1 : 0];
                    actual_directions[a].insert(direction(point.first,pivot(point.first),other));
                }
            }
            check_cover(available,space);
        }

        // At one anchor, bucket all other points by the canonical direction
        // of their join. A generated plane is owned by its first eligible
        // point. Only a single anchor's pair buckets are materialized at once.
        std::vector<std::pair<Row,int>> neighbors;
        neighbors.reserve(size);
        for(int a=0;a<size;++a) if(eligible[a]) {
            const Point& anchor=points[a];
            if(unrestricted) check_cover({anchor.second,unrestricted},{});
            else check_cover({anchor.second},{});
            neighbors.clear();
            const int i=pivot(anchor.first);
            for(int b=0;b<size;++b) if(a!=b)
                neighbors.emplace_back(direction(anchor.first,i,points[b].first),b);
            std::sort(neighbors.begin(),neighbors.end());
            for(std::size_t first=0;first<neighbors.size();) {
                std::size_t last=first;
                bool owned=true;
                while(last<neighbors.size() && neighbors[last].first==neighbors[first].first) {
                    const int b=neighbors[last++].second;
                    if(b<a && eligible[b]) owned=false;
                }
                if(owned && !actual_directions[a].count(neighbors[first].first)) {
                    available.clear();
                    if(unrestricted) available.push_back(unrestricted);
                    available.push_back(anchor.second);
                    for(auto k=first;k<last;++k) available.push_back(points[neighbors[k].second].second);
                    // Write the join in the same canonical coordinates as a
                    // two-dimensional annihilator returned by elimination.
                    Row arow=anchor.first;
                    const Row& brow=neighbors[first].first;
                    const int j=pivot(brow), coefficient=arow[j];
                    for(int t=0;t<9;++t) arow[t]=subtract(arow[t],multiply(coefficient,brow[t]));
                    const Space plane=i<j ? Space{arow,brow} : Space{brow,arow};
                    check_cover(available,plane);
                }
                first=last;
            }
        }
    }

public:
    void run(bool refine) {
        int nf,nlevels;
        if(!(std::cin>>n>>nf>>nlevels>>light) || n<3 || n>14 || nf<=n || nf>105 ||
           nlevels<1 || nlevels>5 || light<1) throw std::runtime_error("header");
        levels.resize(nlevels);
        Mask positive{};
        for(auto& l:levels) {
            std::cin>>l.first;
            for(auto& z:l.second) std::cin>>z;
            positive=unite(positive,l.second);
        }
        total=weight(positive);
        if(total<=settings*light) throw std::runtime_error("light cap");
        flats.resize(nf);
        for(auto& flat:flats) {
            std::cin>>flat.labels;
            for(auto& z:flat.words) std::cin>>z;
        }
        for(int i=0;i<nf;++i) {
            flats[i].matrices.resize(i<n ? 4 : 1);
            for(Row& row:flats[i].matrices) for(int& z:row)
                if(!(std::cin>>z) || z<0 || z>=prime) throw std::runtime_error("matrix entry");
        }
        visit(positive,0);
        check_dual_spaces(refine);
        std::string surplus;
        if(std::cin>>surplus) throw std::runtime_error("surplus input");
        std::cout<<visited<<" "<<rank_checked<<" "<<spaces_checked<<" "<<survivors.size()<<"\n";
        for(const Space& plane:survivors) {
            for(const Row& row:plane) for(int entry:row) std::cout<<entry<<" ";
            std::cout<<"\n";
        }
    }
};
}

int main(int argc,char** argv) {
    const bool refine=argc==2 && std::string(argv[1])=="--refine";
    if(argc!=1 && !refine) { std::cerr<<"Expected --refine or no arguments.\n"; return 1; }
    try { Checker checker; checker.run(refine); }
    catch(const std::exception& e) { std::cerr<<e.what()<<"\n"; return 1; }
}
