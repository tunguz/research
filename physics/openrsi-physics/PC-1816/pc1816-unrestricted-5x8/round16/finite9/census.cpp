// Exact identity-state projective search in the Hermitian plane over F_9.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using Vector = std::array<int, 3>;
using Basis = std::array<int, 3>;
using Mask = std::uint64_t;
using BobMasks = std::array<Mask, 3>;

// a+bi is stored as a+3b, with i^2 = -1 and conjugation i -> -i.
int add(int x, int y) { return (x % 3 + y % 3) % 3 + 3 * ((x / 3 + y / 3) % 3); }
int mul(int x, int y) {
    int a = x % 3, b = x / 3, c = y % 3, d = y / 3;
    return (a*c + 2*b*d) % 3 + 3 * ((a*d + b*c) % 3);
}
int conj9(int x) { return x % 3 + 3 * ((3 - x / 3) % 3); }
int inner(const Vector& x, const Vector& y) {
    int r = 0;
    for (int k = 0; k < 3; ++k) r = add(r, mul(conj9(x[k]), y[k]));
    return r;
}
void check(bool ok, const char* error) { if (!ok) throw std::runtime_error(error); }

struct Plane {
    std::vector<Vector> rays;
    std::vector<Basis> bases;
    std::vector<BobMasks> hits;

    Plane() {
        for (int a = 0; a < 9; ++a) for (int b = 0; b < 9; ++b) for (int c = 0; c < 9; ++c) {
            Vector r{a,b,c};
            int first = a ? a : b ? b : c;
            if (first == 1 && inner(r,r) != 0) rays.push_back(r);
        }
        check(rays.size() == 63, "ray count");
        for (int i = 0; i < 63; ++i) for (int j = i+1; j < 63; ++j) {
            if (inner(rays[i],rays[j]) != 0) continue;
            for (int k = j+1; k < 63; ++k) {
                if (!inner(rays[i],rays[k]) && !inner(rays[j],rays[k])) bases.push_back({i,j,k});
            }
        }
        check(bases.size() == 63, "basis count");
        for (const Vector& r : rays) {
            BobMasks h{};
            for (int j = 0; j < 63; ++j) for (int k = 0; k < 3; ++k) {
                if (!inner(r,rays[bases[j][k]])) h[k] |= Mask(1) << j;
            }
            hits.push_back(h);
        }
    }
};

// Axis permutations, norm-one coordinate phases and conjugation preserve the
// standard Hermitian form and the coordinate basis. Each tuple below is a
// permutation of basis IDs. Removing duplicate actions gives a finite group.
using Perm = std::array<int,63>;
std::vector<Perm> axis_group(const Plane& p) {
    std::map<Vector,int> ray_id;
    std::map<Basis,int> basis_id;
    for (int i=0; i<63; ++i) { ray_id[p.rays[i]]=i; basis_id[p.bases[i]]=i; }
    std::vector<int> phase;
    for (int x=1; x<9; ++x) if (mul(conj9(x),x)==1) phase.push_back(x);
    auto perm = Vector{0,1,2};
    std::set<Perm> group;
    do {
        for (int x : phase) for (int y : phase) for (int anti : {0,1}) {
            Perm rr{}, bb{};
            Vector scales{x,y,1};
            for (int i=0; i<63; ++i) {
                Vector r{};
                for (int k=0; k<3; ++k) {
                    int z=p.rays[i][perm[k]];
                    r[k]=mul(scales[k],anti ? conj9(z) : z);
                }
                int first=*std::find_if(r.begin(),r.end(),[](int z){return z!=0;});
                int inv=1;
                while (mul(first,inv)!=1) ++inv;
                for (int& z:r) z=mul(inv,z);
                rr[i]=ray_id.at(r);
            }
            for(int i=0; i<63; ++i) {
                auto b=p.bases[i];
                for(int& r:b) r=rr[r];
                std::sort(b.begin(),b.end()); bb[i]=basis_id.at(b);
            }
            check(bb[0]==0 && std::set<int>(bb.begin(),bb.end()).size()==63,
                  "invalid anchor symmetry");
            group.insert(bb);
        }
    } while(std::next_permutation(perm.begin(),perm.end()));
    check(group.size()==192, "anchor group size");
    for(const auto& g:group) for(const auto& h:group) {
        Perm gh{}; for(int i=0; i<63; ++i) gh[i]=g[h[i]];
        check(group.count(gh), "anchor group not closed");
    }
    return {group.begin(),group.end()};
}

std::uint64_t choose(int n,int k) {
    std::uint64_t c=1;
    for (int i=0;i<k;++i) c=c*(n-i)/(i+1);
    return c;
}

// A word survives all Bob bases iff the three accumulated incidence masks
// have empty intersection. Once an intersection is nonempty, extending that
// word cannot remove the common killing basis.
struct Census {
    const Plane& p;
    int m;
    std::array<int,9> tuple{};
    const std::vector<Perm>& group;
    std::uint64_t tested=0;
    std::set<Mask> viable;
    std::vector<int> first_viable;

    bool survivor(int depth, const BobMasks& hit) const {
        if (depth == m) return true;
        for (int ray : p.bases[tuple[depth]]) {
            const auto& h = p.hits[ray];
            BobMasks next{hit[0] | h[0], hit[1] | h[1], hit[2] | h[2]};
            if (!(next[0] & next[1] & next[2]) && survivor(depth+1,next)) return true;
        }
        return false;
    }

    Mask image(int depth,const Perm& g) const {
        Mask x=0;
        for(int i=0;i<depth;++i) x|=Mask(1) << g[tuple[i]];
        return x;
    }

    bool least_prefix(int depth) const {
        Mask x=0;
        for(int i=0;i<depth;++i) x|=Mask(1)<<tuple[i];
        for(const auto& g:group) {
            Mask image_set=image(depth,g), difference=x^image_set;
            // For equally sized masks, the first differing position is in
            // the lexicographically smaller sorted sequence.
            if (difference && (image_set & (difference & -difference))) return false;
        }
        return true;
    }

    void generate(int depth, int start) {
        // A lexicographically least orbit member has a least four-ID prefix
        // (anchor plus three others): adding more images can only lower its first four IDs.
        if (depth==4 && !least_prefix(depth)) return;
        if (depth==m) {
            ++tested;
            if (!survivor(0,{})) {
                if(first_viable.empty()) first_viable.assign(tuple.begin(),tuple.begin()+m);
                for (const auto& g:group) viable.insert(image(depth,g));
            }
            return;
        }
        for (int j=start;j<=63-(m-depth);++j) {
            tuple[depth]=j;
            generate(depth+1,j+1);
        }
    }
};

int main() {
    Plane p;
    auto group=axis_group(p);
    std::cout << "{\"rays\":63,\"bases\":63,\"anchor_group\":192,\"rows\":[";
    for(int m=5;m<=9;++m) {
        Census run{p,m,{},group,0,{},{}};
        run.tuple[0]=0;
        run.generate(1,1);
        std::uint64_t anchored=run.viable.size();
        check((63*anchored)%m==0, "nonintegral double count");
        std::cout << (m==5 ? "" : ",") << "{\"m\":"<<m
            <<",\"all_sets\":"<<choose(63,m)<<",\"anchored_sets\":"<<choose(62,m-1)
            <<",\"tested_after_prefix_filter\":"<<run.tested<<",\"anchored_viable\":"<<anchored
            <<",\"all_viable\":"<<(63*anchored/m)<<",\"first_viable\":[";
        for(size_t j=0;j<run.first_viable.size();++j)
            std::cout<<(j?",":"")<<run.first_viable[j];
        std::cout<<"]}";
    }
    std::cout<<"]}\n";
    return 0;
}
