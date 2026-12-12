// Check every positive-weight intersection above the proposed one-setting cap.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::array<std::uint64_t,4>;
using Vector = std::array<int,9>;
constexpr int prime = 1009;
constexpr int sample_count = 3;

Mask intersection(const Mask& a, const Mask& b) {
    return {a[0]&b[0], a[1]&b[1], a[2]&b[2], a[3]&b[3]};
}

bool contains(const Mask& container, const Mask& subset) {
    for (int i=0; i<4; ++i)
        if (subset[i] & ~container[i]) return false;
    return true;
}

int count(const Mask& mask) {
    int sum=0;
    for (auto limb : mask) sum += __builtin_popcountll(limb);
    return sum;
}

struct Flat {
    unsigned labels;
    Mask words;
    std::array<std::vector<Vector>,sample_count> matrices;
};

class Check {
    int ray_count, limit;
    std::vector<Flat> flats;
    std::vector<std::pair<int,Mask>> weight_levels;
    std::array<int,prime> inverses{};
    std::uint64_t visited=0;

    int weight(const Mask& words) const {
        int score=0;
        for (const auto& level : weight_levels)
            score += level.first * count(intersection(words,level.second));
        return score;
    }

    // Rank of the specialized span augmented by the identity. A modular
    // nonzero pivot certifies a nonzero Gaussian-integer minor.
    bool augmented_rank_exceeds(const std::vector<int>& allowed, int sample, int cap) const {
        std::array<Vector,9> echelon{};
        int rank=0;
        auto insert = [&](Vector row) {
            for (int j=0; j<9; ++j) {
                if (row[j]==0) continue;
                if (echelon[j][j]==0) {
                    const int inverse=inverses[row[j]];
                    for (int t=j; t<9; ++t) echelon[j][t]=row[t]*inverse%prime;
                    ++rank;
                    return;
                }
                const int scale=row[j];
                for (int t=j; t<9; ++t)
                    row[t]=(row[t]-scale*echelon[j][t]+prime*prime)%prime;
            }
        };
        insert({1,0,0,0,1,0,0,0,1});
        for (int i : allowed) {
            for (const auto& v : flats[i].matrices[sample]) {
                insert(v);
                if (rank>cap) return true;
            }
        }
        return rank>cap;
    }

    bool obstructed(const Mask& words) const {
        unsigned planes=0;
        std::vector<int> allowed;
        for (int i=0; i<ray_count; ++i) {
            if (contains(flats[i].words,words)) {
                planes |= flats[i].labels;
                allowed.push_back(i);
            }
        }
        std::vector<unsigned> lines;
        for (int i=ray_count; i<static_cast<int>(flats.size()); ++i) {
            if ((flats[i].labels & planes)==0 && contains(flats[i].words,words)) {
                allowed.push_back(i);
                lines.push_back(flats[i].labels);
            }
        }

        const int plane_count=__builtin_popcount(planes);
        if (plane_count>=3) return false;
        int cap=(plane_count==2 ? 7 : 4*plane_count) + static_cast<int>(lines.size());
        if (cap==0) return true;
        // A common annihilated ray prevents any full-rank marginal.
        if (plane_count<=1) {
            unsigned common=plane_count ? planes : ~0u;
            for (unsigned line : lines) common &= line;
            if (common) return true;
        }
        // Enlarge some supported lines to one or two complete perpendicular
        // planes. Lines in neither plane contribute at most one dimension each.
        for (int a=0; a<ray_count; ++a) {
            for (int b=a; b<ray_count; ++b) {
                const unsigned pair=(1u<<a)|(1u<<b);
                int bound=(a==b ? 4 : 7);
                if ((planes & ~pair)!=0 || bound>=cap) continue;
                for (unsigned line : lines) bound += (line & pair)==0;
                cap=std::min(cap,bound);
            }
        }
        if (cap>=9) return false;
        for (int sample=0; sample<sample_count; ++sample)
            if (augmented_rank_exceeds(allowed,sample,cap)) return true;
        return false;
    }

    void visit(const Mask& words, int begin) {
        ++visited;
        if (!obstructed(words)) throw std::runtime_error("unproved heavy word set");
        for (int i=begin; i<static_cast<int>(flats.size()); ++i) {
            const Mask child=intersection(words,flats[i].words);
            if (child==words || weight(child)<=limit) continue;
            // Enumerate an intersection on its lexicographically first path.
            bool canonical=true;
            for (int j=0; j<i; ++j) {
                if (contains(flats[j].words,child) && !contains(flats[j].words,words)) {
                    canonical=false;
                    break;
                }
            }
            if (canonical) visit(child,i+1);
        }
    }

public:
    void run() {
        int flat_count, level_count;
        std::cin >> ray_count >> flat_count >> level_count >> limit;
        if (ray_count<3 || ray_count>14 || flat_count<=ray_count || flat_count>105 ||
            level_count<1 || level_count>5 || limit<=0) throw std::runtime_error("header");
        weight_levels.resize(level_count);
        for (auto& level : weight_levels) {
            std::cin >> level.first;
            for (auto& limb : level.second) std::cin >> limb;
        }
        flats.resize(flat_count);
        for (Flat& flat : flats) {
            std::cin >> flat.labels;
            for (auto& limb : flat.words) std::cin >> limb;
        }
        for (int s=0; s<sample_count; ++s) {
            for (int i=0; i<flat_count; ++i) {
                auto& block=flats[i].matrices[s];
                block.resize(i<ray_count ? 4 : 1);
                for (Vector& row : block) for (int& v : row) {
                    if (!(std::cin >> v) || v<0 || v>=prime)
                        throw std::runtime_error("matrix entry");
                }
            }
        }
        for (int i=1; i<prime; ++i)
            for (int j=1; j<prime; ++j)
                if (i*j%prime==1) { inverses[i]=j; break; }
        const auto ones=~std::uint64_t(0);
        const Mask universe={ones,ones,ones,(std::uint64_t(1)<<51)-1};
        visit(universe,0);
        std::cout << "Verified " << visited << " closed intersections above weight "
                  << limit << ".\n";
    }
};

int main() {
    Check check;
    check.run();
}
