// Closed two-axis cube cover. All numerical comparisons are integer comparisons.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128;
using Form = std::array<Integer, 4>;
using Patch = std::array<int, 4>;  // distinguished face, depth, and square indices
using Bits = std::vector<std::uint64_t>;

bool admits(const Form& form, const Patch& patch) {
    const auto [face, depth, i, j] = patch;
    const Integer threshold = form[3];
    if (threshold == 0) return true;
    const Integer scale = Integer(1) << depth;
    const Integer x = 2*i - scale, y = 2*j - scale;
    int sign = 0;
    for (int di : {0, 2}) {
        for (int dj : {0, 2}) {
            const Integer a = x+di, b = y+dj;
            const Integer dot = form[face]*scale + form[(face+1)%3]*a + form[(face+2)%3]*b;
            if (sign == 0) sign = dot >= 0 ? 1 : -1;
            const Integer norm = scale*scale + a*a + b*b;
            if (sign*dot <= 0 || Wide(dot)*dot < Wide(threshold)*threshold*norm) return false;
        }
    }
    return true;
}

struct Cover {
    std::vector<std::vector<Form>> groups;
    std::map<Patch, Bits> cache;
    std::uint64_t leaves = 0;
    int deepest = 0;

    const Bits& mask(const Patch& patch) {
        auto [it, fresh] = cache.try_emplace(patch);
        if (!fresh) return it->second;
        Bits& bits = it->second;
        bits.resize((groups.size()+63)/64);
        for (size_t i=0; i<groups.size(); ++i) {
            if (std::all_of(groups[i].begin(), groups[i].end(),
                            [&](const Form& form){ return admits(form,patch); })) {
                bits[i/64] |= std::uint64_t(1) << (i%64);
            }
        }
        return bits;
    }

    void visit(Patch a, Patch b) {
        const Bits& first = mask(a);
        const Bits& second = mask(b);
        for (size_t i=0; i<first.size(); ++i) {
            if (first[i] & second[i]) {
                ++leaves;
                deepest = std::max(deepest, a[1]+b[1]);
                return;
            }
        }
        if (a[1] > b[1]) std::swap(a,b);
        const auto [face, depth, i, j] = a;
        if (depth >= 12) throw std::runtime_error("uncovered companion-axis patch pair");
        for (int di : {0, 1}) {
            for (int dj : {0, 1}) visit(b, {face,depth+1,2*i+di,2*j+dj});
        }
    }
};

int main() {
    try {
        int count;
        if (!(std::cin>>count) || count<1 || count>200000) throw std::runtime_error("invalid group count");
        Cover cover;
        cover.groups.resize(count);
        for (auto& group : cover.groups) {
            int size;
            if (!(std::cin>>size) || size<1 || size>1000) throw std::runtime_error("invalid group size");
            group.resize(size);
            for (auto& form : group) {
                for (auto& value : form) {
                    if (!(std::cin>>value) || value < -100000000 || value > 100000000)
                        throw std::runtime_error("invalid form entry");
                }
                if (form[3]<0 || form[3]>form[2]) throw std::runtime_error("inadmissible threshold");
            }
        }
        std::string extra;
        if (std::cin>>extra) throw std::runtime_error("unexpected input");
        for (int i=0; i<3; ++i)
            for (int j=0; j<=i; ++j) cover.visit({i,0,0,0},{j,0,0,0});
        std::cout << cover.leaves << " closed pairs, combined depth " << cover.deepest << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
