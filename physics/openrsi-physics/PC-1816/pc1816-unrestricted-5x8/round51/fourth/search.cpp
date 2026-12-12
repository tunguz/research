// Four qutrit inputs.  Three bases, then a spanning triple with no
// orthogonalities to the bases.  See PROOF.md for the scope and reductions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
using Words = __uint128_t;
using Slot = uint16_t;  // a subset of twelve Alice rays
using Block = std::array<Slot, 9>;
using Perm = std::array<int, 12>;
inline int size(int x) { return __builtin_popcount(x); }
inline int weight(Words w) {
    return __builtin_popcountll(w) + __builtin_popcountll(w >> 64);
}
inline int first_word(Words w) {
    return uint64_t(w) ? __builtin_ctzll(w) : 64 + __builtin_ctzll(w >> 64);
}

struct SlotSet {
    uint64_t bits[8] = {};
    void add(int k) { bits[k >> 6] |= uint64_t(1) << (k & 63); }
    void intersect(const SlotSet& s) {
        for (int i = 0; i < 8; ++i) bits[i] &= s.bits[i];
    }
    int count() const {
        int c = 0;
        for (auto x : bits) c += __builtin_popcountll(x);
        return c;
    }
};

int orth[12], axis[4096], lowest[4096], number[4096];
Words hit[4096], universe = (Words(1) << 81) - 1;
bool compatible[4096][4096];
std::vector<Slot> slots;
SlotSet can_follow[4096], hits_word[81];
std::vector<Perm> sym;
std::set<Block> processed;
uint64_t calls[5], nodes[5], emitted[5];

Slot apply_perm(Slot a, const Perm& p) {
    Slot b = 0;
    for (int z = a; z; z &= z-1) b |= 1 << p[__builtin_ctz(z)];
    return b;
}

void setup() {
    std::vector<std::array<int,3>> perms;
    std::array<int,3> tri{0,1,2};
    do { perms.push_back(tri); } while (std::next_permutation(tri.begin(),tri.end()));
    for (auto g : perms) for (auto a : perms) for (auto b : perms)
    for (auto c : perms) for (auto d : perms) {
        Perm p;
        for (int i = 0; i < 3; ++i) {
            p[i] = 3*g[0]+a[i]; p[3+i] = 3*g[1]+b[i];
            p[6+i] = 3*g[2]+c[i]; p[9+i] = 9+d[i];
        }
        bool ok = true;
        for (int i = 0; i < 12; ++i)
            if (apply_perm(orth[i],p) != orth[p[i]]) ok = false;
        if (ok) sym.push_back(p);
    }
    for (int a = 1; a < 4096; ++a) {
        if ((a >> 9) == 7) continue;  // final triple spans
        axis[a] = -1;
        bool ok = true;
        for (int i = 0; i < 12; ++i) {
            if (size(a & orth[i]) < 2) continue;
            if (a != orth[i]) ok = false;
            axis[a] = i;
        }
        if (ok) slots.push_back(a);
    }
    if (slots.size() > 512) throw std::length_error("slot count");
    std::sort(slots.begin(), slots.end(), [](int a, int b) {
        return size(a)!=size(b) ? size(a)>size(b) : a<b;
    });
    for (int k = 0; k < int(slots.size()); ++k) {
        int a = slots[k];
        number[a] = k;
        for (int w = 0; w < 81; ++w) {
            int word = 0, v = w;
            for (int i = 0; i < 4; ++i, v/=3) word |= 1 << (3*i+v%3);
            if (a & word) {
                hit[a] |= Words(1) << w;
                hits_word[w].add(k);
            }
        }
        for (int j = 0; j < int(slots.size()); ++j) {
            int b = slots[j];
            if (size(a&b) <= 1) {
                compatible[a][b] = true;
                can_follow[a].add(j);
            }
        }
        lowest[a] = a;
        for (const auto& p : sym)
            lowest[a] = std::min(lowest[a], int(apply_perm(a,p)));
    }
}

// For a small pool, test if one nonorthogonal pair of Alice rays
// hits every possible last slot. This suffices to reject that pool.
bool enough(const SlotSet& pool) {
    int n = pool.count();
    if (n > 12) return true;
    if (n < 2) return false;
    int a[12], k = 0;
    for (int j = 0; j < 8; ++j)
        for (uint64_t x = pool.bits[j]; x; x &= x-1)
            a[k++] = slots[64*j+__builtin_ctzll(x)];
    for (int z = a[0]; z; z &= z-1) {
        int i = __builtin_ctz(z), partners = 4095 ^ orth[i];
        if (i >= 9) partners &= 511 | (1<<i); // last triple: only self known
        for (int c = 1; c < n && partners; ++c)
            if (!(a[c] & (1<<i))) partners &= a[c];
        if (partners) return false;
    }
    return true;
}

void next(int y, Words rem, const std::vector<Slot>& pool, int cap);

struct Search {
    int y, cut, cap;
    Words rem;
    const std::vector<Slot>& pool;
    Block chosen = {};
    Slot sub[10][512];
    int end[10], col[12] = {};
    SlotSet opposite[10];

    Search(int y0, int cut0, int cap0, Words rem0, const std::vector<Slot>& p)
        : y(y0), cut(cut0), cap(cap0), rem(rem0), pool(p) {}
    void emit(int d, Words k) {
        if (y==4) {
            Block ids = chosen;
            std::sort(ids.begin(), ids.end());
            if (processed.count(ids)) return;
            for (const auto& p : sym) {
                Block h = {};
                for (int i = 0; i < d; ++i) h[i] = apply_perm(chosen[i],p);
                std::sort(h.begin(), h.end());
                processed.insert(h);
            }
        }
        ++emitted[y];
        if (k==rem) throw std::runtime_error("candidate cover");
        if (y==1) return;
        std::vector<Slot> rest;
        rest.reserve(pool.size());
        for (Slot a : pool) {
            bool ok = true;
            for (int i = 0; i < d; ++i)
                if (!compatible[a][chosen[i]]) { ok = false; break; }
            if (ok) rest.push_back(a);
        }
        next(y-1,rem^k,rest,weight(k));
    }

    bool valid(int d,int used) const {
        int all = (1<<d)-1;
        for (int z = used; z; z &= z-1) {
            int i = __builtin_ctz(z);
            if (col[i] == all) return false;
            if (size(col[i])==d-1) {
                int a = chosen[__builtin_ctz(all^col[i])];
                if (i<9 ? a!=orth[i] : (a&511)!=0) return false;
            }
            for (int j = 0; j < 12; ++j) {
                if (i>=9 && j>=9) continue;
                int left = size(all ^ (col[i] | col[j]));
                bool edge = (orth[i]>>j)&1;
                if ((!left && !edge) || (left==1 && edge)) return false;
            }
        }
        if (d==3)
            for (int i = 0; i < 3; ++i) {
                int a = axis[chosen[i]];
                if (a>=0 && col[a] != (7^(1<<i))) return false;
            }
        return true;
    }

    void dfs(int d, int start, Words k, int h1, int h2, int h3, int h4, Words lost) {
        ++nodes[y];
        if (y==2 && d) {
            opposite[d] = opposite[d-1];
            opposite[d].intersect(can_follow[chosen[d-1]]);
            for (Words z = lost; z; z &= z-1)
                opposite[d].intersect(hits_word[first_word(z)]);
            if (k!=rem && !enough(opposite[d])) return;
        }
        if (d>=3 && valid(d,h1)) {
            if (weight(k)<=cap) emit(d,k);
            return;  // all extensions cover a subset and use more slots
        }
        if (d==9) return;
        int m = 0;
        if (!d) {
            for (int a : pool) {
                if (y==2) opposite[0].add(number[a]);
                if (weight(k&hit[a])>=cut) sub[0][m++] = a;
            }
        } else {
            for (int i = start; i < end[d-1]; ++i) {
                int a = sub[d-1][i];
                if ((a&h4) || !compatible[a][chosen[d-1]]) continue;
                if (weight(k&hit[a])>=cut) sub[d][m++] = a;
            }
        }
        end[d] = m;
        for (int j = 0; j < m; ++j) {
            int a = sub[d][j];
            if (d==0 && y==4 && lowest[a]!=a) continue;
            for (int z=a; z; z&=z-1) col[__builtin_ctz(z)] |= 1<<d;
            chosen[d]=a;
            dfs(d+1,j+(size(a)>1),k&hit[a],h1|a,h2|(h1&a),h3|(h2&a),h4|(h3&a),k&~hit[a]);
            chosen[d]=0;
            for (int z=a; z; z&=z-1) col[__builtin_ctz(z)] ^= 1<<d;
        }
    }
};

void next(int y, Words rem, const std::vector<Slot>& pool, int cap) {
    ++calls[y];
    int cut = (weight(rem)+y-1)/y;
    if (cap < cut) return;
    Search search{y,cut,cap,rem,pool};
    search.dfs(0,0,rem,0,0,0,0,0);
}
}

int main(int argc,char** argv) {
    if (argc != 13) return 2;
    for (int i = 0; i < 12; ++i) orth[i] = std::atoi(argv[i+1]);
    setup();
    next(4,universe,slots,81);
    std::cout << slots.size() << " " << sym.size();
    for (int i=4; i>=1; --i)
        std::cout << " " << calls[i] << " " << nodes[i] << " " << emitted[i];
    std::cout << std::endl;
}
