#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
// Weighted homogeneous ideal membership over F_3.
// A monomial uses six bits per exponent, operation + multiplies monomials.
// The degree bound <64 and strictly positive weights prevent carry.
// Pair stores the bit planes for 1 and -1 in 64 consecutive columns.
constexpr int max_variables = 8;
int W[max_variables], N;
struct alignas(16) Pair {
    U p = 0, n = 0;
};
using Vec = vector<Pair>;
inline size_t bitlen(int n) { return (n + 63) / 64; }
inline int get(const Vec &v, int j) {
    U x = U(1) << (j % 64);
    auto a = v[j / 64];
    return (a.p & x) ? 1 : ((a.n & x) ? 2 : 0);
}
inline void setadd(Vec &v, int j, int b) {
    U x = U(1) << (j % 64);
    auto &a = v[j / 64];
    int t = (get(v, j) + b) % 3;
    a.p = (a.p & ~x) | (t == 1 ? x : 0);
    a.n = (a.n & ~x) | (t == 2 ? x : 0);
}
inline void addraw(Pair *__restrict a, const Pair *__restrict b, int nb, bool neg = false) {
    if (!neg)
        for (int k = 0; k < nb; k++) {
            U p = a[k].p, n = a[k].n, c = b[k].p, d = b[k].n;
            U x = ~(p | n), y = ~(c | d);
            a[k].p = (p & y) | (c & x) | (n & d);
            a[k].n = (n & y) | (d & x) | (p & c);
        }
    else
        for (int k = 0; k < nb; k++) {
            U p = a[k].p, n = a[k].n, c = b[k].n, d = b[k].p;
            U x = ~(p | n), y = ~(c | d);
            a[k].p = (p & y) | (c & x) | (n & d);
            a[k].n = (n & y) | (d & x) | (p & c);
        }
}
inline void addvec(Vec &a, const Vec &b, int c) {
    if (c && !b.empty())
        addraw(a.data(), b.data(), a.size(), c == 2);
}
template <typename F> inline void each(const Vec &v, F f, int start = 0) {
    for (int i = (start / 64); i < int(v.size()); i++) {
        U t = (v[i].p | v[i].n);
        if (i == start / 64)
            t &= (~U(0)) << (start % 64);
        while (t) {
            int k = __builtin_ctzll(t);
            f((i << 6) + k, ((v[i].p >> k) & 1) ? 1 : 2);
            t &= t - 1;
        }
    }
}
// Each stored variable product reduces to a basis element or to a dense vector.
struct Map {
    int free = -1;
    Vec v;
    void addto(Vec &z, int c) const {
        if (free >= 0)
            setadd(z, free, c);
        else
            addvec(z, v, c);
    }
};
struct Gr {
    vector<U> mons;
    unordered_map<U, int> idx;
    vector<Map> maps;
    int size() const { return int(mons.size()); }
    const Map &product(U m) const { return maps.at(idx.at(m)); }
} gr[64];
U var(int i) { return U(1) << (6 * i); }
// A predecessor subtracts one copy of a variable from the encoded monomial.
// Only free columns are retained as the basis in the next degree.
bool retained(U m, int d) {
    const auto &g = gr[d];
    auto it = g.idx.find(m);
    return it != g.idx.end() && g.maps[it->second].free >= 0;
}
struct Overlap {
    U m;
    int i, j;
};
// Pick a subset of the commutativity rows. No assumption that they
// span all relations is needed to certify a zero remainder.
vector<Overlap> select_overlaps(vector<U> &terms, int d) {
    sort(terms.begin(), terms.end());
    terms.erase(unique(terms.begin(), terms.end()), terms.end());
    vector<Overlap> border, critical;
    for (U m : terms) {
        int literal = -1, remaining = 0;
        for (int i = 0; i < N; i++)
            if (m & (63 * var(i))) {
                if (retained(m - var(i), d - W[i]))
                    literal = i;
                else
                    remaining |= 1 << i;
            }
        // Graph on nonretained predecessors. Two vertices are joined
        // if the common predecessor is also nonretained.
        int first = -1;
        while (remaining) {
            int seed = __builtin_ctz(remaining);
            int pending = 1 << seed;
            remaining ^= pending;
            while (pending) {
                int j = __builtin_ctz(pending);
                pending ^= 1 << j;
                for (int i = 0; i < N; i++)
                    if ((remaining & (1 << i)) &&
                        !retained(m - var(j) - var(i), d - W[j] - W[i])) {
                        remaining ^= 1 << i;
                        pending |= 1 << i;
                    }
            }
            // A literal monomial is compared to one reduction. Also
            // compare the first component with each other component.
            if (first < 0) {
                first = seed;
                if (literal >= 0)
                    border.push_back({m, literal, seed});
            } else
                critical.push_back({m, first, seed});
        }
    }
    border.insert(border.end(), critical.begin(), critical.end());
    return border;
}
using Poly = vector<pair<U, int>>;
vector<Poly> polys[64];
// Evaluate an input polynomial by factoring one variable out of each
// term until it is already present in the variable product tables.
Vec reduce(const Poly &p, int d) {
    const Gr &z = gr[d];
    Vec out(bitlen(z.size()));
    if (d == 0) {
        for (auto [m, c] : p) {
            assert(!m);
            setadd(out, 0, c);
        }
        return out;
    }
    Poly q[max_variables];
    for (auto [m, c] : p) {
        auto it = z.idx.find(m);
        if (it != z.idx.end()) {
            z.maps[it->second].addto(out, c);
            continue;
        }
        assert(m);
        int i = __builtin_ctzll(m) / 6;
        q[i].push_back({m - var(i), c});
    }
    for (int i = 0; i < N; i++)
        if (!q[i].empty()) {
            Vec r = reduce(q[i], d - W[i]);
            each(r, [&](int j, int c) { z.product(var(i) + gr[d - W[i]].mons[j]).addto(out, c); });
        }
    return out;
}
int main(int argc, char **argv) {
    bool prune = argc == 2 && !strcmp(argv[1], "--prune");
    if (argc != 1 && !prune)
        return 2;
    int deg, len, bound = 0, count = 0;
    vector<Poly> tests[64];
    if (scanf("%d", &N) != 1 || N < 1 || N > max_variables)
        return 2;
    for (int i = 0; i < N; i++)
        if (scanf("%d", &W[i]) != 1 || W[i] < 1)
            return 2;
    while (scanf("%d%d", &deg, &len) == 2) {
        if (deg == 0 || deg >= 64 || deg <= -64 || len <= 0)
            return 2;
        Poly p;
        for (int i = 0; i < len; i++) {
            unsigned long long a;
            int b;
            if (scanf("%llu%d", &a, &b) != 2 || b < 1 || b > 2 || a >> (6 * N))
                return 2;
            int weight = 0;
            for (int j = 0; j < N; j++)
                weight += W[j] * ((a >> (6 * j)) & 63);
            if (weight != abs(deg))
                return 2;
            p.push_back({a, b});
        }
        if (deg > 0)
            polys[deg].push_back(std::move(p));
        else {
            tests[-deg].push_back(std::move(p));
            bound = max(bound, -deg);
            count++;
        }
    }
    if (!feof(stdin) || !count)
        return 2;
    gr[0].mons = {0};
    gr[0].idx[0] = 0;
    gr[0].maps.emplace_back();
    gr[0].maps[0].free = 0;
    for (int d = 1; d <= bound; d++) {
        auto &z = gr[d];
        // Build the degree d columns x_i*m, identifying equal monomials.
        vector<U> ms;
        for (int i = 0; i < N; i++)
            if (d >= W[i])
                for (auto m : gr[d - W[i]].mons)
                    ms.push_back(m + var(i));
        sort(ms.begin(), ms.end());
        ms.erase(unique(ms.begin(), ms.end()), ms.end());
        int n = ms.size();
        z.maps.resize(n);
        vector<int> id[max_variables];
        for (int j = 0; j < n; j++) {
            z.idx[ms[j]] = j;
            z.maps[j].free = j;
        }
        for (int i = 0; i < N; i++)
            if (d >= W[i])
                for (auto m : gr[d - W[i]].mons)
                    id[i].push_back(z.idx.at(m + var(i)));
        vector<Vec> piv(n);
        Vec row(bitlen(n));
        int rank = 0, nr = 0;
        // Add one relation by ordinary row elimination.
        auto submit = [&]() {
            nr++;
            for (int j = 0; j < (int)row.size(); j++) {
                while (U u = (row[j].p | row[j].n)) {
                    int k = (j << 6) + __builtin_ctzll(u);
                    if (piv[k].empty()) {
                        piv[k] = row;
                        rank++;
                        return;
                    }
                    bool neg = (get(row, k) == get(piv[k], k));
                    addraw(row.data() + j, piv[k].data() + j, row.size() - j, neg);
                }
            }
        };
        // Commutativity gives x_i * NF(x_j*m) - x_j * NF(x_i*m).
        auto compare = [&](int i, const Map &a, int j, const Map &b) {
            fill(row.begin(), row.end(), Pair{});
            if (a.free >= 0)
                setadd(row, id[i][a.free], 1);
            else
                each(a.v, [&](int k, int c) { setadd(row, id[i][k], c); });
            if (b.free >= 0)
                setadd(row, id[j][b.free], 2);
            else
                each(b.v, [&](int k, int c) { setadd(row, id[j][k], 3 - c); });
            submit();
        };
        vector<U> terms;
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                if (d >= W[i] + W[j]) {
                    for (U m : gr[d - W[i] - W[j]].mons) {
                        const Map &a = gr[d - W[i]].product(m + var(j)),
                                  &b = gr[d - W[j]].product(m + var(i));
                        if (a.free >= 0 && b.free >= 0)
                            continue;
                        if (prune)
                            terms.push_back(m + var(i) + var(j));
                        else
                            compare(i, a, j, b);
                    }
                }
        if (prune)
            for (auto [m, i, j] : select_overlaps(terms, d))
                compare(i, gr[d - W[i]].product(m - var(i)),
                        j, gr[d - W[j]].product(m - var(j)));
        // Impose the input generators in their own degree.
        z.mons = ms;
        for (auto &p : polys[d]) {
            row = reduce(p, d);
            submit();
        }
        // Recover maps to the free columns by backward substitution.
        z.mons.clear();
        for (int j = 0; j < n; j++)
            if (piv[j].empty()) {
                z.maps[j].free = z.size();
                z.mons.push_back(ms[j]);
            }
        for (int j = n - 1; j >= 0; j--)
            if (!piv[j].empty()) {
                auto &mp = z.maps[j];
                mp.free = -1;
                mp.v.resize(bitlen(z.size()));
                int mult = 3 - get(piv[j], j);
                each(piv[j], [&](int k, int c) { z.maps[k].addto(mp.v, (mult * c) % 3); }, j + 1);
            }
        printf("degree %d, %d columns, %d rows, rank %d, dimension %d\n", d, n, nr, rank,
               z.size());
        fflush(stdout);
        for (const Poly &test : tests[d]) {
            for (auto v : reduce(test, d))
                if (v.p | v.n) {
                    fprintf(stderr, "Nonzero remainder in degree %d\n", d);
                    return 1;
                }
        }
    }
    printf("Verified %d containments\n", count);
    return 0;
}
