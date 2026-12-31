// Explicit F_3 cofactors for the cyclic certificates in generate_cycle_finite.py.
// Adapted from the repository's 29 December reversal review,
// research/review-2026-12-29-referees/B/b4_certify.cpp.
//
// The Python generator rechecks every coefficient of the identities over F_3.
// Only the polynomial data enter the separate formal verification.
// Method.  In each weighted degree d keep the standard monomials B_d and rules rho_m = m - NF(m).
// Relations tried in degree d are the reduced generators of degree d and differences
// x_i NF(t/x_i) - x_j NF(t/x_j); they are put into reduced row echelon form [R | I] -> [E | T]
// by blocked elimination (tables of 81 combinations, 8 threads), so every rule is an explicit
// combination T of the relations.  If NF(tau0^k) = 0 the combination is propagated from degree
// deg(tau0^k) down to degree 1 (reverse mode), which leaves only the generators.
//
// Usage: cycle_cofactors <generator file> <base file> <kmin> <kmax> <cofactor output> [threads] [perm]
//   generator file: solver format of the project (a trailing negative-degree query is ignored)
//   base file:      one polynomial "deg count" then "code coef" lines
//   kmin..kmax:     first k in this range that is a member is certified
//   perm:           optional permutation of the variables, e.g. 01234567 (elimination order)
// Build: c++ -std=c++17 -O3 -march=native cycle_cofactors.cpp -o cycle_cofactors
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint64_t u64;
static int NV, WT[8], THREADS = 8;
static void die(const char *s) { fprintf(stderr, "FATAL %s\n", s); exit(3); }
#define CHECK(x) do { if (!(x)) die(#x); } while (0)
struct Tr { u64 p, n; };
// a += b over F_3, one trit per bit position, (p,n) = (is 1, is 2)
static inline void axpy1(Tr *__restrict a, const Tr *__restrict b, size_t len) {
    for (size_t k = 0; k < len; k++) {
        u64 t = (a[k].p | b[k].n) ^ (a[k].n | b[k].p);
        u64 rp = (a[k].n | b[k].n) ^ t, rn = (a[k].p | b[k].p) ^ t;
        a[k].p = rp; a[k].n = rn;
    }
}
static inline void axpy2(Tr *__restrict a, const Tr *__restrict b, size_t len) {  // a -= b
    for (size_t k = 0; k < len; k++) {
        u64 bp = b[k].n, bn = b[k].p;
        u64 t = (a[k].p | bn) ^ (a[k].n | bp);
        u64 rp = (a[k].n | bn) ^ t, rn = (a[k].p | bp) ^ t;
        a[k].p = rp; a[k].n = rn;
    }
}
static inline void axpy(Tr *a, const Tr *b, size_t len, int c) { if (c == 1) axpy1(a, b, len); else if (c == 2) axpy2(a, b, len); }
struct Mat {  // dense trit matrix
    size_t r = 0, c = 0, w = 0;
    vector<Tr> v;
    void init(size_t R, size_t C) { r = R; c = C; w = (C + 63) / 64; v.assign(R * w, Tr{0, 0}); }
    Tr *row(size_t i) { return v.data() + i * w; }
    const Tr *row(size_t i) const { return v.data() + i * w; }
    int get(size_t i, size_t j) const { const Tr &t = row(i)[j >> 6]; return ((t.p >> (j & 63)) & 1) | (((t.n >> (j & 63)) & 1) << 1); }
    void add(size_t i, size_t j, int c) {
        Tr &t = row(i)[j >> 6]; u64 b = u64(1) << (j & 63);
        int o = (t.p & b) ? 1 : (t.n & b) ? 2 : 0; o = (o + c) % 3;
        t.p &= ~b; t.n &= ~b; if (o == 1) t.p |= b; else if (o == 2) t.n |= b;
    }
};
template <class F> static void eachtrit(const Tr *v, size_t w, F f) {
    for (size_t k = 0; k < w; k++) { u64 t = v[k].p | v[k].n; while (t) { int b = __builtin_ctzll(t); f((k << 6) + b, ((v[k].p >> b) & 1) ? 1 : 2); t &= t - 1; } }
}
static void parallel(size_t n, const function<void(size_t, size_t)> &f, size_t chunk) {
    if (n <= chunk || THREADS == 1) { if (n) f(0, n); return; }
    atomic<size_t> next(0); vector<thread> th;
    for (int t = 0; t < THREADS; t++) th.emplace_back([&] { for (;;) { size_t a = next.fetch_add(chunk); if (a >= n) break; f(a, min(n, a + chunk)); } });
    for (auto &t : th) t.join();
}
// Reduced row echelon form of the first ncol columns of M, all operations applied to the full
// width.  Returns pivot (column, row) pairs in increasing column order; pivots are 1.
static vector<pair<int, int>> rref(Mat &M, size_t ncol) {
    vector<pair<int, int>> piv; vector<char> used(M.r, 0);
    size_t R = M.r; vector<Tr> a(R), C(R);
    for (size_t w0 = 0; w0 * 64 < ncol; w0++) {
        int top = int(min<size_t>(64, ncol - w0 * 64));
        for (size_t i = 0; i < R; i++) { a[i] = M.row(i)[w0]; C[i] = Tr{0, 0}; }
        vector<int> prow; size_t len = M.w - w0;
        for (int c = 0; c < top; c++) {
            u64 b = u64(1) << c; size_t s = R;
            for (size_t i = 0; i < R; i++) if (!used[i] && ((a[i].p | a[i].n) & b)) { s = i; break; }
            if (s == R) continue;
            Tr *ps = M.row(s) + w0;
            for (size_t j = 0; j < prow.size(); j++) { int cc = ((C[s].p >> j) & 1) ? 1 : ((C[s].n >> j) & 1) ? 2 : 0; if (cc) axpy(ps, M.row(prow[j]) + w0, len, cc); }
            C[s] = Tr{0, 0};
            if (ps[0].n & b) for (size_t k = 0; k < len; k++) swap(ps[k].p, ps[k].n);
            CHECK(ps[0].p & b);
            used[s] = 1; int j = int(prow.size()); prow.push_back(int(s)); a[s] = ps[0];
            // NOTE: rows of earlier pivots of this window keep their frozen contents until the window is flushed
            for (size_t i = 0; i < R; i++) if (i != s) {
                int v = (a[i].p & b) ? 1 : (a[i].n & b) ? 2 : 0;
                if (v) { axpy(&a[i], ps, 1, 3 - v); if (v == 1) C[i].n |= u64(1) << j; else C[i].p |= u64(1) << j; }
            }
            piv.push_back({int(w0 * 64 + c), int(s)});
        }
        size_t np = prow.size(); if (!np) continue;
        size_t ng = (np + 3) / 4; vector<Tr> frozen(np * len);
        for (size_t j = 0; j < np; j++) memcpy(&frozen[j * len], M.row(prow[j]) + w0, len * sizeof(Tr));
        vector<Tr> tab(ng * 81 * len, Tr{0, 0});
        parallel(ng, [&](size_t x, size_t y) { for (size_t g = x; g < y; g++) for (int v = 1; v < 81; v++) {
            int q = 0, pw = 1; while (v >= pw * 3) { pw *= 3; q++; }
            Tr *dst = &tab[(g * 81 + v) * len]; int rest = v - pw * (v / pw);
            memcpy(dst, &tab[(g * 81 + rest) * len], len * sizeof(Tr));
            if (4 * g + q < np) axpy(dst, &frozen[(4 * g + q) * len], len, v / pw); } }, 1);
        parallel(R, [&](size_t x, size_t y) { for (size_t i = x; i < y; i++) { if (!(C[i].p | C[i].n)) continue; for (size_t g = 0; g < ng; g++) {
            int v = 0, pw = 1; for (int q = 0; q < 4; q++, pw *= 3) { size_t j = 4 * g + q; if (j < 64) v += pw * (int((C[i].p >> j) & 1) + 2 * int((C[i].n >> j) & 1)); }
            if (v) axpy1(M.row(i) + w0, &tab[(g * 81 + v) * len], len); } } }, 64);
    }
    return piv;
}
typedef vector<pair<u64, int>> Poly;
struct Rel { int gen; u64 t; int i, j; };  // gen >= 0: reduced generator; else x_i NF(t/x_i) - x_j NF(t/x_j)
struct Deg {
    vector<u64> K, B; unordered_map<u64, int> ix; vector<int> fr, ru;  // per column: free index / rule index
    Mat NF, T; vector<Rel> rel; vector<int> up[8];
} G[64];
static inline u64 X(int i) { return u64(1) << (6 * i); }
static inline int ex(u64 m, int i) { return int((m >> (6 * i)) & 63); }
static int wdeg(u64 m) { int s = 0; for (int i = 0; i < NV; i++) s += WT[i] * ex(m, i); return s; }
struct Record { u64 u; int e, rule, c; };
// p = result + sum coef * u * rho_{e,rule}.  top: result in columns K_d, no rule of degree d used.
static void reduce_rec(const Poly &p, int d, u64 u, bool top, vector<Tr> &out, vector<Record> *rec) {
    Deg &g = G[d]; out.assign(((top ? g.K.size() : g.B.size()) + 63) / 64, Tr{0, 0});
    auto put = [&](size_t j, int c) { Tr &t = out[j >> 6]; u64 b = u64(1) << (j & 63); int o = (t.p & b) ? 1 : (t.n & b) ? 2 : 0; o = (o + c) % 3; t.p &= ~b; t.n &= ~b; if (o == 1) t.p |= b; else if (o == 2) t.n |= b; };
    auto col = [&](int k, int c) { if (top) put(k, c); else if (g.fr[k] >= 0) put(g.fr[k], c); else { axpy(out.data(), g.NF.row(g.ru[k]), out.size(), c); if (rec) rec->push_back({u, d, g.ru[k], c}); } };
    if (d == 0) { for (auto &t : p) { CHECK(!t.first); put(0, t.second); } return; }
    Poly q[8];
    for (auto &t : p) { auto it = g.ix.find(t.first); if (it != g.ix.end()) { col(it->second, t.second); continue; }
        int i = NV - 1; while (!ex(t.first, i)) i--; q[i].push_back({t.first - X(i), t.second}); }
    for (int i = 0; i < NV; i++) if (!q[i].empty()) { vector<Tr> r; reduce_rec(q[i], d - WT[i], u + X(i), false, r, rec); eachtrit(r.data(), r.size(), [&](size_t b, int c) { col(G[d - WT[i]].up[i][b], c); }); }
}
static vector<u64> monos[64]; static unordered_map<u64, uint32_t> mix[64];
static void build_monos(int D) {
    for (int d = 0; d <= D; d++) if (monos[d].empty()) {
        function<void(int, int, u64)> go = [&](int i, int left, u64 m) { if (i == NV) { if (!left) monos[d].push_back(m); return; } for (int e = 0; e * WT[i] <= left; e++) go(i + 1, left - e * WT[i], m + e * X(i)); };
        go(0, d, 0); sort(monos[d].begin(), monos[d].end()); mix[d].reserve(monos[d].size() * 2); for (size_t j = 0; j < monos[d].size(); j++) mix[d][monos[d][j]] = uint32_t(j); }
}
static bool readpoly(FILE *f, int &deg, Poly &p) { int len; if (fscanf(f, "%d%d", &deg, &len) != 2) return false; p.clear(); for (int k = 0; k < len; k++) { unsigned long long m; int c; CHECK(fscanf(f, "%llu%d", &m, &c) == 2); CHECK(c == 1 || c == 2); p.push_back({m, c}); } return true; }
int main(int argc, char **argv) {
    CHECK(argc >= 6); int kmin = atoi(argv[3]), kmax = atoi(argv[4]); if (argc > 6) THREADS = atoi(argv[6]);
    FILE *f = fopen(argv[1], "r"); CHECK(f); CHECK(fscanf(f, "%d", &NV) == 1); CHECK(NV <= 8); int w0[8]; for (int i = 0; i < NV; i++) CHECK(fscanf(f, "%d", &w0[i]) == 1);
    int perm[8]; for (int i = 0; i < NV; i++) perm[i] = argc > 7 ? argv[7][i] - '0' : i;  // new position of old variable i
    for (int i = 0; i < NV; i++) WT[perm[i]] = w0[i];
    auto enc = [&](Poly &p) { for (auto &t : p) { u64 m = 0; for (int i = 0; i < NV; i++) m += u64(ex(t.first, i)) << (6 * perm[i]); t.first = m; } };
    auto dec = [&](u64 m) { u64 o = 0; for (int i = 0; i < NV; i++) o += u64(ex(m, perm[i])) << (6 * i); return o; };
    vector<Poly> gen; vector<int> gd; int deg; Poly p;
    while (readpoly(f, deg, p)) if (deg > 0) { enc(p); for (auto &t : p) CHECK(wdeg(t.first) == deg); gen.push_back(p); gd.push_back(deg); }
    fclose(f); f = fopen(argv[2], "r"); CHECK(f); Poly base; int bd; CHECK(readpoly(f, bd, base)); bd = abs(bd); enc(base); fclose(f);
    auto mulp = [&](const Poly &a, const Poly &b) { unordered_map<u64, int> h; for (auto &x : a) for (auto &y : b) h[x.first + y.first] += x.second * y.second; Poly r; for (auto &t : h) if (t.second % 3) r.push_back({t.first, t.second % 3}); return r; };
    G[0].K = G[0].B = {0}; G[0].ix[0] = 0; G[0].fr = {0}; G[0].ru = {-1};
    auto t0 = chrono::steady_clock::now(); auto secs = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    Poly power = {{0, 1}}; int k = 0; Poly target; int D = -1; vector<Record> trec;
    for (int d = 1; d <= kmax * bd && D < 0; d++) {
        CHECK(d < 64); Deg &g = G[d];
        for (int i = 0; i < NV; i++) if (d >= WT[i]) for (u64 m : G[d - WT[i]].B) g.K.push_back(m + X(i));
        sort(g.K.begin(), g.K.end()); g.K.erase(unique(g.K.begin(), g.K.end()), g.K.end());
        size_t n = g.K.size(); for (size_t j = 0; j < n; j++) g.ix[g.K[j]] = int(j);
        for (int i = 0; i < NV; i++) if (d >= WT[i]) for (u64 m : G[d - WT[i]].B) G[d - WT[i]].up[i].push_back(g.ix.at(m + X(i)));
        // candidate products t = x_i * (non-free column of degree d - w_i)
        vector<u64> ts; for (int i = 0; i < NV; i++) if (d >= WT[i]) { Deg &h = G[d - WT[i]]; for (size_t j = 0; j < h.K.size(); j++) if (h.ru[j] >= 0) ts.push_back(h.K[j] + X(i)); }
        sort(ts.begin(), ts.end()); ts.erase(unique(ts.begin(), ts.end()), ts.end());
        auto isfree = [&](u64 m, int e) { auto it = G[e].ix.find(m); return it != G[e].ix.end() && G[e].fr[it->second] >= 0; };
        for (u64 t : ts) {  // one comparison per extra component of the graph on predecessors
            // vertices: all variables dividing t; only those whose predecessor is a column can be compared
            int v[8], c = 0, comp[8]; bool fr[8], in[8];
            for (int i = 0; i < NV; i++) if (ex(t, i)) { in[c] = G[d - WT[i]].ix.count(t - X(i)); fr[c] = in[c] && isfree(t - X(i), d - WT[i]); comp[c] = c; v[c++] = i; }
            function<int(int)> root = [&](int x) { return comp[x] == x ? x : root(comp[x]); };
            for (int x = 0; x < c; x++) for (int y = x + 1; y < c; y++) { bool join = (fr[x] && fr[y]) || (!fr[x] && !fr[y] && !isfree(t - X(v[x]) - X(v[y]), d - WT[v[x]] - WT[v[y]])); if (join) comp[root(y)] = root(x); }
            int first = -1; bool done[8] = {};
            for (int x = 0; x < c; x++) if (in[x] && !done[root(x)]) { done[root(x)] = true; if (first < 0) first = x; else g.rel.push_back({-1, t, v[first], v[x]}); }
        }
        for (size_t a = 0; a < gen.size(); a++) if (gd[a] == d) g.rel.push_back({int(a), 0, 0, 0});
        size_t nr = g.rel.size(); Mat M; size_t wn = (n + 63) / 64; M.init(nr, wn * 64 + nr);
        parallel(nr, [&](size_t x, size_t y) { for (size_t r = x; r < y; r++) { Rel &e = g.rel[r]; M.add(r, wn * 64 + r, 1);
            if (e.gen >= 0) { vector<Tr> o; reduce_rec(gen[e.gen], d, 0, true, o, nullptr); memcpy(M.row(r), o.data(), o.size() * sizeof(Tr)); continue; }
            for (int s = 0; s < 2; s++) { int i = s ? e.j : e.i, c = s ? 2 : 1; Deg &h = G[d - WT[i]]; int q = h.ix.at(e.t - X(i));
                if (h.fr[q] >= 0) M.add(r, h.up[i][h.fr[q]], c); else eachtrit(h.NF.row(h.ru[q]), h.NF.w, [&](size_t b, int cc) { M.add(r, h.up[i][b], cc * c % 3); }); } } }, 16);
        auto piv = rref(M, n); size_t rk = piv.size();
        g.fr.assign(n, -1); g.ru.assign(n, -1); for (size_t a = 0; a < rk; a++) g.ru[piv[a].first] = int(a);
        for (size_t j = 0; j < n; j++) if (g.ru[j] < 0) { g.fr[j] = int(g.B.size()); g.B.push_back(g.K[j]); }
        g.NF.init(rk, g.B.size()); g.T.init(rk, nr);
        parallel(rk, [&](size_t x, size_t y) { for (size_t a = x; a < y; a++) { const Tr *r = M.row(piv[a].second); eachtrit(r, wn, [&](size_t j, int c) { if (int(j) == piv[a].first) CHECK(c == 1); else { CHECK(g.fr[j] >= 0); g.NF.add(a, g.fr[j], 3 - c); } }); if (nr) memcpy(g.T.row(a), r + wn, g.T.w * sizeof(Tr)); } }, 16);
        printf("degree %d, %zu columns, %zu rows, rank %zu, dimension %zu  [%.0fs]\n", d, n, nr, rk, g.B.size(), secs()); fflush(stdout);
        if (d % bd == 0) { k = d / bd; power = mulp(power, base); if (k >= kmin) { vector<Tr> o; trec.clear(); reduce_rec(power, d, 0, false, o, &trec); bool zero = true; for (auto &t : o) if (t.p | t.n) zero = false; printf("base^%d %s (degree %d)\n", k, zero ? "IS A MEMBER" : "is not reduced to zero", d); fflush(stdout); if (zero) { D = d; target = power; } } }
    }
    if (D < 0) { printf("NO MEMBERSHIP FOUND\n"); return 1; }
    // reverse mode: tau = sum_d sum_rule Dm[d][mono][rule] * mono * rho + sum c_g * g
    build_monos(D); vector<Mat> Dm(D + 1); vector<vector<uint8_t>> cof(gen.size());
    for (int d = 1; d <= D; d++) Dm[d].init(monos[D - d].size(), G[d].NF.r);
    for (size_t a = 0; a < gen.size(); a++) if (gd[a] <= D) cof[a].assign(monos[D - gd[a]].size(), 0);
    for (auto &r : trec) Dm[r.e].add(mix[D - r.e].at(r.u), r.rule, r.c);
    for (int d = D; d >= 1; d--) {
        Deg &g = G[d]; size_t rk = g.NF.r, nr = g.rel.size(), nm = monos[D - d].size(); if (!rk) continue;
        Mat S; S.init(nm, nr); size_t ng = (rk + 3) / 4;
        // S = Dm[d] * T with tables of 81 combinations, processed in blocks of table groups
        for (size_t g0 = 0; g0 < ng; g0 += 64) { size_t g1 = min(ng, g0 + 64); vector<Tr> tab((g1 - g0) * 81 * S.w, Tr{0, 0});
            parallel(g1 - g0, [&](size_t x, size_t y) { for (size_t q = x; q < y; q++) for (int v = 1; v < 81; v++) { int z = 0, pw = 1; while (v >= pw * 3) { pw *= 3; z++; } Tr *dst = &tab[(q * 81 + v) * S.w]; memcpy(dst, &tab[(q * 81 + v % pw) * S.w], S.w * sizeof(Tr)); size_t row = 4 * (g0 + q) + z; if (row < rk) axpy(dst, g.T.row(row), S.w, v / pw); } }, 1);
            parallel(nm, [&](size_t x, size_t y) { for (size_t m = x; m < y; m++) for (size_t q = g0; q < g1; q++) { int v = 0, pw = 1; for (int z = 0; z < 4; z++, pw *= 3) if (4 * q + z < rk) v += pw * Dm[d].get(m, 4 * q + z); if (v) axpy1(S.row(m), &tab[((q - g0) * 81 + v) * S.w], S.w); } }, 64); }
        Dm[d] = Mat();
        // distribute to lower degrees
        struct Dest { int e, i, rule, sign; }; vector<Dest> dst[2]; dst[0].resize(nr); dst[1].resize(nr);
        for (size_t r = 0; r < nr; r++) for (int s = 0; s < 2; s++) { Rel &e = g.rel[r]; if (e.gen >= 0) { dst[s][r] = {-1, 0, 0, 0}; continue; } int i = s ? e.j : e.i; Deg &h = G[d - WT[i]]; int q = h.ix.at(e.t - X(i)); dst[s][r] = {h.ru[q] >= 0 ? d - WT[i] : -1, i, h.ru[q], s ? 1 : 2}; }
        for (size_t m = 0; m < nm; m++) { uint32_t to[8]; for (int i = 0; i < NV; i++) if (WT[i] <= d) to[i] = mix[D - d + WT[i]].at(monos[D - d][m] + X(i));
            eachtrit(S.row(m), S.w, [&](size_t r, int c) { if (g.rel[r].gen >= 0) { uint8_t &z = cof[g.rel[r].gen][m]; z = (z + c) % 3; return; } for (int s = 0; s < 2; s++) { Dest &q = dst[s][r]; if (q.e >= 0) Dm[q.e].add(to[q.i], q.rule, c * q.sign % 3); } }); }
        for (size_t r = 0; r < nr; r++) if (g.rel[r].gen >= 0) {  // generator row = g - sum rec: subtract c_g * rec
            int a = g.rel[r].gen; vector<Tr> o; vector<Record> rec; reduce_rec(gen[a], d, 0, true, o, &rec); map<int, Mat> W;
            for (auto &q : rec) { Mat &w = W[q.e]; if (!w.r) w.init(monos[d - q.e].size(), G[q.e].NF.r); w.add(mix[d - q.e].at(q.u), q.rule, q.c); }
            for (auto &kv : W) { int e = kv.first; Mat &w = kv.second; for (size_t u = 0; u < w.r; u++) { bool any = false; for (size_t z = 0; z < w.w; z++) if (w.row(u)[z].p | w.row(u)[z].n) any = true; if (!any) continue;
                for (size_t m = 0; m < nm; m++) { int c = S.get(m, r); if (c) axpy(Dm[e].row(mix[D - e].at(monos[D - d][m] + monos[d - e][u])), w.row(u), w.w, 3 - c); } } } }
        g.T = Mat();
        printf("reverse degree %d done, %zu multiplier monomials x %zu rows [%.0fs]\n", d, nm, nr, secs()); fflush(stdout);
    }
    FILE *o = fopen(argv[5], "w"); CHECK(o);
    fprintf(o, "%d", NV); for (int i = 0; i < NV; i++) fprintf(o, " %d", w0[i]); fprintf(o, "\n%d %d\n", k, D);
    size_t total = 0; for (size_t a = 0; a < gen.size(); a++) { size_t c = 0; for (auto z : cof[a]) c += z != 0; total += c; fprintf(o, "%zu %d %zu\n", a, D - gd[a], c); for (size_t m = 0; m < cof[a].size(); m++) if (cof[a][m]) fprintf(o, "%llu %d\n", (unsigned long long)dec(monos[D - gd[a]][m]), cof[a][m]); printf("cofactor of generator %zu (degree %d): degree %d, %zu terms\n", a, gd[a], D - gd[a], c); }
    fclose(o); printf("CERTIFICATE WRITTEN: base^%d, degree %d, %zu cofactor terms [%.0fs] (to be verified separately)\n", k, D, total, secs());
    return 0;
}
