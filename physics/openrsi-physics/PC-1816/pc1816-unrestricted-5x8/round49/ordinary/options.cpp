#include <algorithm>

#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using U = unsigned;
using V = vector<U>;
using G = vector<V>;
inline int wt(U x) { return __builtin_popcount(x); }
inline U lo(U x) { return x & -x; }
inline int idx(U x) { return __builtin_ctz(x); }
inline U join(const V &v) {
  U a = 0;
  for (auto x : v)
    a |= x;
  return a;
}
inline bool subset(U a, U b) { return !(a & ~b); }
inline bool blocked(U z, const V &b) {
  for (auto p : b)
    if (subset(p, z))
      return true;
  return false;
}
long long calls = 0, combinations_tested = 0, passed = 0, trials = 0,
          results = 0;
struct Solver {
  string w;
  V a, b, e, f;
  U x, y, all = 0, solo = 0, col[32]{}, groups[5]{};
  V trial[5], words[4];
  int j;
  void parse(string line) {
    istringstream in(line);
    in >> w;
    for (int i = 0; i < 13; i++) {
      U u;
      in >> u;
      a.push_back(u);
      all |= u;
      solo ^= u;
      groups[w[i] - '0'] |= 1u << i;
      for (; u; u &= u - 1)
        col[idx(u)] |= 1u << i;
    }
    string u;
    in >> u;
    while (in >> u && u != ":")
      b.push_back(stoul(u));
    in >> x;
    while (in >> u && u != ":")
      e.push_back(stoul(u));
    in >> y;
    while (in >> u && u != ";")
      f.push_back(stoul(u));
    for (int i = 0; i < 5; i++)
      while (in >> u && u != ";")
        trial[i].push_back(stoul(u));
  }
  void mkwords(int skip) {
    for (int k = 1; k <= 2; k++) {
      V &W = words[k];
      W = {0};
      for (int i = 0; i < 5; i++)
        if (i != skip && !(k >> i & 1)) {
          V T;
          for (U m = groups[i]; m; m &= m - 1)
            for (auto u : W)
              T.push_back(u | a[idx(m)]);
          W.swap(T);
        }
    }
  }
  bool legal(U m) {
    if (m & ~solo)
      return false;
    for (auto v : a)
      if (wt(v & m) > 1)
        return false;
    return true;
  }
  bool valid(const V &B, U X, const V &E, U v) {
    int one = 0;
    bool two = false;
    for (int i = 0; i < int(B.size() + E.size()); i++) {
      U z = i < B.size() ? B[i] & ~X : E[i - B.size()];
      if (!z)
        return false;
      if (wt(z) == 1)
        one++;
      else if (wt(z) == 2 && (z == v || find(a.begin(), a.end(), z) != a.end()))
        two = true;
    }
    return one <= 1 && !(one && two);
  }
  bool paired(const V &B, U X, const V &E, U v) {
    return blocked(v | X, B) || blocked(v, E);
  }
  bool ok(U X, const V &E, U Y, const V &F, U v) {
    U bare = 0;
    for (auto u : E) {
      int n = 0;
      for (auto t : F)
        if (t & u) {
          if (++n > 1)
            return false;
          Y |= u & ~t;
          X |= t & ~u;
          if (wt(u | t) < 3)
            bare += 3 - wt(u | t);
        }
    }
    for (auto u : F) {
      int n = 0;
      for (auto t : E)
        if (t & u && ++n > 1)
          return false;
    }
    return bare <= 1 && !(X & Y) && !(v & all & (X | Y)) && wt(X & v) <= 1 &&
           wt(Y & v) <= 1 && legal(X & all) && legal(Y & all);
  }
  V *W;
  vector<pair<U, V>> options;
  // Extend the x-only or y-only projected cover for this one extra choice.
  void rec(const V &B, U v, U X, V &E, U free, U forbidden) {
    ++calls;
    if (!valid(B, X, E, v))
      return;
    U need = 0;
    int best = 999;
    for (auto w : *W) {
      U t = w | v;
      if (blocked(t | X, B) || blocked(t, E))
        continue;
      int ways = (B.size() + E.size() < 8 ? (1 << wt(t & free)) - 1 : 0);
      for (auto h : B)
        if (subset(h, t | X | (solo & ~forbidden)))
          ways++;
      if (!ways)
        return;
      if (ways < best) {
        need = t;
        best = ways;
      }
    }
    if (!need) {
      options.push_back({X, E});
      return;
    }
    for (auto h : B) {
      U add = h & ~(need | X);
      if (add & forbidden || !legal(X | add))
        continue;
      rec(B, v, X | add, E, free, forbidden);
    }
    if (B.size() + E.size() >= 8)
      return;
    for (U r = free & need, t = r; t; t = (t - 1) & r) {
      E.push_back(t);
      rec(B, v, X, E, free & ~t, forbidden);
      E.pop_back();
    }
  }
  // Orthogonality in the common marginal and the four complete triples.
  void record(const V &B, U v, U X, const V &E, U Y, const V &F) {

    U A[16], P[16] = {};
    for (int i = 0; i < 13; i++)
      A[i] = a[i];
    A[13] = X;
    A[14] = Y;
    A[15] = v;
    for (int i = 0; i < 16; i++)
      for (int k = 0; k < i; k++) {
        bool z = blocked(A[i] | A[k], B);
        if (i == 13 || k == 13)
          z |= blocked(A[i == 13 ? k : i], E);
        if (i == 14 || k == 14)
          z |= blocked(A[i == 14 ? k : i], F);
        if (z) {
          // E and F overlaps below use only ordinary incidences.
          if (i == 14 && k == 13)
            continue;
          if ((k == 13 || i == 13)) {
            for (U t : E)
              if (wt(t & ~A[k == 13 ? i : k]) == 1)
                return;
          }
          if ((k == 14 || i == 14)) {
            for (U t : F)
              if (wt(t & ~A[k == 14 ? i : k]) == 1)
                return;
          }
          if ((i < 13 || i == 15) && k < 13)
            for (U t : B)
              if (wt(t & ~(A[i] | A[k])) == 1)
                return;
          P[i] |= 1u << k;
          P[k] |= 1u << i;
        }
      }
    for (int i = 0; i < 16; i++) {
      for (int k = 0; k < i; k++)
        if (wt(P[i] & P[k]) > 1)
          return;
      int dbl = 0;
      for (int l = 0; l < 5; l++)
        if (l != j) {
          U t = groups[l] | (l < 2 ? 1u << (13 + l) : 0);
          if (subset(t, P[i]))
            return;
          if (wt(t & P[i]) == 2 && ++dbl > 1)
            return;
        }
      if (wt(P[i]) > 2)
        for (U z = all; z; z &= z - 1) {
          U c = col[idx(z)] | ((X & lo(z)) ? 8192 : 0) |
                ((Y & lo(z)) ? 16384 : 0) | ((v & lo(z)) ? 32768 : 0);
          if (wt(c & P[i]) >= 2)
            return;
        }
    }
    ++passed;
    G extra;
    for (U h : B)
      if (h & (X ^ x))
        extra.push_back({1, h & ~X});
    for (U h : B)
      if (h & (Y ^ y))
        extra.push_back({2, h & ~Y});
    for (U h : E)
      if (find(e.begin(), e.end(), h) == e.end())
        extra.push_back({1, h});
    for (U h : F)
      if (find(f.begin(), f.end(), h) == f.end())
        extra.push_back({2, h});
    sort(extra.begin(), extra.end());
    types.insert({v, extra});
  }
  set<pair<U, G>> types;
  void expand(const V &B, U v) {
    U free = (all | v) & ~join(B);
    options.clear();
    W = words + 1;
    rec(B, v, x, e, free & ~join(e), y | v);
    auto L = std::move(options);
    options.clear();
    W = words + 2;
    rec(B, v, y, f, free & ~join(f), x | v);
    for (auto &[X, E] : L)
      for (auto &[Y, F] : options) {
        ++combinations_tested;
        if (!ok(X, E, Y, F, v))
          continue;
        bool fine = true;
        for (int k = 0; k < 2; k++) {
          U p = k ? Y : X;
          auto &T = k ? F : E;
          for (int i = 0; i < 5; i++)
            if (i != j && i != k) {
              bool all = true;
              for (U t = groups[i]; t; t &= t - 1)
                if (!paired(B, p, T, a[idx(t)]))
                  all = false;
              if (all && i >= 2)
                fine = false;
            }
        }
        if (fine)
          record(B, v, X, E, Y, F);
      }
  }
  void analyze(string input) {
    if (!all || all >= (1u << 30) || w.size() != 13)
      throw range_error("bad ordinary graph");
    U HIGH = 1u << (32 - __builtin_clz(all));
    for (j = 2; j < 5; j++)
      if (trial[j].size()) {
        types.clear();
        mkwords(j);
        for (U u : trial[j]) {
          U v = u | (((1u << (2 - wt(u))) - 1) * HIGH);

          expand(b, v);
        }
        trials++;
        if (types.empty())
          continue;
        cout << input.substr(0, input.find(';')) << "; " << j;
        for (auto &[v, S] : types) {
          cout << " ; " << v;
          for (auto &c : S)
            cout << ' ' << c[0] << ' ' << c[1];
        }
        cout << '\n';
        results++;
      }
  }
};
int main() {
  string line;
  while (getline(cin, line)) {
    Solver s;
    s.parse(line);
    s.analyze(line);
  }
  cerr << calls << ' ' << combinations_tested << ' ' << passed << ' ' << trials
       << ' ' << results << '\n';
}
