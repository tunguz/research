// Choose one extra answer on each of the two enlarged ordinary inputs.
// Cover the words containing just one hub. See PROOF.md.
#include <algorithm>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <tuple>
#include <utility>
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
long long nodes[5]{};
struct Solver {
  string w;
  V a, b, e, f;
  U x, y, all = 0, solo = 0, col[32]{}, groups[5]{};
  V trial[5], words[4];
  int extra[2];
  U V0, V1;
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
  void mkwords() {
    for (int k = 1; k < 3; k++) {
      V &W = words[k];
      W = {0};
      for (int i = 0; i < 5; i++)
        if (!(k >> i & 1)) {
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
  bool valid(const V &B, U X, const V &E) {
    int one = 0;
    bool two = false;
    for (int i = 0; i < int(B.size() + E.size()); i++) {
      U z = i < int(B.size()) ? B[i] & ~X : E[i - B.size()];
      if (!z)
        return false;
      if (wt(z) == 1)
        one++;
      else if (wt(z) == 2 && (find(a.begin(), a.end(), z) != a.end()))
        two = true;
    }
    return one <= 1 && !(one && two);
  }
  bool paired(const V &B, U X, const V &E, U v) {
    return blocked(v | X, B) || blocked(v, E);
  }
  bool ok(U X, const V &E, U Y, const V &F) {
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
    return bare <= 1 && !(X & Y) && legal(X) && legal(Y);
  }
  V *W;
  vector<pair<U, V>> options;
  // Branch on a missing word. Extend marks in b or add a new exact residual.
  void rec(const V &B, U X, V &E, U free, U forbidden) {
    ++nodes[0];
    if (!valid(B, X, E))
      return;
    U need = 0;
    int best = 999;
    for (auto w : *W) {
      U t = w;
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
      rec(B, X | add, E, free, forbidden);
    }
    if (B.size() + E.size() >= 8)
      return;
    for (U r = free & need, t = r; t; t = (t - 1) & r) {
      E.push_back(t);
      rec(B, X, E, free & ~t, forbidden);
      E.pop_back();
    }
  }
  // Compute forced G-orthogonality on all seventeen Alice positions.
  void record(const V &B, U X, const V &E, U Y, const V &F) {

    U A[17], P[17] = {};
    for (int i = 0; i < 13; i++)
      A[i] = a[i];
    A[13] = X;
    A[14] = Y;
    A[15] = V0;
    A[16] = V1;
    for (int i = 0; i < 17; i++)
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
          if ((i < 13 || i >= 15) && (k < 13 || k >= 15))
            for (U t : B)
              if (wt(t & ~(A[i] | A[k])) == 1)
                return;
          P[i] |= 1u << k;
          P[k] |= 1u << i;
        }
      }
    for (int i = 0; i < 17; i++) {
      for (int k = 0; k < i; k++)
        if (wt(P[i] & P[k]) > 1)
          return;
      int dbl = 0;
      for (int l = 0; l < 5; l++)
        if (l != extra[0] && l != extra[1]) {
          U t = groups[l] | (l < 2 ? 1u << (13 + l) : 0);
          if (subset(t, P[i]))
            return;
          if (wt(t & P[i]) == 2 && ++dbl > 1)
            return;
        }
      if (wt(P[i]) > 2)
        for (U z = all; z; z &= z - 1) {
          U c = col[idx(z)] | ((X & lo(z)) ? 8192 : 0) |
                ((Y & lo(z)) ? 16384 : 0);
          if (wt(c & P[i]) >= 2)
            return;
        }
    }
    ++nodes[3];
    G additions;
    additions.push_back({1, X});
    additions.push_back({2, Y});
    for (U h : E)
      if (find(e.begin(), e.end(), h) == e.end())
        additions.push_back({1, h});
    for (U h : F)
      if (find(f.begin(), f.end(), h) == f.end())
        additions.push_back({2, h});
    sort(additions.begin(), additions.end());
    types.insert({V0, V1, additions});
  }
  set<tuple<U, U, G>> types;
  void expand(const V &B) {
    U free = all & ~join(B);
    options.clear();
    W = words + 1;
    rec(B, x, e, free & ~join(e), y);
    auto L = std::move(options);
    options.clear();
    W = words + 2;
    rec(B, y, f, free & ~join(f), x);
    for (auto &[X, E] : L)
      for (auto &[Y, F] : options) {
        ++nodes[1];
        if (!ok(X, E, Y, F))
          continue;
        bool fine = true;
        for (int k = 0; k < 2; k++) {
          U p = k ? Y : X;
          auto &T = k ? F : E;
          for (int i = 0; i < 5; i++)
            if (i != extra[0] && i != extra[1] && i != k) {
              bool all = true;
              for (U t = groups[i]; t; t &= t - 1)
                if (!paired(B, p, T, a[idx(t)]))
                  all = false;
              if (all && i >= 2)
                fine = false;
            }
        }
        if (fine)
          record(B, X, E, Y, F);
      }
  }
  void analyze(string input) {
    if (!all || all >= (1u << 28))
      throw range_error("position mask overflow");
    U HIGH = 1u << (32 - __builtin_clz(all));
    int n = 0;
    for (int t = 2; t < 5; t++)
      if (trial[t].size()) {
        if (n == 2)
          throw range_error("extras");
        extra[n++] = t;
      }
    if (n != 2)
      return;
    cout << input.substr(0, input.find(';'));

    // Each new row has at most two positions. Fresh positions can overlap once.
    for (U v : trial[extra[0]])
      for (U w : trial[extra[1]])
        if (!(v & w)) {
          for (int share = 0; share <= int(wt(v) < 2 && wt(w) < 2); share++) {
            V0 = v | (((1u << (2 - wt(v))) - 1) * HIGH);
            V1 = w | (((1u << (2 - wt(w))) - 1) * HIGH * 4);
            if (share)
              V1 ^= (4 * HIGH) | HIGH;
            U old = all, os = solo;
            a.push_back(V0);
            a.push_back(V1);
            groups[extra[0]] |= 8192;
            groups[extra[1]] |= 16384;
            all |= V0 | V1;
            solo ^= V0 ^ V1;
            for (U z = V0; z; z &= z - 1)
              col[idx(z)] |= 32768;
            for (U z = V1; z; z &= z - 1)
              col[idx(z)] |= 65536;
            mkwords();
            expand(b);
            a.pop_back();
            a.pop_back();
            all = old;
            solo = os;
            groups[extra[0]] ^= 8192;
            groups[extra[1]] ^= 16384;
            for (U z = V0 | V1; z; z &= z - 1)
              col[idx(z)] &= 8191;
          }
        }
    cout << " | " << extra[0] << " " << extra[1];
    for (auto &[v, w, S] : types) {
      cout << " ; " << v << " " << w;
      for (auto &c : S)
        cout << ' ' << c[0] << ' ' << c[1];
    }
    cout << '\n';
  }
};
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  string line;
  while (getline(cin, line)) {
    Solver s;
    s.parse(line);
    s.analyze(line);
  }
  cerr << nodes[0] << " " << nodes[1] << " " << nodes[3] << "\n";
}
