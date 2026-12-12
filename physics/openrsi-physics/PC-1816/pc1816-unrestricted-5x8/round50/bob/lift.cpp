#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using U = uint32_t;
inline int wt(U x) { return __builtin_popcount(x); }
inline U low(U x) { return x & -x; }
inline int idx(U x) { return __builtin_ctz(x); }
constexpr U X = 1u << 30, Y = 1u << 31, H = X | Y;
using Key = array<U, 15>;
using List = array<U, 8>;
uint64_t tested = 0, graphs = 0, nodes = 0, basic = 0, passes = 0, emitted = 0;
struct Lift {
  Key a, single[9]{}, ortho[9]{}, non[9]{};
  U adj[32]{}, cols[32]{}, sets[10][243]{};
  List groups{};

  // Track forced directions Gp and zero/nonzero entries of the G-Gram matrix.
  bool compatible(int d, U t) {
    ++basic;
    auto &m = single[d + 1], &z = ortho[d + 1], &p = non[d + 1];
    m = single[d];
    z = ortho[d];
    p = non[d];
    U members = 0;
    for (U v = t; v; v &= v - 1)
      members |= cols[idx(v)];
    for (U i = members; i; i &= i - 1) {
      int k = idx(i);
      U v = t & ~a[k];
      if (wt(v) == 1) {
        if (m[k] && m[k] != v)
          return false;
        m[k] = v;
        z[k] |= cols[idx(v)];
        p[k] |= 32767 ^ cols[idx(v)];
        if (z[k] & p[k])
          return false;
      }
      if (wt(v) > 3)
        continue;
      for (U j = i & (i - 1); j; j &= j - 1) {
        int l = idx(j);
        U w = v & ~a[l];
        if (!w) {
          if ((p[k] >> l & 1) || (p[l] >> k & 1))
            return false;
          z[k] |= 1 << l;
          z[l] |= 1 << k;
        } else if (wt(w) == 1) {
          if ((z[k] >> l & 1) || (z[l] >> k & 1))
            return false;
          p[k] |= 1 << l;
          p[l] |= 1 << k;
        }
      }
    }
    for (int i = 0; i < 15; i++)
      if (z[i]) {
        for (int j = 0; j < i; j++)
          if (wt(z[i] & z[j]) >= 2)
            return false;
        if (wt(z[i]) <= 2)
          continue;
        U q = 0;
        for (U k = z[i]; k; k &= k - 1) {
          U r = a[idx(k)];
          if (q & r)
            return false;
          q |= r;
        }
      }
    ++passes;
    return true;
  }
  bool shared(U m) {
    for (U k = m; k; k &= k - 1)
      if (adj[idx(k)] & m)
        return true;
    return false;
  }
  bool run(int d, int count, U px, U py, bool common) {
    ++nodes;
    if (!count) {
      ++emitted;
      {
        for (auto r : a)
          cout << r << ' ';
        cout << ':';
        for (int i = 0; i < d; i++)
          cout << ' ' << groups[i];
        cout << '\n';
      }
      return true;
    }
    if (d == 8)
      return false;
    U *s = sets[d], *next = sets[d + 1], w = s[0];
    int cost = wt(w) + 8 * wt(w & H);
    for (int i = 1; i < count && cost > 3; i++) {
      U u = s[i];
      int c = wt(u) + 8 * wt(u & H);
      if (c < cost)
        cost = c, w = u;
    }
    bool got = false;
    for (U v = w; v; v &= v - 1)
      for (U q = v & (v - 1); q; q &= q - 1)
        for (U z = q & (q - 1); z; z &= z - 1) {
          U base = low(v) | low(q) | low(z);
          for (U more = z & (z - 1);; more = (more - 1) & (z & (z - 1))) {
            U t = base | more;
            U x = px, y = py;
            bool xy = common;
            if (wt(t) == 3) {
              if ((t & H) == H) {
                if (common)
                  break;
                xy = true;
              }
              if (t & X) {
                x |= t ^ X;
                if (px && shared(x))
                  break;
              }
              if (t & Y) {
                y |= t ^ Y;
                if (py && shared(y))
                  break;
              }
            }
            int l = 0;
            for (int i = 0; i < count; i++) {
              if (!(t & ~s[i]))
                continue;
              U r = s[i] & (~t | H);
              if (wt(r) < 3) {
                l = -1;
                break;
              }
              next[l++] = r;
            }
            if (l >= 0 && compatible(d, t)) {
              groups[d] = t;
              if (run(d + 1, l, x, y, xy)) {
                got = true;
              }
            }
            if (!more)
              break;
          }
        }
    return got;
  }
  void solve() {
    ++tested;
    fill(cols, cols + 32, 0);
    fill(adj, adj + 32, 0);
    for (int i = 0; i < 15; i++) {
      U v = a[i];
      if (wt(v) != 2)
        throw range_error("edge");
      int l = idx(v), h = idx(v & (v - 1));
      if (adj[l] >> h & 1)
        throw range_error("C4");
      cols[l] |= 1u << i;
      cols[h] |= 1u << i;
      adj[l] |= 1u << h;
      adj[h] |= 1u << l;
      if (wt(cols[l]) > 2 || wt(cols[h]) > 2)
        throw range_error("degree");
    }
    U *s = sets[0];
    s[0] = 0;
    for (int i = 0, k = 1; i < 5; i++, k *= 3)
      for (int j = 0; j < k; j++)
        for (int l = 2; l >= 0; l--)
          s[j + k * l] = s[j] | a[3 * i + l];
    if (run(0, 243, 0, 0, false)) {
      ++graphs;
    }
  }
};
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  Lift v;
  while (cin >> v.a[0]) {
    for (int i = 1; i < 15; i++)
      if (!(cin >> v.a[i]))
        return 2;
    v.solve();
  }
  cerr << tested << " " << nodes << " " << basic << " " << passes << " "
       << graphs << " " << emitted << "\n";
}
