// Check whether x-only and y-only covers admit a joint completion.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using U = uint64_t;
int wt(U m) { return __builtin_popcountll(m); }
U bit(U m) { return m & -m; }
int idx(U m) { return __builtin_ctzll(m); }
uint64_t readn = 0, matched = 0, valid = 0, filled = 0, good = 0, done = 0,
         dead = 0, terms = 0;
struct Solver {
  string w, raw;
  U a[15] = {}, solo = 0, all = 0, used = 0, sib[64]{}, home[5]{}, cols[64]{};
  U X = 0, Y = 0;
  vector<U> E, F;
  int h = 0, d = 0, r = 0;
  U B[8]{};
  int hit[8]{}; // 0 neither, 1 x, 2 y, 3 both
  void parse(string t) {
    raw = t;
    istringstream in(t);
    in >> w;
    r = w.find('0') == w.rfind('0') ? 1 : 2;
    for (int i = 0; i < 13; i++) {
      in >> a[i];
      all |= a[i];
      solo ^= a[i];
      home[w[i] - '0'] |= 1ull << i;
      for (U m = a[i]; m; m &= m - 1) {
        sib[idx(m)] = a[i] ^ bit(m);
        cols[idx(m)] |= 1ull << i;
      }
    }
    h = 64 - __builtin_clzll(all);
    home[0] |= 8192;
    home[r - 1] |= 16384;
    string z;
    in >> z;
    while (in >> z && z != ":") {
      B[d] = stoull(z);
      used |= B[d++];
    }
    in >> X;
    while (in >> z && z != ":") {
      U v = stoull(z);
      used |= v;
      E.push_back(v);
    }
    in >> Y;
    U v;
    while (in >> v) {
      F.push_back(v);
      used |= v;
    }
  }
  U blocked(U m) {
    U v = m;
    for (; m; m &= m - 1)
      v |= sib[idx(m)];
    return v;
  }
  bool legal(U m) { return !(m & ~solo) && wt(blocked(m)) == 2 * wt(m); }
  bool feasible(int n, U xm, U ym) {
    U x = 0, y = 0;
    for (int k = 0; k < n; k++) {
      int p = wt(B[k] & ~xm), q = wt(B[k] & ~ym);
      if (p < 1 || q < 1)
        return false;
      if (p == 1 && ++x > 1)
        return false;
      if (q == 1 && ++y > 1)
        return false;
    }
    return true;
  }
  bool check(int n, U xm, U ym) {
    ++filled;
    if (!feasible(n, xm, ym))
      return false;
    ++valid;
    a[13] = xm;
    a[14] = ym;
    bool xyp = false;
    for (int i = 13; i < 15; i++)
      for (int j = 0; j < i; j++) {
        U m = a[i] | a[j];
        bool zero = false, non = false;
        for (int k = 0; k < n; k++) {
          U v = B[k] & ~m;
          zero |= !v;
          non |= wt(v) == 1;
        }
        if (non && zero)
          return false;
        if (j == 13) {
          xyp = non;
        }
      }
    for (auto t : home)
      if (!t)
        throw range_error("home");
    ++good;
    if (r == 2 && xyp) {
      U free = all;
      for (int k = 0; k < n; k++)
        free &= ~B[k];
      if (n == 8)
        free = 0;
      for (U i = home[2]; i; i &= i - 1)
        for (U j = home[3]; j; j &= j - 1)
          for (U l = home[4]; l; l &= l - 1) {
            U z = a[idx(i)] | a[idx(j)] | a[idx(l)];
            if (z & free)
              continue;
            bool y = false;
            for (int k = 0; k < n; k++)
              if (!(B[k] & ~(z | xm | ym)))
                y = true;
            if (!y)
              return false;
          }
    }
    ++done;
    return true;
  }
  bool marks(int n, U xm, U ym, U addx, U addy) {
    addx &= ~(blocked(xm) | ym);
    addy &= ~(blocked(ym) | xm);
    if (!addx && !addy)
      return check(n, xm, ym);
    U z = bit(addx | addy);
    if (marks(n, xm, ym, addx & ~z, addy & ~z))
      return true;
    if ((z & addx) && marks(n, xm | z, ym, addx & ~z, addy & ~z))
      return true;
    if ((z & addy) && marks(n, xm, ym | z, addx & ~z, addy & ~z))
      return true;
    return false;
  }
  bool fill(int n, int i, U free, U xm, U ym, bool both) {
    if (i == n) {
      U addx = 0, addy = 0;
      for (int k = 0; k < n; k++) {
        if (!(hit[k] & 1))
          addx |= B[k] & solo;
        if (!(hit[k] & 2))
          addy |= B[k] & solo;
      }
      return marks(n, xm, ym, addx, addy);
    }
    U old = B[i], mark = hit[i];
    U pos = 1ull << (h + 3 * i);
    for (int xy = 0; xy <= int(!both); xy++) {
      U usable =
          (mark == 1 || mark == 2) ? (free & ~blocked(mark == 1 ? xm : ym)) : 0;
      for (U p = usable;; p = (p - 1) & usable) {
        if (legal(p)) {
          int base = wt(old | p) + xy;
          int maxextra = mark == 3 ? 0 : max(2, 3 - base);
          for (int m = max(0, 3 - base); m <= maxextra; m++) {
            U z = p | (((1ull << m) - 1) * pos);
            U t = xy ? (pos << 2) : 0;
            B[i] = old | z | t;
            if (fill(n, i + 1, free & ~p, xm | t | (mark == 1 ? z : 0),
                     ym | t | (mark == 2 ? z : 0), both || xy)) {
              B[i] = old;
              return true;
            }
          }
        }
        if (!p)
          break;
      }
    }
    B[i] = old;
    return false;
  }
  bool match(int j, int n, U taken, U xm, U ym) {
    if (n > 8 || !legal(xm) || !legal(ym))
      return false;
    if (j == (int)E.size()) {
      for (int i = 0; i < (int)F.size(); i++)
        if (!(taken >> i & 1)) {
          if (n >= 8)
            return false;
          hit[n] = 2;
          B[n++] = F[i];
        }
      ++matched;
      return fill(n, d, all & solo & ~used, xm, ym, false);
    }
    if (n >= 8)
      return false;
    U h = E[j];
    bool forced = false;
    for (int i = 0; i < (int)F.size(); i++)
      if (h & F[i])
        forced = true;
    if (!forced) {
      B[n] = h;
      hit[n] = 1;
      if (match(j + 1, n + 1, taken, xm, ym))
        return true;
    }
    for (int i = 0; i < (int)F.size(); i++)
      if (!(taken >> i & 1) && (!forced || (h & F[i]))) {
        bool clash = false;
        for (int k = j + 1; k < (int)E.size(); k++)
          if (E[k] & F[i])
            clash = true;
        if (clash)
          continue;
        B[n] = h | F[i];
        hit[n] = 3;
        if (match(j + 1, n + 1, taken | (1ull << i), xm | (F[i] & ~h),
                  ym | (h & ~F[i])))
          return true;
      }
    return false;
  }
  void run() {
    ++readn;
    if (match(0, d, 0, X, Y)) {
      cout << raw << '\n';
      ++dead;
    }
  }
};
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  string t;
  while (getline(cin, t)) {
    Solver s;
    s.parse(t);
    s.run();
  }
  cerr << readn << " " << matched << " " << filled << " " << valid << " "
       << good << " " << done << " " << dead << "\n";
}
