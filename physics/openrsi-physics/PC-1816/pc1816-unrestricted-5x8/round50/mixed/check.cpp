
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using U = uint32_t;
using V = vector<U>;
using G = vector<V>;
inline int wt(U x) { return __builtin_popcount(x); }
inline int idx(U x) { return __builtin_ctz(x); }
inline U bit(U x) { return x & -x; }
constexpr U X = 512, Y = 65536;
uint64_t inputs = 0, ok = 0, total = 0, extra = 0, resid = 0, known = 0,
         marked = 0;
// Restore X contacts. Then test all possible additional Alice rows.
struct Classify {
  int m, r, k, n = 0, sy = 0;
  U y = 0, priv = 0, hits[18]{}, user = 0, pv = 0, ready = 0;
  U forced[18]{};
  V b, mask, word[4];
  void parse(string line, int mm) {
    m = mm;
    r = 5 - m;
    k = 10 + 2 * r;
    user = (1u << k) - 1;
    pv = user & ~1023u;
    user = pv | ((1u << (3 * m)) - 1) | X;
    U t = 0, v;
    istringstream in(line);
    while (in >> v) {
      if (!v) {
        b.push_back(t);
        t = 0;
        continue;
      }
      U j = 1u << n;
      if (v & Y) {
        if (y) {
          if (mask[idx(y)] != (v & ~Y))
            throw logic_error("inconsistent repeated slot");
          t |= y;
          continue;
        }
        y = j;
        v ^= Y;
      }
      n++;
      t |= j;
      mask.push_back(v);
      for (U u = v; u; u &= u - 1)
        hits[idx(u)] |= j;
    }
    for (U h : b)
      if ((h & y) && wt(h) == 3)
        priv |= h & ~y, sy++;
    for (int i = 0; i < m; i++) {
      V W{0};
      for (int j = 0; j < m; j++)
        if (i != j) {
          V next;
          for (U w : W)
            for (int p = 0; p < 3; p++)
              next.push_back(w | (1u << (3 * j + p)));
          W.swap(next);
        }
      for (U h : W)
        word[i].push_back(h | X);
      for (int j = 0; j < r; j++) {
        V next;
        for (U w : W)
          for (int p = 0; p < 2; p++)
            next.push_back(w | (1u << (10 + 2 * j + p)));
        W.swap(next);
      }
      for (U h : W)
        word[i].push_back(h);
    }
  }
  bool covers(U h) {
    for (U t : b)
      if (!(t & ~h))
        return true;
    return false;
  }
  bool geom() {
    fill(forced, forced + 18, 0);
    for (U u = user; u; u &= u - 1)
      for (U v = u & (u - 1); v; v &= v - 1) {
        U i = idx(u), j = idx(v), m = hits[i] | hits[j];
        if (!covers(m))
          continue;
        for (U h : b)
          if (wt(h & ~m) == 1)
            return false;
        forced[i] |= 1u << j;
        forced[j] |= 1u << i;
      }
    int pr = 0;
    for (U z = user; z; z &= z - 1) {
      int i = idx(z);
      U a = forced[i];
      if (wt(a & pv) > 1 && (i >= 10 || ++pr > 1))
        return false;
      for (U v = z & (z - 1); v; v &= v - 1)
        if (wt(a & forced[idx(v)]) >= 2)
          return false;
      U eq = 0;
      for (U h : b)
        if (wt(h & ~hits[i]) == 1)
          eq |= h & ~hits[i];
      for (int j = 0; j < n; j++)
        if (wt(mask[j] & a) >= 2)
          eq |= 1u << j;
      if (eq && (wt(eq) > 1 || mask[idx(eq)] & (1u << i) || a & ~mask[idx(eq)]))
        return false;
    }
    return true;
  }
  bool dual(U complete) {
    V A;
    for (int i = 0; i < m; i++)
      if (complete & (1u << i))
        A.push_back(7u << (3 * i));
    for (int j = 0; j < r; j++)
      A.push_back(X | (3u << (10 + 2 * j)));
    U f[32]{};
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++) {
        U m = mask[i] | mask[j];
        bool z = false, s = false;
        for (U a : A) {
          z |= !(a & ~m);
          s |= wt(a & ~m) == 1;
        }
        if (!z)
          continue;
        if (s)
          return false;
        f[i] |= 1u << j;
        f[j] |= 1u << i;
      }
    int pr = 0;
    for (int i = 0; i < n; i++) {
      U a = f[i];
      if (sy >= 2 && wt(a & priv) > 1 && ((priv >> i & 1) || ++pr > 1))
        return false;
      for (int j = 0; j < i; j++)
        if (wt(a & f[j]) >= 2)
          return false;
      U eq = 0;
      for (U h : A)
        if (wt(h & ~mask[i]) == 1)
          eq |= h & ~mask[i];
      for (U z = user; z; z &= z - 1)
        if (wt(hits[idx(z)] & a) >= 2)
          eq |= bit(z);
      if (eq && (wt(eq) > 1 || hits[idx(eq)] & (1u << i) || a & ~hits[idx(eq)]))
        return false;
    }
    return true;
  }
  U missing[16][130], rows[16][13], yslots[16]{}, off[22]{}, ns[16]{},
      joint[16][20]{}, zer[16][20]{};
  int size[16]{};
  uint64_t nodes = 0, leaves = 0;
  bool find(int d, U one, U two, U private_seen, U y, int nt) {

    int k = size[d];
    if (!k)
      return true;
    if (b.size() + d >= 15)
      return false;
    U pivot = 0;
    int best = 100;
    for (int j = 0; j < k; j++) {
      U t = missing[d][j];
      int c = wt(t & one) + wt(t & two) + (!!(t & mark));
      if (c < 3)
        return false;
      if (c < best)
        best = c, pivot = t;
    }
    U L[100];
    int N = 0;
    for (U a = pivot & one; a; a &= a - 1) {
      U p = bit(a);
      L[N++] = p;
      for (U b = one & ~(p | (pivot & (p - 1))); b; b &= b - 1) {
        U q = bit(b);
        if (p & pv && q & pv)
          continue;
        if (hits[idx(p)] & hits[idx(q)])
          continue;
        if ((off[idx(p)] | ((y & p) ? y : 0)) & q)
          continue;
        L[N++] = p | q;
      }
    }
    for (int use = (pivot & mark) ? 1 : 0; use >= 0; use--) {
      for (int arity = 3 - use; arity <= best - !!(pivot & mark); arity++) {
        if (arity + use > 3)
          break;
        if (arity == 2 && nt > 0 && private_seen & (1u << 30))
          continue;
        auto rec = [&](auto &self, int next, int rem, U left, U twice,
                       U taken) -> bool {
          if (!rem) {
            int l = 0;
            for (int j = 0; j < k; j++) {
              U m = missing[d][j];
              bool ok = !use || !!(m & mark);
              for (int s = 0; s < arity; s++)
                if (!(m & rows[d][s]))
                  ok = false;
              if (!ok) {
                if (wt(m & left) + wt(m & twice) + !!(m & mark) < 3)
                  return false;
                missing[d + 1][l++] = m;
              }
            }
            size[d + 1] = l;
            ns[d] = arity;
            yslots[d] = use ? y : 0;
            for (int j = 0; j < arity; j++)
              for (U z = rows[d][j]; z; z &= z - 1)
                off[idx(z)] |= rows[d][j];
            bool solve = find(d + 1, left, twice, private_seen | taken, y,
                              nt + (arity == 2));
            for (int j = 0; j < arity; j++)
              for (U z = rows[d][j]; z; z &= z - 1)
                off[idx(z)] &= ~rows[d][j];
            return solve;
          }
          for (int i = next; i < N; i++) {
            U h = L[i];
            if (h & ~left)
              continue;
            if (arity == 2 && h & (private_seen | taken) && nt > 0)
              continue;
            rows[d][arity - rem] = h;
            U more = (arity == 2 ? h : 0);
            if (arity == 2 && h & taken)
              more |= 1u << 30;
            if (self(self, i + (wt(h) == 2), rem - 1, left & ~(h & ~twice),
                     twice & ~h, taken | more))
              return true;
          }
          return false;
        };
        if (rec(rec, 0, arity, one, two, 0))
          return true;
      }
    }
    return false;
  }

  static constexpr U mark = 1 << 21;
  // Test a single extra answer against all unrecorded groups at once.
  bool fresh(int i, U v, bool copy) {
    hits[16] = v;
    U one = 0, two = 0, seen = 0, ty = 0;
    for (U z = user | (copy ? 0 : 65536); z; z &= z - 1) {
      U m = hits[idx(z)];
      if (wt(m) < 2)
        one |= bit(z);
      if (!m)
        two |= bit(z);
      if (m & priv)
        seen |= bit(z);
      if (wt(m & priv) > 1)
        seen |= 1u << 30;
      if (m & y)
        ty |= bit(z);
    }
    int count = 0;
    for (U w : word[i]) {
      if (copy && !(w & X))
        continue;
      U h = v;
      for (U z = w; z; z &= z - 1)
        h |= hits[idx(z)];
      if (covers(h))
        continue;
      U m = ((w | (copy ? 0 : 65536)) & one) | ((h & y) ? mark : 0);
      int l = 0;
      while (l < count && (missing[0][l] & ~m))
        l++;
      if (l < count)
        continue;
      for (l = 0; l < count;)
        if (!(m & ~missing[0][l]))
          missing[0][l] = missing[0][--count];
        else
          l++;
      missing[0][count++] = m;
    }
    size[0] = count;
    if (!y)
      return true;
    fill(off, off + 22, 0);
    return find(0, one, two, seen, ty, sy);
  }

  int possible(int i, U v, bool copy) {
    bool more = false;
    for (U w : word[i]) {
      U t = v;
      int spare = copy ? 0 : 2 - wt(v);
      if (copy) {
        if (!(w & X))
          continue;
      }
      for (U z = w; z; z &= z - 1) {
        t |= hits[idx(z)];
        spare += 2 - wt(hits[idx(z)]);
      }
      if (covers(t))
        continue;
      if (spare + !!(t & y) < 3 || b.size() >= 15)
        return 0;
      more = true;
    }
    return more ? (fresh(i, v, copy) ? 2 : 0) : 1;
  }
  void check() {
    total++;
    if (!geom() || !dual(0))
      return;
    known++;
    U elig = 0;
    for (int i = 0; i < n; i++)
      if (wt(mask[i]) == 1)
        elig |= 1u << i;
    V C{0};
    for (U t = elig; t; t &= t - 1) {
      C.push_back(bit(t));
      for (U v = t & (t - 1); v; v &= v - 1)
        if (mask[idx(t)] != mask[idx(v)] &&
            !(sy >= 2 && t & priv & bit(t) && v & priv & bit(v)))
          C.push_back(bit(t) | bit(v));
    }
    U complete = 0;
    bool need = false;
    V extraopts[3];
    for (int i = 0; i < m; i++) {
      if (m == 3) {
        int r = possible(i, hits[9], true);
        if (r)
          extraopts[i].push_back(1u << 30);
        if (r == 2)
          need = true;
      }

      for (U v : C) {
        int r = possible(i, v, false);
        if (r) {
          extraopts[i].push_back(v);
          if (r == 2)
            need = true;
        }
      }
      if (extraopts[i].empty())
        complete |= 1u << i;
    }
    if (!dual(complete))
      return;
    ok++;
    if (complete != (1u << m) - 1)
      extra++;
    if (need)
      resid++;
    cout << (need ? 2 : complete == (1u << m) - 1 ? 0 : 1) << ' ';
    for (U h : b) {
      for (U z = h; z; z &= z - 1)
        cout << (mask[idx(z)] | (bit(z) & y ? Y : 0)) << ' ';
      cout << "0 ";
    }
    for (int i = 0; i < m; i++) {
      cout << "; ";
      for (U v : extraopts[i])
        cout << v << ' ';
    }
    cout << '\n';
  }
  void restore(int start, int count) {
    check();
    if (!count)
      return;
    for (int i = start; i < n; i++) {
      if (wt(mask[i]) != 1 || mask[i] == X)
        continue;
      if (hits[9] & hits[idx(mask[i])])
        continue;
      if (sy >= 2 && (priv >> i & 1) && (priv & hits[9]))
        continue;
      hits[9] |= 1u << i;
      mask[i] |= X;
      restore(i + 1, count - 1);
      hits[9] ^= 1u << i;
      mask[i] ^= X;
    }
  }
};
int main(int argc, char **argv) {
  string s;
  int m = stoi(argv[1]);
  while (getline(cin, s)) {
    Classify c;
    c.parse(s, m);
    inputs++;
    c.restore(0, 2 - wt(c.hits[9]));
  }
  cerr << inputs << " " << total << " " << known << " " << ok << " " << extra
       << " " << resid << "\n";
}
