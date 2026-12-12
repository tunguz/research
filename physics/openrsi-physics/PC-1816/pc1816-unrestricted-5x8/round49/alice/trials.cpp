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
#include <fstream>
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
  int h = 0, d = 0, c = 0, r = 0;
  U B[8]{}, onlyX[8]{}, onlyY[8]{};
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
  vector<U> ext[5], accept[5];
  U more[8], words[90]{};
  int nw = 0;
  bool cover(int n, int k) {
    if (k == 0)
      return true;
    if (n >= 8)
      return false;
    U *q = sets[n], *t = sets[n + 1];
    U p = q[0];
    for (int i = 1; i < k; i++)
      if (wt(q[i]) < wt(p))
        p = q[i];
    for (U sub = p; sub; sub = (sub - 1) & p) {
      if (wt(sub) != 3)
        continue;
      int j = 0;
      for (int i = 0; i < k; i++) {
        if (!(sub & ~q[i]))
          continue;
        U h = q[i] & ~sub;
        if (wt(h) < 3) {
          j = -1;
          break;
        }
        t[j++] = h;
      }
      if (j >= 0 && cover(n + 1, j))
        return true;
    }
    return false;
  }
  U sets[9][81]{}, excluded = 0;
  bool ordinary(int p, U y) {
    int k = 0;
    U free = ~0ull;
    for (int i = 0; i < d; i++)
      free &= ~B[i];
    for (int j = 0; j < nw; j++) {
      U z = words[j] | y;
      bool skip = false;
      for (int i = 0; i < d; i++)
        if (!(B[i] & ~z)) {
          skip = true;
          break;
        }
      if (skip)
        continue;
      U rem = z & free;
      if (wt(rem) < 3)
        return false;
      sets[d][k++] = rem;
    }
    return cover(d, k);
  }
  bool complete(int z, U free, U forbid, U X, U y) {
    bool one = false, both = false;
    for (int i = 0; i < d + z; i++) {
      U t = i < d ? B[i] & ~X : more[i - d];
      if (!t)
        return false;
      if (wt(t) == 1) {
        if (one)
          return false;
        one = true;
      }
      if (wt(t) == 2) {
        if (t == y)
          both = true;
        for (int k = 0; k < 13; k++)
          if (t == a[k])
            both = true;
      }
    }
    if (one && both)
      return false;
    U want = 0;
    int best = 10000;
    for (int k = 0; k < nw; k++) {
      U u = words[k] | y;
      bool covered = false;
      for (int i = 0; i < d; i++)
        if (!(B[i] & ~(u | X))) {
          covered = true;
          break;
        }
      if (!covered)
        for (int i = 0; i < z; i++)
          if (!(more[i] & ~u)) {
            covered = true;
            break;
          }
      if (covered)
        continue;
      int ways = 0;
      if (d + z < 8) {
        int cap = wt(free & u);
        ways = (1 << cap) - 1 - (one ? cap : 0);
      }
      for (int i = 0; i < d; i++)
        if ((B[i] & u) && !(B[i] & ~(u | X | solo)) &&
            !(B[i] & forbid & ~(u | X)))
          if (!one || wt(B[i] & u & ~X) >= 2)
            ++ways;
      if (!ways)
        return false;
      if (ways < best) {
        want = u;
        best = ways;
      }
    }
    if (!want)
      return true;
    for (int i = 0; i < d; i++) {
      U add = B[i] & ~(want | X);
      if (!(B[i] & want) || !add || (add & (~solo | forbid)))
        continue;
      if (!legal(add))
        continue;
      if (complete(z, free, forbid | blocked(add), X | add, y))
        return true;
    }
    if (d + z < 8)
      for (U rem = want & free, b = rem; b; b = (b - 1) & rem) {
        if (one && wt(b) == 1)
          continue;
        more[z] = b;
        if (complete(z + 1, free & ~b, forbid, X, y))
          return true;
      }
    return false;
  }
  void wordlists(int p, int t) {
    nw = 1;
    words[0] = 0;
    for (int j = 0; j < 5; j++)
      if (j != p && j != t) {
        U av = home[j] & 8191;
        int z = wt(av);
        for (U v = av; v; v &= v - 1) {
          --z;
          for (int k = 0; k < nw; k++)
            words[k + nw * z] = words[k] | a[idx(v)];
        }
        nw *= wt(av);
      }
  }
  U endpoint(U y) { return y | ((1ull << (2 - wt(y))) - 1) << h; }
  bool extra(int p, U y) {
    y = endpoint(y);
    if (y & (X | Y))
      return false;
    wordlists(p, -1);
    if (!ordinary(p, y))
      return false;
    for (int j = 0; j < 2; j++) {
      int t = j ? (r - 1) : 0;
      if (p == t)
        continue;
      wordlists(p, t);
      auto &Z = (j ? F : E);
      U marker = j ? Y : X;
      U free = all | y;
      for (int i = 0; i < d; i++)
        free &= ~B[i];
      for (int i = 0; i < (int)Z.size(); i++) {
        free &= ~Z[i];
        more[i] = Z[i];
      }
      if (!complete((int)Z.size(), free, blocked(marker) | y | X | Y, marker,
                    y))
        return false;
    }
    return true;
  }
  void run(string t) {
    istringstream in(t);
    string p;
    for (int j = 0; j < 5; j++) {
      while (in >> p) {
        if (p == ":")
          break;
        U v = stoull(p);
        if (extra(j, v))
          accept[j].push_back(v);
      }
    }
    cout << raw;
    for (auto &v : accept) {
      cout << " ;";
      for (U y : v)
        cout << ' ' << y;
    }
    cout << '\n';
  }
};
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  map<string, string> table;
  ifstream in(argv[1]);
  string line;
  while (getline(in, line)) {
    int p = line.find(':');
    string k = line.substr(0, p);
    while (k.back() == ' ')
      k.pop_back();
    table[k] = line.substr(p + 1);
  }
  while (getline(cin, line)) {
    Solver z;
    z.parse(line);
    z.run(table.at(line.substr(0, line.find(" :"))));
  }
}
