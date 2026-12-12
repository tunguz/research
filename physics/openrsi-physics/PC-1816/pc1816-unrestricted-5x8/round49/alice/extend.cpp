// Check ordinary-extra candidates by replacement.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using U = uint32_t;
using Key = array<int, 13>;
static int wt(U a) { return __builtin_popcount(a); }
static U lo(U a) { return a & -a; }
struct Graph {
  string w;
  U a[13]{}, adj[13]{}, solo = 0, used = 0;
  Key best;
  void parse(string t) {
    istringstream in(t);
    in >> w;
    for (U &v : a) {
      in >> v;
      solo ^= v;
      used |= v;
    }
  }
  void rec(Key c, int colors) {
    for (;;) {
      Key tag{}, index{};
      for (int i = 0; i < 13; i++) {
        index[i] = i;
        int v = c[i] * 65536, l = 0, r = 0;
        for (int j = 0; j < 13; j++)
          if (w[j] == w[i] && j != i) {
            if (l)
              r = c[j];
            else
              l = c[j];
          }
        v += 256 * (min(l, r) * 16 + max(l, r));
        U z = adj[i];
        l = z ? c[__builtin_ctz(z)] : 0;
        z &= z - 1;
        r = z ? c[__builtin_ctz(z)] : 0;
        tag[i] = v + min(l, r) * 16 + max(l, r);
      }
      sort(index.begin(), index.end(),
           [&](int i, int j) { return tag[i] < tag[j]; });
      int k = 0, t = -1;
      for (int i : index) {
        if (tag[i] != t) {
          ++k;
          t = tag[i];
        }
        c[i] = k;
      }
      if (colors == k)
        break;
      colors = k;
    }
    int pick = 16, count = 16;
    for (int i = 1; i <= colors; i++) {
      int j = std::count(c.begin(), c.end(), i);
      if (j > 1 && j < count) {
        pick = i;
        count = j;
      }
    }
    if (pick < 16) {
      for (int i = 0; i < 13; i++)
        if (c[i] == pick) {
          bool dup = false;
          for (int j = 0; j < i; j++)
            if (w[j] == w[i] && c[j] == pick && adj[i] == adj[j])
              dup = true;
          if (!dup) {
            Key v = c;
            v[i] = colors + 1;
            rec(v, colors + 1);
          }
        }
      return;
    }
    Key v{}, idx;
    for (int i = 0; i < 13; i++)
      idx[i] = c[i] - 1;
    for (int i = 0; i < 13; i++) {
      for (int j = 0; j < 13; j++)
        if (w[i] == w[j])
          v[idx[i]] |= 1 << (13 + idx[j]);
      for (U z = adj[i]; z; z &= z - 1)
        v[idx[i]] |= 1 << idx[__builtin_ctz(z)];
    }
    best = min(best, v);
  }
  Key canon() {
    Key c;
    best.fill(1 << 28);
    for (int i = 0; i < 13; i++) {
      c[i] = 1;
      adj[i] = 0;
      for (int j = 0; j < 13; j++)
        if (i != j && a[i] & a[j])
          adj[i] |= 1u << j;
    }
    rec(c, 1);
    return best;
  }
  bool match(const set<Key> &known, int p, U y) {
    for (int j = 0; j < 13; j++)
      if (w[j] == '0' + p) {
        U v = a[j];
        a[j] = y;
        U rest = 0;
        for (int l = 0; l < 13; l++)
          if (l != j)
            rest |= a[l];
        if (wt(y & rest) < wt(v & rest)) {
          a[j] = v;
          return false;
        }
        Key k = canon();
        a[j] = v;
        if (!known.count(k))
          return false;
      }
    return true;
  }
  void check(const set<Key> &known) {
    for (int k = 0; k < 5; k++) {
      cout << " :";
      for (U q = solo;; q &= q - 1) {
        for (U p = q & (q - 1);; p &= p - 1) {
          U v = lo(q) | lo(p);
          if ((wt(v) < 2 || find(a, a + 13, v) == a + 13) && match(known, k, v))
            cout << ' ' << v;
          if (!p)
            break;
        }
        if (!q)
          break;
      }
    }
    cout << '\n';
  }
};
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  vector<string> V;
  string t;
  set<Key> K;
  while (getline(cin, t)) {
    Graph g;
    g.parse(t);
    V.push_back(t);
    K.insert(g.canon());
  }
  cerr << V.size() << " " << K.size() << "\n";
  for (auto z : V) {
    Graph g;
    g.parse(z);
    cout << z;
    g.check(K);
  }
}
