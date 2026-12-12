// Canonical representatives of marked paths and cycles coloured by Alice input.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using U = unsigned;
constexpr U X = 1u << 30, Y = 1u << 31, H = X | Y;
inline int wt(U x) { return __builtin_popcount(x); }
inline U low(U x) { return x & -x; }
#include <array>
#include <map>
using Key = array<int, 15>;
struct Graph {
  U a[15];
  U adj[15]{};
  Key best;
  void rec(Key c, int colors) {
    for (;;) {
      Key tag, index;
      for (int i = 0; i < 15; i++) {
        index[i] = i;
        int v = c[i] * 16 * 16 * 16 * 16;
        int g = 3 * (i / 3), l = c[g + (i + 1) % 3], r = c[g + (i + 2) % 3];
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
      for (int i = 0; i < 15; i++)
        if (c[i] == pick) {
          bool dup = false;
          for (int j = (i / 3) * 3; j < i; j++)
            if (c[j] == pick && adj[i] == adj[j])
              dup = true;
          if (!dup) {
            Key v = c;
            v[i] = colors + 1;
            rec(v, colors + 1);
          }
        }
      return;
    }
    array<array<int, 3>, 5> order;
    for (int i = 0; i < 5; i++) {
      order[i] = {3 * i, 3 * i + 1, 3 * i + 2};
      sort(order[i].begin(), order[i].end(),
           [&](int x, int y) { return c[x] < c[y]; });
    }
    sort(order.begin(), order.end(),
         [&](auto l, auto r) { return c[l[0]] < c[r[0]]; });
    Key v{}, idx;
    int j = 0;
    for (auto g : order)
      for (int i : g)
        idx[i] = j++;
    for (int i = 0; i < 15; i++) {
      v[idx[i]] = int(a[i] >> 30) << 15;
      for (U z = adj[i]; z; z &= z - 1)
        v[idx[i]] |= 1 << idx[__builtin_ctz(z)];
    }
    best = min(best, v);
  }
  Key canon() {
    fill(adj, adj + 15, 0);
    Key c;
    best.fill(131072);
    for (int i = 0; i < 15; i++) {
      c[i] = int(a[i] >> 30) + 1;
      for (int j = 0; j < 15; j++)
        if (i != j && a[i] & a[j] & ~H)
          adj[i] |= 1u << j;
    }
    rec(c, 4);
    return best;
  }
};
