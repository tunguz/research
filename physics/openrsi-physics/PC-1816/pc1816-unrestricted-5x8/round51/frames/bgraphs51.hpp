#pragma once
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
namespace basis51 {
using namespace std;
using Graph = array<unsigned, 15>;
Graph G;

unsigned bit(int v) { return 1u << v; }
int count(unsigned x) { return __builtin_popcount(x); }
void join(Graph &g, int i, int j) {
  g[i] |= bit(j);
  g[j] |= bit(i);
}
bool ok(const Graph &g) {
  for (int i = 0; i < 15; i++)
    for (int j = 0; j < i; j++)
      if (count(g[i] & g[j]) > 1)
        return false;
  return true;
}
set<Graph> family;
Graph canonical(const Graph &g) {
  array<int, 4> p = {0, 1, 2, 3};
  Graph best = g;
  do {
    Graph t = {};
    int labels[12];
    fill(labels, labels + 12, -1);
    int next[4] = {};
    for (int i = 0; i < 12; i++)
      for (int j = i + 1; j < 12; j++)
        if (i / 3 == j / 3)
          join(t, i, j);
    for (int x = 0; x < 4; x++)
      for (int y = x + 1; y < 4; y++)
        for (int u = 3 * p[x]; u < 3 * p[x] + 3; u++)
          for (int v = 3 * p[y]; v < 3 * p[y] + 3; v++)
            if (g[u] & bit(v)) {
              if (labels[u] < 0)
                labels[u] = 3 * x + next[x]++;
              if (labels[v] < 0)
                labels[v] = 3 * y + next[y]++;
              join(t, labels[u], labels[v]);
            }
    best = min(best, t);
  } while (next_permutation(p.begin(), p.end()));
  return best;
}
void gen(int x, int y, array<int, 4> used) {
  if (y == 4) {
    x++;
    y = x + 1;
  }
  if (x == 3) {
    if (ok(G))
      family.insert(canonical(G));
    return;
  }
  gen(x, y + 1, used);
  for (int u = 0; u <= used[x] && u < 3; u++)
    for (int v = 0; v <= used[y] && v < 3; v++) {
      int i = 3 * x + u, j = 3 * y + v;
      auto h = used;
      h[x] = max(used[x], u + 1);
      h[y] = max(used[y], v + 1);
      join(G, i, j);
      gen(x, y + 1, h);
      G[i] ^= bit(j);
      G[j] ^= bit(i);
    }
}

const set<Graph> &bases() {
  if (family.empty()) {
    for (int i = 0; i < 12; i++)
      for (int j = i + 1; j < 12; j++)
        if (i / 3 == j / 3)
          join(G, i, j);
    gen(0, 1, {});
  }
  return family;
}
} // namespace basis51
