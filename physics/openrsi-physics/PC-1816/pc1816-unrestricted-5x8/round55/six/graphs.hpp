#pragma once
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>
namespace five {
using namespace std;
// Up to fifteen Alice rays, with three spare positions for a Bob basis.
using G = array<unsigned, 18>;
using V = array<int, 5>;
using Labels = array<int, 10>;
struct Diagram {
  int n;
  G adjacent;
  array<array<int, 3>, 5> slots;
  array<unsigned, 5> mask;
};
unsigned bit(int i) { return 1u << i; }
int pop(unsigned u) { return __builtin_popcount(u); }
void join(G &g, int i, int j) {
  g[i] |= bit(j);
  g[j] |= bit(i);
}
bool clean(const G &g) {
  for (int i = 0; i < 18; i++)
    for (int j = 0; j < i; j++)
      if (pop(g[i] & g[j]) > 1)
        return false;
  return true;
}
int edge(int x, int y) {
  if (x > y)
    swap(x, y);
  return x * (9 - x) / 2 + y - x - 1;
}
vector<V> perms;
Labels permute(Labels t, V p) {
  Labels r;
  for (int i = 0; i < 5; i++)
    for (int j = i + 1; j < 5; j++)
      r[edge(i, j)] = t[edge(p[i], p[j])];
  return r;
}
using Family = vector<Diagram>;
struct Builder {
  Labels type;
  V repeated = {};
  vector<V> stable;
  Family &out;
  Diagram current = {};
  vector<pair<int, int>> slots;
  int rel(int x, int y) const { return type[edge(x, y)]; }
  // Sharing two rays would identify whole bases. The sharing graph
  // is fixed first. A pair of disjoint bases is allowed zero or one
  // cross edge as specified by its type, even for edges forced elsewhere.
  bool valid() {
    for (int x = 0; x < 5; x++)
      for (int y = x + 1; y < 5; y++) {
        if (rel(x, y) == 2)
          continue;
        int c = 0;
        for (int a : current.slots[x])
          c += pop(current.adjacent[a] & current.mask[y]);
        if (c > rel(x, y))
          return false;
      }
    return clean(current.adjacent);
  }
  // In the input order p, shared rays are named by the other input.
  // Name unshared rays locally in order of first cross edge.
  Labels encode(const V &p) const {
    array<array<int, 15>, 5> order = {};
    V next = {};
    for (int x = 0; x < 5; x++)
      for (int y = 0; y < 5; y++)
        if (x != y && rel(p[x], p[y]) == 2) {
          int v = __builtin_ctz(current.mask[p[x]] & current.mask[p[y]]);
          order[x][v] = ++next[x];
        }
    Labels code = {};
    for (auto [x, y] : slots) {
      int a = p[x], b = p[y];
      for (int i : current.slots[a]) {
        unsigned z = current.adjacent[i] & current.mask[b];
        if (!z)
          continue;
        int j = __builtin_ctz(z);
        if (!order[x][i])
          order[x][i] = ++next[x];
        if (!order[y][j])
          order[y][j] = ++next[y];
        code[edge(x, y)] = 3 * (order[x][i] - 1) + order[y][j];
      }
    }
    return code;
  }
  // Fill cross edges in order. A previous edge may already have
  // satisfied the next pair because an endpoint occurs twice.
  void visit(size_t d, V used) {
    if (d == slots.size()) {
      auto base = encode(perms[0]);
      for (const auto &p : stable)
        if (encode(p) < base)
          return;
      out.push_back(current);
      return;
    }
    auto [x, y] = slots[d];
    bool found = false;
    for (int i : current.slots[x])
      if (current.adjacent[i] & current.mask[y])
        found = true;
    if (found) {
      visit(d + 1, used);
      return;
    }
    for (int u = 0; u <= used[x] && u < 3; u++)
      for (int v = 0; v <= used[y] && v < 3; v++) {
        int i = current.slots[x][u], j = current.slots[y][v];
        // Locally use any named ray, or the first still unnamed one.
        V h = used;
        h[x] = max(h[x], u + 1);
        h[y] = max(h[y], v + 1);
        join(current.adjacent, i, j);
        if (valid())
          visit(d + 1, h);
        current.adjacent[i] ^= bit(j);
        current.adjacent[j] ^= bit(i);
      }
  }
  // Start with one vertex per shared ray and fill all free slots
  // with different vertices. Insert the five triangles before searching.
  void run() {
    for (int x = 0; x < 5; x++)
      for (int y = x + 1; y < 5; y++) {
        if (rel(x, y) == 2) {
          if (repeated[x] == 3 || repeated[y] == 3)
            return;
          current.slots[x][repeated[x]++] = current.n;
          current.slots[y][repeated[y]++] = current.n++;
        } else if (rel(x, y) == 1)
          slots.emplace_back(x, y);
      }
    for (int x = 0; x < 5; x++) {
      for (int i = repeated[x]; i < 3; i++)
        current.slots[x][i] = current.n++;
      for (int a : current.slots[x]) {
        current.mask[x] |= bit(a);
        for (int b : current.slots[x])
          if (a < b)
            join(current.adjacent, a, b);
      }
    }
    if (valid())
      visit(0, repeated);
  }
  Builder(Labels t, Family &out) : type(t), out(out) {
    for (auto p : perms)
      if (permute(type, p) == type)
        stable.push_back(p);
  }
};
// For each of the ten input pairs, 0 means disjoint with no edge,
// 1 disjoint with one edge, 2 sharing a ray.
Family family() {
  V p = {0, 1, 2, 3, 4};
  if (perms.empty()) {
    do {
      perms.push_back(p);
    } while (next_permutation(p.begin(), p.end()));
  }
  Family out;
  for (int k = 0; k < 59049; k++) {
    int c = k;
    Labels t;
    for (int &v : t) {
      v = c % 3;
      c /= 3;
    }
    bool ok = true;
    for (auto p : perms)
      if (permute(t, p) < t) {
        ok = false;
        break;
      }
    if (!ok)
      continue;
    Builder b(t, out);
    b.run();
  }
  return out;
}
} // namespace five
