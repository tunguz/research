// Orthogonality and word-cover enumeration, maximal-entanglement
// projective measurements. See PROJECTIVE.md for the reduction.
#include "bgraphs51.hpp"
#include <cstdint>
#include <stdexcept>
using namespace std;
using basis51::bit;
using basis51::count;
using basis51::Graph;
using basis51::join;
using basis51::ok;
Graph G;
using Mask = __uint128_t;
int weight(Mask v) {
  return __builtin_popcountll(uint64_t(v)) +
         __builtin_popcountll(uint64_t(v >> 64));
}
unsigned word[81];
using Pattern = array<int, 3>;
struct Data {
  Mask mask;
  Pattern axes;
};
vector<Data> sets;
set<Pattern> seen;

// Test two different candidate patterns. Two common Alice neighbours
// identify an axis. If a shared axis with just one Alice neighbour is
// possible and no other is forced, keep the pair unconditionally.
bool pair_ok(Pattern a, Pattern b) {
  int id[6];
  for (int i = 0; i < 6; i++) {
    id[i] = 12 + i;
    unsigned u = i < 3 ? a[i] : b[i - 3];
    for (int j = 0; j < 12; j++)
      if (G[j] == u)
        id[i] = j;
  }
  bool shared = false, optional = false;
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++) {
      if (count(a[i] & b[j]) > 1) {
        if (a[i] != b[j] || shared)
          return false;
        shared = true;
        id[j + 3] = id[i];
      } else if (a[i] == b[j])
        optional = true;
    }
  if (!shared && optional)
    return true;
  unsigned h[18] = {};
  for (int i = 0; i < 12; i++)
    h[i] = G[i];
  for (int i = 0; i < 6; i++)
    if (id[i] >= 12) {
      int x = id[i];
      unsigned u = i < 3 ? a[i] : b[i - 3];
      h[x] |= u;
      while (u) {
        h[__builtin_ctz(u)] |= bit(x);
        u &= u - 1;
      }
    }
  for (int i = 0; i < 6; i++)
    for (int j = i + 1; j < 6; j++)
      if (i / 3 == j / 3) {
        h[id[i]] |= bit(id[j]);
        h[id[j]] |= bit(id[i]);
      }
  for (int i = 0; i < 18; i++)
    for (int j = 0; j < i; j++)
      if (count(h[i] & h[j]) > 1)
        return false;
  return true;
}
constexpr int blocks = 32;
using Bits = array<uint64_t, blocks>;
Bits compatible[64 * blocks];
int static_size[64 * blocks];
vector<int> trace;
long long nodes = 0, emitted = 0;
void record_cover(int final) {
  // A minimum cover has a private word at every selected input. This
  // avoids recounting larger families with redundant members.
  trace.push_back(final);
  bool minimal = true;
  for (int i : trace) {
    Mask private_words = sets[i].mask;
    for (int j : trace)
      if (i != j)
        private_words &= ~sets[j].mask;
    if (!private_words) {
      minimal = false;
      break;
    }
  }
  if (minimal) {
    emitted++;
    for (int i : trace)
      for (auto z : sets[i].axes)
        cout << z << " ";
    cout << "\n";
  }
  trace.pop_back();
}
// Branch by a column covering the largest number of remaining words
// in a putative minimum cover. Its contribution must be >=ceil(w/k).
// Remove each tested candidate before branching on later alternatives.
void cover(Mask left, int k, Bits live) {
  nodes++;
  int w = weight(left), required = (w + k - 1) / k;
  vector<pair<int, int>> heavy;
  bool stop = false;
  for (int b = 0; b < blocks && !stop; b++) {
    auto bits = live[b];
    while (bits) {
      int i = 64 * b + __builtin_ctzll(bits);
      bits &= bits - 1;
      if (static_size[i] < required) {
        stop = true;
        break;
      }
      int got = weight(sets[i].mask & left);
      if (got == w)
        record_cover(i);
      else if (got >= required)
        heavy.emplace_back(got, i);
      if (!got || got == w)
        live[b] &= ~(uint64_t(1) << (i % 64));
    }
  }
  if (k == 1 || heavy.empty())
    return;
  sort(heavy.rbegin(), heavy.rend());
  for (auto [got, i] : heavy) {
    live[i / 64] &= ~(uint64_t(1) << (i % 64));
    Bits child;
    for (int z = 0; z < blocks; z++)
      child[z] = live[z] & compatible[i][z];
    trace.push_back(i);
    cover(left & ~sets[i].mask, k - 1, child);
    trace.pop_back();
  }
}

// Choose extra incidences of an Alice basis against the new axes.
// No extra zero is possible if an existing Alice axis in the Bob
// basis already hits this basis, including the case of a shared ray.
void extend(int x, Graph g, array<int, 3> b, int n) {
  if (x == 4) {
    if (!ok(g))
      return;
    Mask m = 0;
    for (int t = 0; t < 81; t++)
      if ((g[b[0]] & word[t]) && (g[b[1]] & word[t]) && (g[b[2]] & word[t]))
        m |= Mask(1) << t;
    if (m) {
      Pattern p;
      for (int t = 0; t < 3; t++)
        p[t] = g[b[t]] & 4095;
      sort(p.begin(), p.end());
      if (seen.insert(p).second)
        sets.push_back({m, p});
    }
    return;
  }
  unsigned block = 7u << (3 * x);
  extend(x + 1, g, b, n);
  for (int z : b)
    if (z < 12 && (g[z] & block))
      return;
  for (int i = 3 * x; i < 3 * x + 3; i++)
    for (int k = n; k < 3; k++) {
      Graph h = g;
      join(h, i, b[k]);
      extend(x + 1, h, b, n);
    }
}
void collect(int n, array<int, 3> b, int start) {
  auto t = b;
  Graph g = G;
  for (int i = n; i < 3; i++) {
    t[i] = 12 + i;
    for (int j = 0; j < i; j++)
      join(g, t[i], t[j]);
  }
  extend(0, g, t, n);
  if (n == 3)
    return;
  for (int i = start; i < 12; i++) {
    bool good = true;
    for (int j = 0; j < n; j++)
      if (!(G[i] & bit(b[j])))
        good = false;
    if (good) {
      b[n] = i;
      collect(n + 1, b, i + 1);
    }
  }
}

int main(int argc, char **argv) {
  if (argc != 2)
    throw runtime_error("supply 7 or 8");
  int k = stoi(argv[1]);
  if (k != 7 && k != 8)
    throw runtime_error("unsupported cover limit");
  auto &family = basis51::bases();
  if (family.size() != 62)
    throw runtime_error("unexpected graph count");
  for (int t = 0; t < 81; t++) {
    int v = t;
    for (int x = 0; x < 4; x++) {
      word[t] |= bit(3 * x + v % 3);
      v /= 3;
    }
  }
  for (const auto &g : family) {
    G = g;
    seen.clear();
    sets.clear();
    collect(0, {}, 0);
    sort(sets.begin(), sets.end(), [](const auto &a, const auto &b) {
      if (weight(a.mask) != weight(b.mask))
        return weight(a.mask) > weight(b.mask);
      return a.axes < b.axes;
    });
    if (sets.size() > 64 * blocks)
      throw runtime_error("candidate array bound");
    Bits pool = {};
    for (int a = 0; a < int(sets.size()); a++) {
      compatible[a].fill(0);
      static_size[a] = weight(sets[a].mask);
      pool[a / 64] |= uint64_t(1) << (a % 64);
      for (int b = 0; b < a; b++)
        if (pair_ok(sets[a].axes, sets[b].axes)) {
          compatible[a][b / 64] |= uint64_t(1) << (b % 64);
          compatible[b][a / 64] |= uint64_t(1) << (a % 64);
        }
    }
    cover((Mask(1) << 81) - 1, k, pool);
  }
  cerr << family.size() << " graphs, " << nodes << " nodes, " << emitted
       << " minimal covers" << endl;
}
