// Exact search for four orthonormal triples against four finite POVMs.
// The binary checks one graph. verify.py requests and checks all 62.
#include "../frames/bgraphs51.hpp"
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

#include <set>

using namespace std;
using mask = __uint128_t;
int pc(int x) { return __builtin_popcount(x); }
int cnt(mask x) {
  return __builtin_popcountll(x) + __builtin_popcountll(x >> 64);
}
constexpr int maxMasks = 267; // 4^4-1 ordinary masks plus 12 possible axes
int word[81], G[12], N;
mask ban[4096], W;
int slots[maxMasks], axis[4096];
bool comp[4096][4096];
// A mask lists all selected Alice labels killed by one Bob ray.
void init() {
  N = 0;
  W = 0;
  for (int w = 0; w < 81; ++w) {
    int x = 0;
    for (int i = 0, j = w; i < 4; i++, j /= 3) {
      int k = 3 * i + j % 3;

      x |= 1 << k;
    }
    word[w] = x;
    W |= mask(1) << w;
  }
  for (int a = 1; a < 4096; ++a) {
    axis[a] = -1;
    bool ok = true;
    for (int i = 0; i < 12; i++) {
      if (a == G[i])
        axis[a] = i;
      else if (pc(G[i] & a) > 1)
        ok = false;
    }
    if (!ok)
      continue;
    if (N >= maxMasks)
      throw std::runtime_error("mask bound exceeded");
    slots[N++] = a;
    ban[a] = 0;
    for (int w = 0; w < 81; ++w)
      if (a & word[w])
        ban[a] |= mask(1) << w;
  }
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++)
      comp[slots[i]][slots[j]] = pc(slots[i] & slots[j]) <= 1;
  sort(slots, slots + N,
       [](int i, int j) { return pc(i) == pc(j) ? i < j : pc(i) > pc(j); });
}
using ray = unsigned short;
using Arr = array<ray, 9>;
vector<array<int, 12>> aut;
set<Arr> processed;
long long calls[5], tops[5], vis[5];
// Automorphisms preserving the partition into inputs and the exact graph.
void autos() {
  array<int, 4> p = {0, 1, 2, 3};
  vector<array<int, 3>> perm;
  array<int, 3> q = {0, 1, 2};
  do {
    perm.push_back(q);
  } while (next_permutation(q.begin(), q.end()));
  do {
    for (auto a : perm)
      for (auto b : perm)
        for (auto c : perm)
          for (auto d : perm) {
            array<int, 12> s;
            for (int i = 0; i < 3; i++) {
              s[i] = 3 * p[0] + a[i];
              s[i + 3] = 3 * p[1] + b[i];
              s[i + 6] = 3 * p[2] + c[i];
              s[i + 9] = 3 * p[3] + d[i];
            }
            bool ok = true;
            for (int i = 0; i < 12 && ok; i++)
              for (int j = i + 1; j < 12; j++)
                if (((G[i] >> j) ^ (G[s[i]] >> s[j])) & 1) {
                  ok = false;
                  break;
                }
            if (ok)
              aut.push_back(s);
          }
  } while (next_permutation(p.begin(), p.end()));
}
void nextY(int y, mask rem, vector<ray> pool, int maxnum);
// y inputs remain. For the next input, enumerate a multiset of up to
// nine masks covering at least cut previously uncovered words.
struct Search {
  int y, cut, total;
  mask rem;
  vector<ray> pool;
  Arr L = {};
  int col[12] = {};
  void emit(int d, mask k) {
    if (y == 4) {
      Arr ids = L;
      sort(ids.begin(), ids.end());
      if (processed.count(ids))
        return;
      for (auto &pm : aut) {
        Arr h = {};
        for (int i = 0; i < d; i++)
          for (int z = L[i]; z; z &= z - 1)
            h[i] |= 1 << pm[__builtin_ctz(z)];
        sort(h.begin(), h.end());
        processed.insert(h);
      }
    }
    tops[y]++;
    Y[y] = L;
    if (k == rem) {
      cout << "Candidate cover escaped the screen" << endl;
      for (int t = 4; t >= y; t--) {
        for (int u : Y[t])
          cout << u << " ";
        cout << endl;
      }
      exit(1);
    }
    if (y == 1)
      return;
    vector<ray> next;
    for (int a : pool) {
      bool ok = true;
      for (int i = 0; i < d; i++)
        if (!comp[a][L[i]]) {
          ok = false;
          break;
        }
      if (ok)
        next.push_back(a);
    }
    nextY(y - 1, rem ^ k, std::move(next), cnt(k));
  }
  static Arr Y[5];
  // col[i] lists selected slots killed by i. The four masks h1..h4
  // list labels killing at least 1..4 slots respectively.
  void dfs(int d, int st, mask k, int h1, int h2, int h3, int h4) {
    vis[y]++;
    // A complete frame spans and inserts the identity in every inner
    // product. A unique survivor of a row has to be the same ray.
    if (d >= 3 && cnt(k) <= total) {
      bool ok = true;
      int p = h1;
      int all = (1 << d) - 1;
      while (ok && p) {
        int i = __builtin_ctz(p);
        p &= p - 1;
        if (col[i] == all) {
          ok = false;
          break;
        }
        if (pc(col[i]) == d - 1 && axis[L[__builtin_ctz(col[i] ^ all)]] != i) {
          ok = false;
          break;
        }
        for (int j = 0; j < 12; j++) {
          int left = pc(all ^ (col[i] | col[j]));
          if ((left == 0 && !(G[i] >> j & 1)) ||
              (left == 1 && (G[i] >> j & 1))) {
            ok = false;
            break;
          }
        }
      }
      // A tight triple is orthonormal.
      if (d == 3) {
        for (int i = 0; i < 3; i++)
          if (axis[L[i]] >= 0 && col[axis[L[i]]] != (7 ^ (1 << i)))
            ok = false;
      }
      if (ok)
        emit(d, k);
    }
    if (d == 9)
      return;
    for (int j = st; j < (int)pool.size(); j++) {
      int a = pool[j];
      if (a & h4)
        continue;
      mask t = k & ban[a];
      if (cnt(t) < cut)
        continue;
      bool ok = true;
      for (int i = 0; i < d; i++)
        if (!comp[a][L[i]]) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      for (int p = a; p; p &= p - 1)
        col[__builtin_ctz(p)] |= 1 << d;
      L[d] = a;
      // A singleton signature can occur several times. Larger
      // signatures determine a unique ray.
      dfs(d + 1, j + (pc(a) > 1), t, h1 | a, h2 | (h1 & a), h3 | (h2 & a),
          h4 | (h3 & a));
      L[d] = 0;
      for (int p = a; p; p &= p - 1)
        col[__builtin_ctz(p)] ^= 1 << d;
    }
  }
};
Arr Search::Y[5];
void nextY(int y, mask rem, vector<ray> pool, int maxnum) {
  calls[y]++;
  int cut = (cnt(rem) + y - 1) / y;
  if (maxnum < cut)
    return;
  // DO NOT prune the pool on current threshold for future settings.
  Search z{y, cut, maxnum, rem, std::move(pool)};
  z.dfs(0, 0, rem, 0, 0, 0, 0);
}
int main(int argc, char **argv) {
  const auto &graphs = basis51::bases();
  if (graphs.size() != 62 || argc != 2)
    throw runtime_error("expected 62 graphs and one graph index");
  size_t end = 0;
  int id = stoi(argv[1], &end);
  if (end != string(argv[1]).size() || id < 0 || id >= 62)
    throw runtime_error("invalid graph index");
  const auto &g = *next(graphs.begin(), id);
  copy(g.begin(), g.begin() + 12, G);
  init();
  autos();
  if (aut.empty() || cnt(W) != 81)
    throw runtime_error("initialization error");
  nextY(4, W, vector<ray>(slots, slots + N), 81);
  cout << id << " " << N << " " << aut.size();
  for (int i = 4; i >= 1; i--)
    cout << " " << calls[i] << " " << vis[i] << " " << tops[i];
  cout << endl;
}
