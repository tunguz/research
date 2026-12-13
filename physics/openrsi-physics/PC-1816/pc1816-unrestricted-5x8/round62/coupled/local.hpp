// Simultaneous four-slot inequalities and enumeration of high-coverage forms.
#include "../count/systems.hpp"
#include <map>
using F = array<int, 4>;
using S = array<F, 4>;
using U = unsigned long long;
using Masks = array<U, 4>;
int bits(U v) { return __builtin_popcountll(v); }
void require(bool test) {
  if (!test)
    throw runtime_error("failed exact check");
}
vector<array<int, 16>> orders;
int cost[65536];
int code(const F &f) {
  int k = 0;
  for (int v : f)
    k = 16 * k + v;
  return k;
}
void prepare() {
  F p = {1, 2, 4, 8};
  do {
    array<int, 16> perm{};
    for (int v = 1; v < 16; v++)
      perm[v] = perm[v & (v - 1)] | p[__builtin_ctz(v)];
    orders.push_back(perm);
  } while (next_permutation(p.begin(), p.end()));
  // The lookup is evaluated on the smaller of the row/column permutation
  // minima for a block and its transpose. Its sign reverses on transposition.
  const map<int, int> weights = {
      {0x0003, 4},  {0x0007, 20}, {0x0016, 5},   {0x0017, 16}, {0x001e, 19},
      {0x0035, 4},  {0x003c, 13}, {0x003d, 16},  {0x011e, 9},  {0x0127, 12},
      {0x012c, 6},  {0x012d, 35}, {0x013c, 8},   {0x013e, 5},  {0x016a, 5},
      {0x016b, 8},  {0x0359, -8}, {0x035a, 9},   {0x035e, 40}, {0x112e, -40},
      {0x116a, -4}, {0x124b, 7},  {0x125e, -40}, {0x127c, 4},  {0x16ad, -40}};
  auto norm = [](F a) {
    int best = 65536;
    for (auto &perm : orders) {
      F g;
      for (int i = 0; i < 4; i++)
        g[i] = perm[a[i]];
      sort(g.begin(), g.end());
      best = min(best, code(g));
    }
    return best;
  };
  for (int x = 0; x < 65536; x++) {
    F a = {}, t = {};
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++)
        if (x >> (i * 4 + j) & 1) {
          a[i] |= 1 << j;
          t[j] |= 1 << i;
        }
    int i = norm(a), j = norm(t);
    auto it = weights.find(min(i, j));
    cost[code(a)] = it == weights.end() ? 0
                                        : (i < j   ? 1
                                           : i > j ? -1
                                                   : 0) *
                                              it->second;
  }
}
S canonical(S s) {
  S best = s;
  for (auto &p : orders) {
    S g = s;
    for (auto &f : g) {
      for (int &x : f)
        x = p[x];
      sort(f.begin(), f.end());
    }
    sort(g.begin(), g.end());
    best = min(best, g);
  }
  return best;
}
struct Block {
  F deg = {}, row = {};
  int within = 0, charge = 0, hits = 0;
  int triples = 0;
  bool balanced = false;
};
struct Local {
  vector<Block> opts[4];
  set<pair<int, S>> high;
  long long seen[3] = {};
  int best[3] = {-999, -999, -999};
  int simple = 0, repeat = -999, peak = 0;
  int mode;
  void fill(int i, Block &a, int n, int start) {
    a.charge = cost[code(a.row)];
    int doub = 0;
    for (int v : a.row)
      doub += pc(v) == 2;
    a.balanced = mode == 0 && doub <= 1 && a.within <= 1 && a.hits <= 4;
    if (a.triples <= 1)
      opts[i].push_back(a);
    if (n == 4 || a.triples > 1)
      return;
    for (int j = start; j < 4; j++)
      if (a.deg[j] < (mode == 2 ? 3 : 2)) {
        a.row[n] = 1 << j;
        a.within += a.deg[j]++;
        a.hits++;
        a.triples += a.deg[j] == 3;
        fill(i, a, n + 1, j);
        a.triples -= a.deg[j] == 3;
        a.hits--;
        a.within -= --a.deg[j];
        a.row[n] = 0;
      }
  }
  void enumerate(array<Group, 4> g) {
    int taken = 0, J = 0, same = 0, center = -1;
    for (auto &s : g) {
      int block = 0;
      for (int z : s.m)
        if (z) {
          if (pc(z) == 3)
            center = __builtin_ctz(15 ^ z);
          // Complementary double hits within and across inputs.
          if (pc(z) == 2) {
            int mask = 1 << (15 ^ z);
            J += !!(taken & mask);
            same += !!(block & mask);
            taken |= 1 << z;
            block |= 1 << z;
          }
        }
    }
    if ((center >= 0) != (mode == 1))
      return;
    if (mode == 2 && J > 0)
      return;
    sort(g.begin(), g.end(),
         [](const auto &a, const auto &b) { return a.n < b.n; });
    for (int i = 0; i < 4; i++) {
      opts[i].clear();
      Block a;
      for (int j = 0; j < 4; j++) {
        a.row[j] = g[i].m[j];
        a.deg[j] = g[i].d[j];
        if (a.deg[j] > (mode == 2 ? 3 : 2))
          return;
        a.hits += a.deg[j];
        a.within += a.deg[j] * (a.deg[j] - 1) / 2;
        a.triples += a.deg[j] == 3;
      }
      fill(i, a, g[i].n, 0);
    }
    for (auto &a : opts[0])
      for (auto &b : opts[1]) {
        int T[16] = {};
        for (int r : a.row)
          for (int s : b.row)
            T[r | s]++;
        for (int k = 1; k < 16; k *= 2)
          for (int j = 0; j < 16; j++)
            if (!(j & k))
              T[j] += T[j | k];
        for (auto &c : opts[2]) {
          int N[16] = {};
          for (int r : c.row)
            for (int j = 0; j < 16; j++)
              N[j] += T[15 ^ (r | j)];
          for (auto &d : opts[3]) {
            if (mode == 2 && a.triples + b.triples + c.triples + d.triples != 1)
              continue;
            if (mode == 1 &&
                a.deg[center] + b.deg[center] + c.deg[center] + d.deg[center] !=
                    2)
              continue;
            int m = a.hits + b.hits + c.hits + d.hits;
            if (m < 8)
              continue;
            seen[mode]++;
            int B = 0;
            for (int r : d.row)
              B += N[r];
            int V = -a.within - b.within - c.within - d.within;
            for (int j = 0; j < 4; j++) {
              int t = a.deg[j] + b.deg[j] + c.deg[j] + d.deg[j];
              V += t * (t - 1) / 2;
            }
            int score = B - V + a.charge + b.charge + c.charge + d.charge -
                        10 * (mode == 1 ? 2 : J);
            best[mode] = max(best[mode], score);
            if (mode == 0) {
              if (!J)
                simple = max(simple, B);
              if (J == 1 && same == 1)
                repeat = max(repeat, B - 7 * m);
              if (a.balanced && b.balanced && c.balanced && d.balanced) {
                peak = max(peak, B);
                if (B >= 61)
                  high.emplace(-B, canonical({a.row, b.row, c.row, d.row}));
              }
            }
          }
        }
      }
  }
  void operator()(array<Group, 4> g) {
    for (mode = 0; mode < 3; mode++)
      enumerate(g);
  }
  vector<pair<int, S>> run() {
    prepare();
    Systems<4> sys;
    for (auto &base : sys.representatives)
      sys.run(*this, base);
    for (int i = 0; i < 3; i++) {
      cout << "Case " << i << ", systems " << seen[i] << ", max score "
           << best[i] << endl;
      require(seen[i] > 0 && best[i] <= 37);
    }
    cout << "No complementary pair: " << simple
         << ", one within-input pair, max B-7m: " << repeat << endl;
    require(simple <= 88 && repeat <= -40);
    require(8 * 37 + 2 * 96 + 2 * 10 < 512);
    for (int r : {3, 4})
      require((4 - r) * 88 + 7 * (4 * r + 28) - 40 * r < 256);
    cout << "Sparse blocks, max " << peak
         << ", forms with at least 61: " << high.size() << endl;
    require(peak == 67 && high.size() == 81);
    vector<pair<int, S>> ans;
    for (auto &h : high)
      ans.push_back({-h.first, h.second});
    return ans;
  }
};
