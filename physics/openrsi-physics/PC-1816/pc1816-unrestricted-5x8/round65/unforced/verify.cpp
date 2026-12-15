// Four-input incidence count. The block generator is adapted from Round 63.
#include "../../round62/count/systems.hpp"
#include <map>
#include <tuple>
using Row = array<int, 4>;
constexpr int shapes[] = {0x0003, 0x0016, 0x0035, 0x003c, 0x012c,
                          0x013c, 0x016a, 0x035a, 0x116a};
constexpr int weights[] = {3665, 2495, 3877, 4112, 2866, 1346, 3640, 2744, 125};
constexpr int room(int w) {
  return 46368 * 8 + 3696 * w - 672 * 12 - 1080 * 512;
}
constexpr int limit = 55;
using Shape = array<int, 4>;
struct Item {
  int cost, w, b, p;
  Shape code;
  bool operator<(const Item &other) const {
    return tie(cost, w, b, p, code) <
           tie(other.cost, other.w, other.b, other.p, other.code);
  }
};
vector<Item> z;
int rev[65536], W, budget;
map<int, int> ids;
int f(int x) {
  if (!ids.count(x))
    ids[x] = ids.size() + 1;
  return ids[x];
}
const int inf = 10000000;
struct Price {
  int cost = inf;
  vector<int> items;
};
vector<Price> scores;
int idx(Shape a) {
  sort(a.begin(), a.end());
  int r = 0;
  for (int j : a)
    r = r * (ids.size() + 1) + j;
  return r;
}
int ck[4][4] = {};
int cur[4] = {};
long long seen[5] = {}, paired = 0;

using Matrix = array<Shape, 4>;
map<Item, set<Matrix>> table;
int opt[4]; // Which record was chosen for each of the four columns?
using Key = array<int, 8>;
map<Key, bool> memo;
// For four fixed centers k and a selected opposing input with block codes f,
// check that all answers see 64 completions.
map<pair<int, int>, vector<Shape>> db;
const vector<Shape> &look(int h, int code) {
  auto key = make_pair(h, code);
  if (db.count(key))
    return db[key];
  set<Shape> unique;
  for (auto m : table.at(z[h])) {
    for (int j = 0; j < 4; j++)
      if (z[h].code[j] == code) {
        Shape r{};
        for (int i = 0; i < 4; i++)
          for (int a : m[(j + 1) % 4])
            for (int b : m[(j + 2) % 4])
              for (int c : m[(j + 3) % 4])
                if ((a | b | c | m[j][i]) == 15)
                  r[i]++;
        sort(r.begin(), r.end());
        unique.insert(r);
      }
  }
  auto &v = db[key];
  v.assign(unique.begin(), unique.end());
  return v;
}
bool check(int *k, int j, bool flip) {
  Key key{};
  for (int i = 0; i < 4; i++) {
    key[i] = k[i];
    key[i + 4] = flip ? rev[ck[j][i]] : ck[i][j];
  }
  if (memo.count(key))
    return memo[key];
  using Ptr = const vector<Shape> *;
  Ptr lists[4];
  for (int i = 0; i < 4; i++)
    lists[i] = &look(k[i], key[i + 4]);
  sort(lists, lists + 4, [](Ptr x, Ptr y) { return x->size() < y->size(); });
  // Maximal contribution of the remaining blockers to any one answer.
  Shape maxima[5] = {};
  for (int i = 3; i >= 0; i--) {
    maxima[i] = maxima[i + 1];
    int hi = 0;
    for (auto a : *lists[i])
      hi = max(hi, a[3]);
    for (int &x : maxima[i])
      x += hi;
  }
  auto go = [&](auto &&self, int d, Shape sum) -> bool {
    if (sum[0] + maxima[d][0] < 64)
      return false;
    if (d == 4)
      return true;
    for (auto a : *lists[d]) {
      do {
        Shape u{};
        for (int i = 0; i < 4; i++)
          u[i] = sum[i] + a[i];
        // Arbitrary permutations remain at the next input.
        sort(u.begin(), u.end());
        if (self(self, d + 1, u))
          return true;
      } while (d && next_permutation(a.begin(), a.end()));
    }
    return false;
  };
  return memo[key] = go(go, 0, Shape{});
}
long long total = 0;
// Once the four rows are fixed, test all column records with these codes.
void finish(int j, int w, int cost, int b, int p, int *indexes) {
  if (cost > budget || w > W)
    return;
  if (j == 4) {
    if (b < 256 || p < 6 || w != W)
      return;
    total++;
    for (int a = 0; a < 4; a++)
      if (!check(cur, a, false) || !check(opt, a, true))
        return;

    ++paired;
    return;
  }
  for (int i : scores[indexes[j]].items) {
    auto &t = z[i];
    if (cost + t.cost > budget)
      break;
    opt[j] = i;
    finish(j + 1, w + t.w, cost + t.cost, b + t.b, p + t.p, indexes);
  }
}
// Rows in nondecreasing order of slack. The first row fixes the column order.
void go(int n = 0, int first = 0, int s = 0, int w = 0, int b = 0, int p = 0) {
  seen[n]++;
  for (int i = first; i < (int)z.size(); i++) {
    auto &t = z[i];
    int m = s + t.cost;
    if (s + t.cost * (4 - n) > budget / 2)
      break;
    if (n == 3 && (b + t.b < 256 || p + t.p < 6))
      continue;
    cur[n] = i;
    Shape c = t.code;
    do {
      int bound = s + t.cost * (4 - n), indices[4];
      for (int j = 0; j < 4; j++) {
        ck[n][j] = c[j];
        Shape need = {};
        for (int k = 0; k <= n; k++)
          need[k] = rev[ck[k][j]];
        indices[j] = idx(need);
        bound += scores[indices[j]].cost;
        if (bound > budget)
          break;
      }
      if (bound > budget)
        continue;
      if (n == 3) {
        seen[4]++;
        finish(0, w + t.w, m, 0, 0, indices);
      } else
        go(n + 1, i, m, w + t.w, b + t.b, p + t.p);
    } while (n && next_permutation(c.begin(), c.end()));
  }
}
void require(bool condition) {
  if (!condition)
    throw runtime_error("verification failed");
}
int norm(Row r) {
  int best = 65536;
  Row p = {1, 2, 4, 8};
  do {
    Row a = {};
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < 4; k++)
        if (r[j] >> k & 1)
          a[j] |= p[k];
    sort(a.begin(), a.end());
    int z = 0;
    for (int m : a)
      z = z * 16 + m;
    best = min(best, z);
  } while (next_permutation(p.begin(), p.end()));
  return best;
}

struct Block {
  Row masks = {}, degrees = {};

  int charge = 0, hits = 0, code = 0;
  void update() {
    Row transpose{};
    hits = 0;
    for (int i = 0; i < 4; i++) {
      hits += degrees[i];
      for (int j = 0; j < 4; j++)
        if (masks[i] >> j & 1)
          transpose[j] |= 1 << i;
    }
    int a = norm(masks), b = norm(transpose);
    charge = 0;
    for (int i = 0; i < 9; i++)
      if (min(a, b) == shapes[i])
        charge = ((a < b) - (a > b)) * weights[i];
    code = f(a);
    int other = f(b);
    require(!rev[code] || rev[code] == other);
    rev[code] = other;
  }
};
struct Enumeration {
  vector<Block> options[4];
  long long tables = 0;
  void fill(int i, Block b, int n, int start) {
    b.update();
    options[i].push_back(b);
    if (n == 4)
      return;
    for (int j = start; j < 4; j++)
      if (b.degrees[j] < 2) {
        Block c = b;
        c.masks[n] = 1 << j;
        c.degrees[j]++;
        fill(i, c, n + 1, j);
      }
  }
  void operator()(array<Group, 4> g) {
    for (auto &s : g) {
      for (int v : s.m)
        if (pc(v) > 2)
          return;
      for (int v : s.d)
        if (v > 2)
          return;
    }
    sort(g.begin(), g.end(), [](auto &a, auto &b) { return a.n < b.n; });
    for (int i = 0; i < 4; i++) {
      Block b;
      copy_n(g[i].m, 4, b.masks.begin());
      copy_n(g[i].d, 4, b.degrees.begin());
      options[i].clear();
      fill(i, b, g[i].n, 0);
    }
    for (const Block &a : options[0])
      for (const Block &b : options[1]) {
        // T[s] counts choices covering s, U[s] disjoint singleton choices with
        // union s.
        int T[16] = {}, U[16] = {};
        for (int x : a.masks)
          for (int y : b.masks) {
            T[x | y]++;
            if (pc(x) == 1 && pc(y) == 1 && x != y)
              U[x | y]++;
          }
        for (int k = 1; k < 16; k *= 2)
          for (int j = 0; j < 16; j++)
            if (!(j & k))
              T[j] += T[j | k];
        for (const Block &c : options[2]) {
          int N[16] = {}, P[16] = {};
          for (int x : c.masks)
            for (int y = 0; y < 16; y++) {
              N[y] += T[15 ^ (x | y)];
              if (pc(x) == 1 && pc(y) == 1 && x != y)
                P[y] += U[15 ^ (x | y)];
            }
          for (const Block &d : options[3]) {

            int w = 0;
            bool eligible = true;
            for (int j = 0; j < 4; ++j) {
              int h = a.degrees[j] + b.degrees[j] + c.degrees[j] + d.degrees[j];
              if (h < 2)
                eligible = false;
              int p = (a.degrees[j] == 1) + (b.degrees[j] == 1) +
                      (c.degrees[j] == 1) + (d.degrees[j] == 1);
              int q = (h - p) / 2;
              // p single-hit groups and q double-hit groups at slot j.
              w += p * q + 2 * q * (q - 1);
            }
            if (!eligible ||
                max({a.hits + b.hits, a.hits + c.hits, a.hits + d.hits,
                     b.hits + c.hits, b.hits + d.hits, c.hits + d.hits}) > 12)
              continue;
            int B = 0, priv = 0;
            for (int x : d.masks) {
              B += N[x];
              priv += P[x];
            }
            if (!B)
              continue;
            tables++;
            priv = min(priv, 6);
            int cost = 46368 + 3696 * w - 672 * priv - 1080 * B + a.charge +
                       b.charge + c.charge + d.charge;
            require(cost >= 0);
            if (cost > room(limit))
              continue;
            array<const Block *, 4> blocks = {&a, &b, &c, &d};
            sort(blocks.begin(), blocks.end(),
                 [](auto x, auto y) { return x->code < y->code; });
            Item entry{cost, w, B, priv, {}};
            Matrix m{};
            for (int i = 0; i < 4; i++) {
              entry.code[i] = blocks[i]->code;
              m[i] = blocks[i]->masks;
            }
            table[entry].insert(m);
          }
        }
      }
  }
};
int main() {
  Systems<4> sys;
  Enumeration e;
  for (const auto &s : sys.representatives)
    sys.run(e, s);
  cout << e.tables << " local tables, all inequalities passed" << endl;
  require(e.tables == 16552443);
  require(room(51) < 0);
  for (auto &p : table)
    z.push_back(p.first);
  int k = ids.size() + 1;
  require(k <= 48);
  scores.resize(k * k * k * k);
  // Minimum cost for completing a partial column and exact candidates
  // for each full column. Zero is reserved for unspecified codes.
  for (int i = 0; i < (int)z.size(); i++) {
    for (int j = 1; j < 16; j++) {
      Shape a = z[i].code;
      for (int v = 0; v < 4; v++)
        if (!(j >> v & 1))
          a[v] = 0;
      auto &sc = scores[idx(a)];
      sc.cost = min(sc.cost, z[i].cost);
      if (j == 15)
        sc.items.push_back(i);
    }
  }
  for (W = 52; W <= limit; W++) {
    budget = room(W);
    total = paired = 0;
    fill_n(seen, 5, 0);
    go();
    cout << "W=" << W << " complete rows " << seen[4] << ", aligned " << total
         << ", survivors " << paired << endl;
    require(paired == 0);
  }
}
