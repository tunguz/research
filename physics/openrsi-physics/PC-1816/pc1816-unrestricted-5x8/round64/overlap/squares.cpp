// All high-density submatrices on two inputs of each party in the absence of
// forced replies.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
#ifdef NDEBUG
#error "Enable assertions"
#endif
using namespace std;
using Grid = array<int, 8>;
int bits(int a) { return __builtin_popcount(unsigned(a)); }
bool allowed[256][256];
bool valid(int x) { return bits(x & 15) <= 2 && bits(x >> 4) <= 2; }
vector<int> masks;
vector<array<int, 256>> orders;
set<Grid> squares;
Grid rows{};
int degree[8]{};
int weight(int x) { return bits(x) * 256 + x; }

Grid transpose(Grid r) {
  Grid g{};
  for (int i = 0; i < 8; i++)
    for (int j = 0; j < 8; j++)
      g[j] |= (r[i] >> j & 1) << i;
  return g;
}

// Largest labeled representative with a fixed choice of which party is first.
Grid canonical(Grid r) {
  Grid best{};
  for (auto &p : orders) {
    Grid v;
    for (int i = 0; i < 8; i++)
      v[i] = p[r[i]];
    sort(v.begin(), v.begin() + 4, greater<int>());
    sort(v.begin() + 4, v.end(), greater<int>());
    if (lexicographical_compare(v.begin(), v.begin() + 4, v.begin() + 4,
                                v.end()))
      rotate(v.begin(), v.begin() + 4, v.end());
    best = max(best, v);
  }
  return best;
}

void partition() {
  int high = 0;
  for (int d : degree)
    high += d >= 3;
  if (high > 6)
    return;
  high = 0;
  for (int v : rows)
    high += bits(v) >= 3;
  if (high > 6)
    return;
  // Require the last answer to be in the second input by exchanging inputs.
  for (int mask = 1; mask < 128; mask++)
    if (bits(mask) == 4) {
      Grid r{};
      int a = 0, b = 4;
      for (int k = 0; k < 8; k++)
        r[mask >> k & 1 ? a++ : b++] = rows[k];
      Grid n = transpose(r);
      bool ok = true;
      for (int k = 0; k < 8 && ok; k++) {
        if (!valid(n[k]))
          ok = false;
        for (int j = 0; j < k; j++)
          if (!allowed[n[k]][n[j]])
            ok = false;
      }
      if (ok)
        squares.insert(max(canonical(r), canonical(n)));
    }
}

// The first five prefixes alone suffice as a speedup. Ties can be kept.
bool maximal(int i) {
  for (auto &p : orders) {
    Grid tmp{};
    for (int j = 0; j <= i; j++)
      tmp[j] = weight(p[rows[j]]);
    sort(tmp.begin(), tmp.begin() + i + 1, greater<int>());
    int l = 0;
    while (l <= i && tmp[l] == weight(rows[l]))
      l++;
    if (l <= i && tmp[l] > weight(rows[l]))
      return false;
  }
  return true;
}

void enumerate(int i, int total, int start) {
  if (i == 8) {
    partition();
    return;
  }
  for (int t = start; t < int(masks.size()); t++) {
    int u = masks[t];
    if (total + (8 - i) * bits(u) < 22)
      break;
    bool ok = true;
    for (int j = 0; j < i; j++)
      if (!allowed[rows[j]][u])
        ok = false;
    for (int k = 0; k < 8 && ok; k++)
      if ((u >> k & 1) && degree[k] >= 4)
        ok = false;
    if (!ok)
      continue;
    rows[i] = u;
    if (i < 5 && !maximal(i))
      continue;
    for (int k = 0; k < 8; k++)
      degree[k] += u >> k & 1;
    enumerate(i + 1, total + bits(u), t);
    for (int k = 0; k < 8; k++)
      degree[k] -= u >> k & 1;
  }
}
int main() {
  for (int x = 0; x < 256; x++) {
    if (valid(x))
      masks.push_back(x);
    for (int y = 0; y < 256; y++) {
      int u = x | y;
      int a = bits(u & 15), b = bits(u >> 4);
      allowed[x][y] = bits(x & y) <= 1 && !(min(a, b) == 3 && max(a, b) == 4);
    }
  }
  sort(masks.begin(), masks.end(),
       [](int a, int b) { return weight(a) > weight(b); });
  Grid a = {0, 1, 2, 3, 4, 5, 6, 7};
  for (int v : {0, 4})
    do {
      do {
        array<int, 256> p{};
        for (int x = 0; x < 256; x++)
          for (int j = 0; j < 8; j++)
            if (x >> j & 1)
              p[x] |= 1 << (a[j] ^ v);
        orders.push_back(p);
      } while (next_permutation(a.begin() + 4, a.end()));
    } while (next_permutation(a.begin(), a.begin() + 4));
  assert(orders.size() == 1152);
  enumerate(0, 0, 0);
  assert(squares.size() == 6899);
  for (Grid r : squares) {
    for (int x : r)
      cout << x << " ";
    cout << "\n";
  }
}
