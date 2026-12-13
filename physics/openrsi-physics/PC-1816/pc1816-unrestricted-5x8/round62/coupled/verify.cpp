#include "local.hpp"
int bot(U v) { return __builtin_ctzll(v); }
struct Entry {
  S g;
  Masks words;
  Masks pairs;
  int total, more;
};
int eval(const S &g, Masks &w) {
  int cnt = 0;
  for (int i = 0; i < 4; i++) {
    U v = 0;
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < 4; k++)
        for (int l = 0; l < 4; l++)
          if ((g[0][i] | g[1][j] | g[2][k] | g[3][l]) == 15)
            v |= 1ULL << (16 * j + 4 * k + l);
    w[i] = v;
    cnt += bits(v);
  }
  return cnt;
}
Masks pairs(S &g) {
  Masks p = {};
  for (int i = 0; i < 16; i++)
    for (int j = 0; j < i; j++)
      if (g[i / 4][i % 4] & g[j / 4][j % 4])
        p[i / 4] |= 1ULL << ((i % 4) * 16 + j);
  return p;
}
int rem(Masks a, Masks b) {
  int z = 0;
  for (int i = 0; i < 4; i++)
    z += bits(a[i] & ~b[i]);
  return z;
}
bool allowed(int a, int b, int c, int d) {
  if ((a & b) && (c & d))
    return false;
  return !((a | b) == 15 && bits(c | d) == 3) &&
         !((c | d) == 15 && bits(a | b) == 3);
}
struct Check {
  vector<Entry> cand;
  S a, b, m;
  Masks base;
  int limit;
  void gen(int t = 0, int used = 0) {
    // A complete ordering of the second form, in the labels of the first.
    if (t == 4) {
      Masks w;
      int z = eval(m, w);
      int extra = rem(w, base);
      if (extra >= limit)
        cand.push_back({m, w, pairs(m), z, extra});
      return;
    }
    for (int i = 0; i < 4; i++)
      if (!(used >> i & 1)) {
        if (i && b[i] == b[i - 1] && !(used >> (i - 1) & 1))
          continue;
        m[t] = b[i];
        do {
          bool valid = true;
          for (int k = 0; k <= t && valid; k++)
            for (int l = 0; l < 4 && valid; l++)
              for (int r = 0; r < (k == t ? l : 4); r++)
                if (!allowed(a[k][r], a[t][l], m[k][r], m[t][l])) {
                  valid = false;
                  break;
                }
          if (valid)
            gen(t + 1, used | 1 << i);
        } while (next_permutation(m[t].begin(), m[t].end()));
      }
  }
  void run(const vector<pair<int, S>> &types, int t) {
    a = types[t].second;
    int A = eval(a, base);
    limit = (257 - 2 * A) / 2;
    for (auto &[z, g] : types)
      if (z <= A && z >= limit) {
        b = g;
        gen();
      }
    sort(cand.begin(), cand.end(),
         [](auto &a, auto &b) { return a.more > b.more; });
    int n = cand.size();
    long long edges = 0, triples = 0;
    int np = 0;
    require(A == types[t].first);
    // Inverted index. A bit indicates a candidate that already charges
    // the specified pair of Alice labels at one Bob slot.
    vector<array<U, 256>> conflict((n + 63) / 64);
    for (int i = 0; i < n; i++)
      for (int h = 0; h < 4; h++)
        for (U v = cand[i].pairs[h]; v; v &= v - 1)
          conflict[i / 64][h * 64 + bot(v)] |= 1ULL << (i % 64);
    for (auto &x : cand) {
      if (x.more * 3 < 256 - A)
        break;
      np++;
      // Among the final two choices one must cover at least half.
      int need = (257 - A - x.more) / 2;
      int bad[256], nb = 0;
      Masks cov{};
      for (int h = 0; h < 4; h++) {
        cov[h] = base[h] | x.words[h];
        for (U v = x.pairs[h]; v; v &= v - 1)
          bad[nb++] = h * 64 + bot(v);
      }
      for (int first = 0; first < n && cand[first].more >= need; first += 64) {
        U blocked = 0;
        auto &tab = conflict[first / 64];
        for (int i = 0; i < nb; i++)
          blocked |= tab[bad[i]];
        for (U v = ~blocked; v; v &= v - 1) {
          int k = first + bot(v);
          if (k >= n || cand[k].more < need)
            break;
          auto &y = cand[k];
          if (y.more > x.more)
            continue;
          edges++;
          if (rem(y.words, cov) < need)
            continue;
          triples++;
        }
      }
    }
    cout << "First " << t << " candidate lists " << n << ", second choices "
         << np << ", compatible pairs " << edges << ", triples " << triples
         << endl;
    require(triples == 0);
  }
};

int main() {
  Local local;
  auto types = local.run();
  int count = 0;
  for (int i = 0; i < int(types.size()) && types[i].first >= 64; i++) {
    Check c;
    c.run(types, i);
    count++;
  }
  require(count == 12);
  cout << "PASS disjoint replies and sparse block exclusion" << endl;
}
