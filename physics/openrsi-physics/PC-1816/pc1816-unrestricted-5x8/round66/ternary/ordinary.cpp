// Adapt the Round 61 singleton optimizer to length 3555 with quad hits.
#include "../../round61/count/systems.hpp"
#include <map>
#ifdef NDEBUG
#error "enable assertions"
#endif

// Local key = score, long pairs, triples, quadruples, short pairs,
// long-long and short-long cross charges.
using Key = array<int, 7>;
using Stats = array<int, 4>; // bit set of short pairs, words per short answer
using Table = map<Key, set<Stats>>;
constexpr int need = 375 * 30 - 30 * 147 - 3 * 282 - 75 * 21 - 45 * 20;
constexpr int max_local = 906;
constexpr int cutoff = need - 3 * max_local;
static_assert(need == 3519 && cutoff == 801);
struct Check {
  static constexpr int K = 5, M = 1 << K;
  struct choice {
    int n, d, pen, h[K], m[5];
  };
  Table table;
  long long seen = 0;
  int peak = 0;
  vector<choice> opts[3];
  static int cross(int n, int m) { return n == 5 && m == 5 ? 21 : 20; }
  int maximum[6] = {0, 0, 0, 2, 0, 4};
  int p[6][5] = {{}, {}, {}, {0, 0, 282}, {}, {0, 0, 147, 441, 882}};
  // Fixed multiple-hit masks are followed by every multiset of singleton
  // masks, padded with empty positions to the requested group size.
  void fill(int i, choice &a, int h, int z) {
    opts[i].push_back(a);
    if (h == a.n)
      return;
    for (int j = z; j < K; j++)
      if (a.h[j] < maximum[a.n]) {
        int q = a.h[j];
        a.pen += p[a.n][q + 1] - p[a.n][q];
        a.h[j]++;
        a.m[h] = 1 << j;
        fill(i, a, h + 1, j);
        a.pen -= p[a.n][q + 1] - p[a.n][q];
        a.h[j]--;
        a.m[h] = 0;
      }
  }
  // Verify the score directly. Preserve the three separate blocked counts
  // and exactly which short pairs have a common hit.
  void record(array<choice, 4> g, int score) {
    sort(g.begin(), g.end(), [](auto &a, auto &b) { return a.n < b.n; });
    Key key = {score};
    for (int j = 0; j < K; j++) {
      for (int x = 0; x < 4; x++) {
        int q = g[x].h[j];
        if (x && q >= 2)
          key[q-1]++;
        if (!x && q == 2)
          key[4]++;
        if (q == 4) {
          int extra = 0;
          for (int a = 0; a < 4; a++)
            if (a != x)
              extra += g[a].h[j];
          if (!extra)
            return;
        }
        for (int y = 0; y < x; y++)
          key[y ? 5 : 6] += q * g[y].h[j];
      }
    }
    if (key[3] > 1)
      return;
    int B[3] = {};
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 5; j++)
        for (int k = 0; k < 5; k++)
          for (int l = 0; l < 5; l++)
            B[i] += (g[0].m[i] | g[1].m[j] | g[2].m[k] | g[3].m[l]) == 31;
    assert(score + key[1]*147 + key[2]*441 + key[3]*882 + key[4]*282 +
           key[5]*21 + key[6]*20 == 30 * (B[0]+B[1]+B[2]));
    peak = max(peak, score);
    array<int, 3> a = {0, 1, 2};
    auto &rows = table[key];
    do {
      int flags = 0;
      for (int i = 0; i < 3; i++)
        if (g[0].m[a[(i+1)%3]] & g[0].m[a[(i+2)%3]])
          flags |= 1 << i;
      assert(pc(flags) == key[4]);
      rows.insert({flags, B[a[0]], B[a[1]], B[a[2]]});
    } while (next_permutation(a.begin(), a.end()));
  }
  void eval(array<choice, 4> s) {
    for (auto &v : s) {
      for (int h : v.h)
        v.pen += p[v.n][h];
    }
    for (int i = 0; i < 3; i++) {
      opts[i].clear();
      fill(i, s[i], s[i].d, 0);
    }
    auto &d = s[3];
    int P[4][4] = {};
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++)
        P[i][j] = cross(s[i].n, s[j].n);
    for (auto &a : opts[0])
      for (auto &b : opts[1]) {
        // Superset counts on unions of masks from the first two groups.
        int H[M] = {};
        for (int i = 0; i < a.n; i++)
          for (int j = 0; j < b.n; j++)
            H[a.m[i] | b.m[j]]++;
        for (int k = 1; k < M; k *= 2)
          for (int i = 0; i < M; i++)
            if (!(i & k))
              H[i] += H[i | k];
        int cost0 = a.pen + b.pen + d.pen, ua[K] = {}, ub[K] = {};
        for (int i = 0; i < K; i++) {
          ua[i] = P[0][2] * a.h[i] + P[1][2] * b.h[i] + P[2][3] * d.h[i];
          ub[i] = P[0][3] * a.h[i] + P[1][3] * b.h[i];
          cost0 += a.h[i] * b.h[i] * P[0][1] + d.h[i] * ub[i];
        }
        for (auto &c : opts[2]) {
          seen++;
          // Scaled number of triples completed by a last-group answer.
          auto B = [&](int x) {
            int total = 0;
            for (int i = 0; i < c.n; i++)
              total += H[31 ^ (x | c.m[i])];
            return total * 30;
          };
          int base = B(0);
          int val = base * (d.n - d.d) - cost0 - c.pen;
          for (int i = 0; i < d.d; i++)
            val += B(d.m[i]);
          // Start the remaining last-group places at zero. On each slot
          // the successive increments have decreasing values by convexity.
          int gain[K], tmp[K];
          int q[K] = {};
          for (int i = 0; i < K; i++) {
            val -= ua[i] * c.h[i];
            int u = tmp[i] = d.h[i];
            q[i] = B(1 << i) - base - ub[i] - P[2][3] * c.h[i];
            gain[i] = u == maximum[d.n] ? -10000000
                                        : q[i] - p[d.n][u + 1] + p[d.n][u];
          }
          int emptyScore = val;
          for (int i = d.d; i < d.n; i++) {
            int j = max_element(gain, gain + K) - gain;
            if (gain[j] <= 0)
              break;
            val += gain[j];
            int u = ++tmp[j];
            gain[j] = u == maximum[d.n] ? -10000000
                                        : q[j] - p[d.n][u + 1] + p[d.n][u];
          }

          if (val >= cutoff) {
            auto visit = [&](auto &&self, int h, int start, int score) -> void {
              if (score >= cutoff)
                record({a, b, c, d}, score);
              if (h == d.n)
                return;
              for (int j = start; j < K; j++)
                if (d.h[j] < maximum[d.n]) {
                  int u = d.h[j]++;
                  d.m[h] = 1 << j;
                  self(self, h + 1, j,
                       score + q[j] - p[d.n][u + 1] + p[d.n][u]);
                  d.m[h] = 0;
                  d.h[j]--;
                }
            };
            visit(visit, d.d, 0, emptyScore);
          }
        }
      }
  }
  void operator()(array<Group, 4> s) {
    for (int k = 0; k < 4; k++) {
      array<choice, 4> c{};
      bool ok = true;
      for (int i = 0; i < 4; i++) {
        auto &v = c[i];
        v.n = i == k ? 3 : 5;
        v.d = s[i].n;
        if (v.d > v.n)
          ok = false;
        for (int x : s[i].m)
          if (pc(x) > 3)
            ok = false;
        for (int j = 0; j < 5; j++) {
          v.m[j] = s[i].m[j];
          v.h[j] = s[i].d[j];
          if (v.h[j] > maximum[v.n])
            ok = false;
        }
      }
      if (!ok)
        continue;
      sort(c.begin(), c.end(),
           [](auto &a, auto &b) { return a.n - a.d < b.n - b.d; });
      eval(c);
    }
  }
};

struct Join {
  const Table &table;
  vector<Key> keys;
  array<const set<Stats> *, 4> path;
  int candidates = 0;
  bool compatible(int t, Stats total) {
    if (t == 4)
      return min({total[1], total[2], total[3]}) >= 125;
    for (const auto &a : *path[t]) {
      if (a[0] & total[0])
        continue;
      Stats next = total;
      for (int i = 0; i < 4; i++)
        next[i] += a[i];
      if (compatible(t+1, next))
        return true;
    }
    return false;
  }
  void search(int t, int start, Key s) {
    if (t == 4) {
      if (s[0]+147*s[1]+441*s[2]+882*s[3]+282*s[4]+21*s[5]+20*s[6] < 375*30)
        return;
      if (!s[3] || s[2] > 2*(3-s[3]))
        return;
      candidates++;
      assert(!compatible(0, Stats{}));
      return;
    }
    for (int i = start; i < int(keys.size()); i++) {
      auto &a = keys[i];
      if (s[0] + (4-t)*a[0] < need)
        break;
      Key next = s;
      for (int j = 0; j < 7; j++)
        next[j] += a[j];
      if (next[1]+3*next[2]+6*next[3] > 30 || next[4] > 3 ||
          next[5] > 75 || next[6] > 45)
        continue;
      path[t] = &table.at(a);
      search(t+1, i, next);
    }
  }
};

int main() {
  Check check;
  for (int m : {3, 5})
    for (int h = 1; h < check.maximum[m]; h++)
      assert(check.p[m][h-1]+check.p[m][h+1] >= 2*check.p[m][h]);
  Systems<5> sys;
  for (auto &s : sys.representatives)
    sys.run(check, s);
  cout << check.seen << " triple checks, maximum " << check.peak << ", "
       << check.table.size() << " profiles" << endl;
  assert(check.peak == max_local && check.table.size() == 575);
  Join join{check.table, {}, {}};
  for (auto &row : check.table)
    join.keys.push_back(row.first);
  reverse(join.keys.begin(), join.keys.end());
  join.search(0, 0, {});
  assert(join.candidates == 34);
  cout << "PASS " << join.candidates << " aggregate profiles, no compatible ternary labeling" << endl;
}
