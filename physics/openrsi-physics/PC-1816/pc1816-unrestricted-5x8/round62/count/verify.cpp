// Enumerate local systems, aggregate the two orientations and check alignment.
#include "systems.hpp"
#include <cstdint>
#include <map>
using A = array<int, 4>;
using Hist = array<int, 16>;
constexpr int BL = 65536;

// Canonical name of a binary 4 by 4 block up to independent permutations.
int canon[BL], transposeCode[BL];
void init() {
  for (int mask = 0; mask < BL; mask++) {
    A p = {1, 2, 4, 8};
    int low = mask;
    do {
      A r = {};
      for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
          if (mask >> (4 * i + j) & 1)
            r[i] |= p[j];
      sort(r.begin(), r.end());
      int k = 0;
      for (int x : r)
        k = 16 * k + x;
      low = min(low, k);
    } while (next_permutation(p.begin(), p.end()));
    canon[mask] = low;
  }
  for (int m = 0; m < BL; m++) {
    int x = 0;
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++)
        if (m >> (4 * i + j) & 1)
          x |= 1 << (4 * j + i);
    transposeCode[m] = canon[x];
  }
}
using Local = map<A, array<int, 7>>;
Local rows;
struct Price {
  int tab[2][5][23][7] = {};
  void record(int r, int s, int n, int p, int score) {
    int &x = tab[r][s][n][min(6, p)];
    x = max(x, score);
  }
  // Minimum total hit count needed, by incoming/outgoing arrow counts.
  array<array<int, 5>, 5> limits() {
    static int dp[5][5][5][89][7];
    for (auto &a : dp)
      for (auto &b : a)
        for (auto &c : b)
          for (auto &d : c)
            for (auto &e : d)
              e = -1;
    dp[0][0][0][0][0] = 0;
    for (int k = 0; k < 4; k++)
      for (int r = 0; r <= k; r++)
        for (int s = 0; s <= 4; s++)
          for (int n = 0; n <= 22 * k; n++)
            for (int j = 0; j <= 6; j++) {
              int val = dp[k][r][s][n][j];
              if (val < 0)
                continue;
              for (int a = 0; a <= 1; a++)
                for (int b = 0; b <= 4 - s; b++)
                  for (int t = 8; t <= 22; t++)
                    for (int u = 0; u <= 6; u++) {
                      int score = tab[a][b][t][u];
                      if (!score)
                        continue;
                      int &v = dp[k + 1][r + a][s + b][n + t][min(6, u + j)];
                      v = max(v, val + score);
                    }
            }
    array<array<int, 5>, 5> ans;
    for (int i = 0; i <= 4; i++)
      for (int j = 0; j <= 4; j++) {
        int n = 0;
        while (n <= 88 && dp[4][i][j][n][6] < 256)
          n++;
        ans[i][j] = n;
      }
    return ans;
  }
} price, cap3;
using Grid = array<A, 4>;
// Local block tables retain all central slot identities, while ordering the
// four opposite answers is irrelevant here.
struct GroupData {
  int peak = 0;
  vector<A> all;
};
map<A, GroupData> need;
A key(A a) {
  sort(a.begin(), a.end());
  return a;
}
A masks(int k) {
  A x;
  for (int i = 0; i < 4; i++)
    x[i] = (k >> (4 * i)) & 15;
  return x;
}
Grid trans(Grid z) {
  Grid y;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++)
      y[i][j] = transposeCode[z[j][i]];
  return y;
}
set<Grid> grids;
void preserve(Grid z) {
  Grid lo = z;
  A p = {0, 1, 2, 3};
  for (auto w : {z, trans(z)})
    do {
      Grid v;
      for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
          v[i][j] = w[i][p[j]];
      sort(v.begin(), v.end());
      lo = min(lo, v);
    } while (next_permutation(p.begin(), p.end()));
  grids.insert(lo);
}
using Mat = array<int, 16>;
using Key = array<int, 7>;
map<Key, vector<Mat>> Mcache;
// One count per fixed pair of answers, summed over the two free lists.
const vector<Mat> &datafor(A K, int x, int z, int req) {
  Key key = {K[0], K[1], K[2], K[3], x, z, req};
  if (Mcache.count(key))
    return Mcache[key];
  set<Mat> uniq;
  for (auto v : need[K].all)
    for (int i = 0; i < 4; i++)
      if (canon[v[i]] == x)
        for (int j = 0; j < 4; j++)
          if (i != j && canon[v[j]] == z) {
            int k = 0;
            while (k == i || k == j)
              k++;
            int l = 6 - i - j - k;
            A m = masks(v[i]), n = masks(v[j]);
            Mat R = {};
            int B = 0;
            for (int a = 0; a < 4; a++)
              for (int b = 0; b < 4; b++)
                for (int p : masks(v[k]))
                  for (int q : masks(v[l]))
                    if ((m[a] | n[b] | p | q) == 15)
                      R[a * 4 + b]++, B++;
            if (B < req)
              continue;
            uniq.insert(R);
          }
  vector<Mat> &out = Mcache[key];
  out.assign(uniq.begin(), uniq.end());
  return out;
}
bool evaluate2(Grid g, int x, int z) {
  int slack = -256;
  for (auto a : g)
    slack += need[key(a)].peak;
  using Q = const vector<Mat> *;
  Q group[4];
  for (int i = 0; i < 4; i++) {
    A k = key(g[i]);
    group[i] = &datafor(k, g[i][x], g[i][z], need[k].peak - slack);
  }
  sort(group, group + 4, [](Q a, Q b) { return a->size() < b->size(); });
  Mat cur[4];
  auto solve = [&](auto &&self, int i, int room) -> bool {
    if (i < 4) {
      int peak = 0;
      for (auto &m : *group[i])
        peak = max(peak, accumulate(m.begin(), m.end(), 0));
      for (auto &m : *group[i]) {
        int loss = peak - accumulate(m.begin(), m.end(), 0);
        if (loss > room)
          continue;
        cur[i] = m;
        if (self(self, i + 1, room - loss))
          return true;
      }
      return false;
    }
    // Necessary one-answer sums first. Row and column permutations are
    // independent.
    vector<Grid> perm[2];
    for (int t = 0; t < 2; t++) {
      A h[4] = {};
      for (int r = 0; r < 4; r++)
        for (int j = 0; j < 16; j++)
          h[r][t ? j % 4 : j / 4] += cur[r][j];
      Grid P;
      for (auto &v : P)
        v = {0, 1, 2, 3};
      do {
        do {
          do {
            bool ok = true;
            for (int j = 0; j < 4; j++) {
              int total = 0;
              for (int r = 0; r < 4; r++)
                total += h[r][P[r][j]];
              if (total < 64)
                ok = false;
            }
            if (ok)
              perm[t].push_back(P);
          } while (next_permutation(P[3].begin(), P[3].end()));
        } while (next_permutation(P[2].begin(), P[2].end()));
      } while (next_permutation(P[1].begin(), P[1].end()));
      if (perm[t].empty())
        return false;
    }
    for (auto &a : perm[0])
      for (auto &b : perm[1]) {
        bool ok = true;
        for (int j = 0; j < 16; j++) {
          int v = 0;
          for (int r = 0; r < 4; r++)
            v += cur[r][4 * a[r][j / 4] + b[r][j % 4]];
          if (v < 16) {
            ok = false;
            break;
          }
        }
        if (ok)
          return true;
      }
    return false;
  };
  return solve(solve, 0, slack);
}

struct Profile {
  int raw = 0;
  int code = 0;
  int m[4] = {}, d[4] = {}, mass = 0, arrow = 0, src = 0;
  int sm[4] = {};
};
struct Check {
  vector<Profile> opts[4];
  long long count[2] = {};
  void add(int i, int j, int t, Profile p) {
    if (pc(p.arrow) > 1)
      return;
    int hash = 0;
    for (int x : p.m)
      hash = 16 * hash + x;
    p.code = canon[hash];
    A ordered;
    copy(p.m, p.m + 4, ordered.begin());
    sort(ordered.begin(), ordered.end());
    p.raw = 0;
    for (int k : ordered)
      p.raw = 16 * p.raw + k;
    opts[i].push_back(p);
    if (t >= 4)
      return;
    for (int k = j; k < 4; k++)
      if (p.d[k] < 3) {
        Profile v = p;
        v.m[t] = 1 << k;
        v.mass++;
        v.sm[k]++;
        if (++v.d[k] == 3)
          v.arrow |= 1 << k;
        add(i, k, t + 1, v);
      }
  }
  void operator()(array<Group, 4> s) {
    int rec = 0, c = -1;
    for (int i = 0; i < 4; i++) {
      opts[i].clear();
      Profile p;
      for (int t = 0; t < s[i].n; t++) {
        int m = p.m[t] = s[i].m[t];
        p.mass += pc(m);
        if (pc(m) == 3) {
          rec++;
          c = 15 ^ m;
          p.src = c;
        }
      }
      for (int j = 0; j < 4; j++)
        if ((p.d[j] = s[i].d[j]) == 3)
          p.arrow |= 1 << j;
      add(i, 0, s[i].n, p);
    }
    for (auto &a : opts[0])
      for (auto &b : opts[1])
        if (!(a.arrow & b.arrow)) {
          int H[16] = {};
          for (int x : a.m)
            for (int y : b.m)
              H[x | y]++;
          for (int bit = 1; bit < 16; bit *= 2)
            for (int t = 0; t < 16; t++)
              if (!(t & bit))
                H[t] += H[t | bit];
          int cross[16] = {};
          for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++)
              if (i != j)
                cross[(1 << i) | (1 << j)] += a.sm[i] * b.sm[j];
          for (auto &g : opts[2])
            if (!((a.arrow | b.arrow) & g.arrow)) {
              int cov[16] = {}, priv[4] = {};
              for (int x : g.m)
                for (int j = 0; j < 16; j++)
                  cov[j] += H[15 ^ (x | j)];
              for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++)
                  if (i != j)
                    priv[i] += g.sm[j] * cross[15 ^ (1 << j) ^ (1 << i)];
              for (auto &d : opts[3])
                if (!((a.arrow | b.arrow | g.arrow) & d.arrow)) {
                  bool ok = true;
                  int arrows = a.arrow | b.arrow | g.arrow | d.arrow;
                  // A target that also sends an arrow must point back.
                  if (rec && (arrows & c) &&
                      !((a.src & a.arrow) | (b.src & b.arrow) |
                        (g.src & g.arrow) | (d.src & d.arrow)))
                    continue;
                  int hits = 0;
                  for (int j = 0; j < 4; j++) {
                    if (a.d[j] + b.d[j] + g.d[j] + d.d[j] < 2)
                      ok = false;
                    hits += a.d[j] + b.d[j] + g.d[j] + d.d[j];
                  }
                  if (!ok)
                    continue;
                  int B = 0, p = 0;
                  for (int i = 0; i < 4; i++)
                    B += cov[d.m[i]], p += d.sm[i] * priv[i];

                  count[0]++;
                  price.record(rec, pc(arrows), hits, p, B);
                  if (max({a.mass, b.mass, g.mass, d.mass}) <= 3)
                    cap3.record(rec, pc(arrows), hits, p, B);
                  if (!arrows && !rec && B) {
                    count[1]++;
                    A key = {a.code, b.code, g.code, d.code};
                    sort(key.begin(), key.end());
                    if (!need.empty()) {
                      auto it = need.find(key);
                      if (it != need.end()) {
                        auto &w = it->second;
                        w.peak = max(w.peak, B);
                        w.all.push_back({a.raw, b.raw, g.raw, d.raw});
                      }
                      continue;
                    }
                    auto &v = rows[key][min(p, 6)];
                    v = max(v, B);
                  }
                }
            }
        }
  }
};
struct Agg {
  int hits, b, p;
  A key;
};
vector<Agg> all[23];
int best[5][100][7];
vector<Agg> path;

long long checked = 0;

set<Hist> spectrum;

bool output = false;
map<Hist, set<Hist>> keep;
// First pass keeps inventories alone. The second pass stores partitions
// only when an inventory and its transpose both occurred.
void leaf() {
  checked++;
  Hist u;
  int z = 0;
  for (auto &r : path)
    for (int q : r.key)
      u[z++] = q;
  Hist z0 = u;
  sort(u.begin(), u.end());
  if (output) {
    if (keep.count(u)) {
      array<A, 4> X;
      for (int i = 0; i < 16; i++)
        X[i / 4][i % 4] = z0[i];
      sort(X.begin(), X.end(), [](A a, A b) {
        int p = 0, q = 0;
        for (int x : a)
          p += pc(x);
        for (int x : b)
          q += pc(x);
        return p == q ? a < b : p < q;
      });
      for (int i = 0; i < 16; i++)
        z0[i] = X[i / 4][i % 4];
      keep[u].insert(z0);
    }
  } else
    spectrum.insert(u);
}
void gen(int n, int goal, int needed, int needp, int y = 8, int prev = 0) {
  if (n == 0) {
    leaf();
    return;
  }
  for (int i = y; i <= min(22, goal / n); i++) {
    if (goal - i > 22 * (n - 1))
      continue;
    int low = needed - best[n - 1][goal - i][0];
    for (int k = (i == y) ? prev : 0; k < int(all[i].size()); k++) {
      auto &r = all[i][k];
      if (r.b < low)
        break;
      int p0 = max(0, needp - r.p);
      if (r.b + best[n - 1][goal - i][p0] < needed)
        continue;
      path.push_back(r);
      gen(n - 1, goal - i, needed - r.b, p0, i, k);
      path.pop_back();
    }
  }
}

void verifyAlignment() {
  for (auto &[key, r] : rows) {
    int n = 0;
    for (int i : key)
      n += pc(i);
    int ma = 0;
    for (int j = 6; j >= 0; j--)
      if (r[j] > ma) {
        all[n].push_back({n, r[j], j, key});
        ma = r[j];
      }
  }
  for (auto &l : all)
    sort(l.begin(), l.end(), [](auto &a, auto &b) { return a.b > b.b; });
  for (auto &a : best)
    for (auto &b : a)
      for (int &c : b)
        c = -500;
  best[0][0][0] = 0;
  for (int k = 1; k <= 4; k++)
    for (int i = 0; i <= 22 * k; i++)
      for (int l = 8; l <= min(i, 22); l++) {
        int prev = -1;
        for (auto &r : all[l]) {
          if (r.p <= prev)
            continue;
          prev = r.p;
          for (int j = 0; j <= 6; j++)
            best[k][i][j] =
                max(best[k][i][j], r.b + best[k - 1][i - l][max(0, j - r.p)]);
        }
      }
  for (int n = 53; n <= 56; n++) {
    spectrum.clear();
    checked = 0;
    gen(4, n, 256, 6);
    long long symmetric = 0;
    for (auto &h : spectrum) {
      Hist k = h;
      for (int &i : k)
        i = transposeCode[i];
      sort(k.begin(), k.end());
      if (spectrum.count(k)) {
        symmetric++;
        keep[h];
      }
    }
    long long walks = checked;
    output = true;
    if (symmetric)
      gen(4, n, 256, 6);
    output = false;
    long long matched = 0, opts = 0;
    for (auto &[h, cs] : keep) {
      Hist k = h;
      for (int &i : k)
        i = transposeCode[i];
      sort(k.begin(), k.end());
      auto &op = keep.at(k);
      opts += cs.size();
      for (auto &z : cs) {
        A a, b, c, d;
        for (int i = 0; i < 4; i++)
          a[i] = z[i], b[i] = z[4 + i], c[i] = z[8 + i], d[i] = z[12 + i];
        do {
          do {
            do {
              array<A, 4> X;
              for (int i = 0; i < 4; i++) {
                X[i] = {transposeCode[a[i]], transposeCode[b[i]],
                        transposeCode[c[i]], transposeCode[d[i]]};
                sort(X[i].begin(), X[i].end());
              }
              sort(X.begin(), X.end(), [](A a, A b) {
                int p = 0, q = 0;
                for (int x : a)
                  p += pc(x);
                for (int x : b)
                  q += pc(x);
                return p == q ? a < b : p < q;
              });
              Hist y;
              for (int i = 0; i < 16; i++)
                y[i] = X[i / 4][i % 4];
              if (op.count(y)) {
                matched++;
                preserve({a, b, c, d});
              }
            } while (next_permutation(d.begin(), d.end()));
          } while (next_permutation(c.begin(), c.end()));
        } while (next_permutation(b.begin(), b.end()));
      }
    }
    cout << n << " hits: " << walks << " portfolios, " << spectrum.size()
         << " inventories, " << symmetric << " paired, " << opts
         << " partitions, " << matched << " alignments" << endl;
    if ((n < 56 && matched) || !walks)
      throw runtime_error("alignment regression");
    keep.clear();
    spectrum.clear();
  }
}
int main() {
  init();
  Systems<4> sys;
  Check ch;
  for (auto &m : sys.representatives)
    sys.run(ch, m);
  cout << ch.count[0] << " local tables including " << ch.count[1]
       << " active arrow-free" << endl;
  auto bound = price.limits(), tri = cap3.limits();
  int absolute = 89;
  for (int i = 0; i <= 4; i++) {
    for (int j = 0; j <= 4; j++) {
      int n = max(bound[i][j], bound[j][i]);
      absolute = min(absolute, n);
      if (max(tri[i][j], tri[j][i]) <= 48)
        throw runtime_error("three-hit cap");
      cout << n << " ";
    }
    cout << endl;
  }
  if (absolute != 45 || bound[0][0] != 53)
    throw runtime_error("arrow bounds");
  verifyAlignment();
  if (grids.size() != 1809)
    throw runtime_error("alignment count");
  for (auto x : grids)
    for (auto g : {x, trans(x)})
      for (auto r : g)
        need[key(r)];
  for (auto &m : sys.representatives)
    sys.run(ch, m);
  for (auto &[k, w] : need) {
    if (w.peak <= 0)
      throw runtime_error("missing local models");
  }
  int ok = 0;
  for (auto g : grids) {
    bool valid = true;
    for (auto a : {g, trans(g)})
      for (int i = 0; i < 4 && valid; i++)
        for (int j = 0; j < i && valid; j++)
          if (!evaluate2(a, i, j))
            valid = false;
    if (valid)
      ok++;
  }
  cout << "56 hits: " << grids.size() << " grids, " << need.size() << " keys, "
       << ok << " surviving pair tests" << endl;
  if (ok)
    throw runtime_error("pair survivor");
  cout << "PASS at least 45 hits and some block with four or more hits. "
          "Without arrows, at least 57 hits."
       << endl;
}
