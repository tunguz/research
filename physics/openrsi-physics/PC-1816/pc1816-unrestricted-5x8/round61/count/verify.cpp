#include "systems.hpp"
// Round 61. Unequal list lengths and a cap on same-input pair costs.
#include <atomic>
#include <mutex>
#include <string>
#include <thread>
struct Price {
  int D, w2, w3, v2, v3, C, Cs;
};
#include "profiles.hpp"
struct Spec {
  int small, big, shortCap;
  bool star = false, collect = false;
  int cutoff = 0;
};
struct Check {
  Spec spec;
  Table table;

  static constexpr int K = 5, M = 1 << K;
  struct choice {
    int n, d, pen, h[K],
        m[5]; // size, number of multiple hits, penalty, degrees, masks
  };
  int peak = 0;
  int p[6][5] = {};
  long long seen = 0;
  vector<choice> opts[3];
  int cross(int n, int m) {
    return n == spec.big && m == spec.big ? cost.C : cost.Cs;
  }
  Price cost;
  int maximum[6] = {};
  Check(Price rule, Spec conf) : spec(conf), cost(rule) {
    int s = spec.small;
    maximum[spec.big] = 3;
    maximum[s] = spec.shortCap;
    p[spec.big][2] = rule.w2;
    p[spec.big][3] = rule.w3;
    p[s][2] = rule.v2;
    p[s][3] = rule.v3;
  }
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
  // Re-evaluate every retained candidate by a direct word count. Track
  // all six ways to label the four-answer groups.
  void record(array<choice, 4> g, int score) {
    sort(g.begin(), g.end(), [](auto &a, auto &b) { return a.n < b.n; });
    int B = 0;
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 4; j++)
        for (int k = 0; k < 4; k++)
          for (int l = 0; l < 4; l++)
            B += (g[0].m[i] | g[1].m[j] | g[2].m[k] | g[3].m[l]) == 31;
    int pairs[4] = {}, triples[4] = {}, crosses[4][4] = {};
    Key key = {score};
    for (int i = 0; i < 5; i++) {
      for (int x = 0; x < 4; x++) {
        int q = g[x].h[i];
        pairs[x] += q * (q - 1) / 2;
        triples[x] += q == 3;
        if (x) {
          key[1] += q == 2;
          key[2] += q == 3;
        } else
          key[3] += q * (q - 1) / 2;
        for (int y = 0; y < x; y++) {
          int v = q * g[y].h[i];
          key[y ? 4 : 5] += v;
          crosses[x][y] += v;
          crosses[y][x] += v;
        }
      }
    }
    if (score + cost.w2 * key[1] + cost.w3 * key[2] + cost.v2 * key[3] +
            cost.C * key[4] + cost.Cs * key[5] !=
        B * cost.D)
      throw runtime_error("direct count disagrees");
    if (spec.shortCap == 3 && !triples[0])
      return;
    array<int, 3> perm = {1, 2, 3};
    auto &details = table[key];
    do {
      int a = perm[0], b = perm[1], c = perm[2];
      details.insert({pairs[a], pairs[b], pairs[c], triples[a], triples[b],
                      triples[c], crosses[0][a], crosses[0][b], crosses[0][c],
                      crosses[a][b], crosses[a][c], crosses[b][c]});
    } while (next_permutation(perm.begin(), perm.end()));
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
            return total * cost.D;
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
          peak = max(peak, val);
          if (spec.collect && val >= spec.cutoff) {
            auto visit = [&](auto &&self, int h, int start, int score) -> void {
              if (score >= spec.cutoff)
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
};
struct Jobs {
  Spec spec;
  vector<array<Check::choice, 4>> tasks;
  void operator()(array<Group, 4> s) {
    if (spec.star) {
      int common = 31;
      for (auto &g : s)
        for (int i = 0; i < g.n; i++) {
          if (pc(g.m[i]) > 2)
            return;
          common &= g.m[i];
        }
      if (!common)
        return;
    }
    for (int k = 0; k < (spec.small != spec.big ? 4 : 1); k++) {
      array<Check::choice, 4> c{};
      bool ok = true;
      for (int i = 0; i < 4; i++) {
        auto &v = c[i];
        v.n = i == k ? spec.small : spec.big;
        v.d = s[i].n;
        if (v.d > v.n)
          ok = false;
        for (int x : s[i].m)
          if (pc(x) > 3)
            ok = false;
        for (int j = 0; j < 5; j++) {
          v.m[j] = s[i].m[j];
          v.h[j] = s[i].d[j];
          if (v.h[j] > (i == k ? spec.shortCap : 3))
            ok = false;
        }
      }
      if (!ok)
        continue;
      sort(c.begin(), c.end(),
           [](auto &a, auto &b) { return a.n - a.d < b.n - b.d; });
      tasks.push_back(c);
    }
  }
};

// For r points, bound the sum of the within-group costs over the
// twenty opposite slots. The pairs of points may be used at most once.
// Check every system, allowing lines of size up to the given limit.
template <int R> int quota(const int *penalty, int limit) {
  int best = 0;
  Systems<R> systems;
  for (auto &masks : systems.representatives) {
    int sum = 0;
    bool valid = true;
    for (int mask : masks) {
      int n = pc(mask);
      if (n > limit) {
        valid = false;
        break;
      }
      sum += penalty[n];
    }
    if (valid)
      best = max(best, sum);
  }
  return best;
}

Check run(Spec spec, Price r, int threads) {
  Jobs work{spec, {}};
  Systems<5> sys;
  for (auto &s : sys.representatives)
    sys.run(work, s);
  Check max0(r, spec);
  for (int m : {spec.small, spec.big})
    for (int d = 1; d < max0.maximum[m]; d++)
      if (max0.p[m][d - 1] + max0.p[m][d + 1] < 2 * max0.p[m][d])
        throw runtime_error("last group cost is not convex");
  atomic<int> task(0);
  mutex mu;
  vector<thread> workers;
  for (int i = 0; i < threads; i++)
    workers.emplace_back([&]() {
      Check c(r, spec);
      while (true) {
        int t = task.fetch_add(1);
        if (t >= (int)work.tasks.size())
          break;
        c.eval(work.tasks[t]);
      }
      lock_guard<mutex> lock(mu);
      max0.peak = max(c.peak, max0.peak);
      max0.seen += c.seen;
      for (auto &e : c.table)
        max0.table[e.first].insert(e.second.begin(), e.second.end());
    });
  for (auto &t : workers)
    t.join();
  cout << spec.small << spec.big << spec.big << spec.big
       << " vs 5555, first degree at most " << spec.shortCap
       << (spec.star ? ", star" : ", unrestricted") << ": " << work.tasks.size()
       << " assignments, " << max0.seen << " triple checks, maximum "
       << max0.peak;
  if (spec.collect)
    cout << ", " << max0.table.size() << " profiles";
  cout << endl;
  return max0;
}
void verify(int n, Price r, int threads) {
  auto max0 = run({n, n == 3 ? 5 : 4, n - 1}, r, threads);
  int large = n == 3 ? quota<5>(max0.p[5], 3) : 0;
  int small = n == 3 ? quota<3>(max0.p[3], 2) : quota<4>(max0.p[4], 3);
  int charge =
      n == 3 ? 3 * large + small + 75 * r.C + 45 * r.Cs : 4 * small + 96 * r.Cs;
  int total = 4 * max0.peak + charge, needed = (n == 3 ? 375 : 256) * r.D;
  cout << "Scaled coverage at most " << total << ", need " << needed << endl;
  if (total >= needed || total != (n == 3 ? 37474 : 15812))
    throw runtime_error("coverage bound");
}
// One designated star, either with no short triple anywhere or
// with a short triple on that star. In the latter case every other
// short degree is at most one.
void profiles(bool triple, int threads) {
  Price r = triple ? Price{30, 98, 463, 0, 0, 16, 6}
                   : Price{15, 50, 182, 86, 0, 10, 8};
  int charge = 3 * (r.w3 + 3 * r.w2) + 3 * r.v2 + 48 * r.C + 36 * r.Cs;
  if (r.w3 < 3 * r.w2)
    throw runtime_error("wrong triple charge");
  int target = 192 * r.D - charge;
  int starMax = triple ? 549 : 39, ordinaryMax = triple ? 662 : 286;
  auto special = run(
      {3, 4, triple ? 3 : 2, true, true, target - 3 * ordinaryMax}, r, threads);
  auto ordinary = run(
      {3, 4, triple ? 1 : 2, false, true, target - starMax - 2 * ordinaryMax},
      r, threads);
  if (special.peak != starMax || ordinary.peak != ordinaryMax ||
      special.table.empty() || ordinary.table.empty())
    throw runtime_error("local bounds");
  Join check{r, target, ordinaryMax, 0, {}, special.table, ordinary.table};
  check.run();
  cout << "Aggregate candidates " << check.candidates << ", labeled 0" << endl;
  if (check.candidates != (triple ? 0 : 127))
    throw runtime_error("profile regression");
  if (triple) {
    // Two stars and a short triple on another input.
    auto other = run({3, 4, 3}, r, threads);
    auto star = run({3, 4, 1, true}, r, threads);
    int total = other.peak + ordinary.peak + 2 * star.peak + charge;
    cout << "Separate short triple, scaled coverage at most " << total
         << ", need " << 192 * r.D << endl;
    if (total >= 192 * r.D)
      throw runtime_error("two stars");
  }
}
int main(int argc, char **argv) {
  int threads = argc == 2 ? stoi(argv[1]) : 4;
  if (threads < 1 || threads > 64)
    throw runtime_error("invalid worker count");
  verify(3, {100, 420, 1312, 650, 0, 72, 92}, threads);
  verify(4, {62, 276, 993, 276, 993, 36, 36}, threads);
  profiles(false, threads);
  profiles(true, threads);
}
