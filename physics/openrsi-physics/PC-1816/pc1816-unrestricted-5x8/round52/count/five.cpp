#include "systems.hpp"
struct CheckFive {
  static constexpr int K = 5, cut = 5, bonus = 80, cost = 8, within = 41;
  int count = 0;
  struct choice {
    int h[5] = {};
    int m[5] = {};
    int delta = 0;
  };

  vector<choice> opts[4];

  void fill(int i, choice &a, int k, int j) {
    opts[i].push_back(a);
    if (k == 5)
      return;
    for (int x = j; x < 5; x++)
      if (a.h[x] < 4) {
        a.h[x]++;
        a.m[k] = 1 << x;
        fill(i, a, k + 1, x);
        a.h[x]--;
        a.m[k] = 0;
      }
  }
  int high = 0;
  void operator()(array<Group, 4> s) {
    count++;
    if (!s[0].n)
      return; // All masks have size zero or one, so coverage is zero.
    // Leave a group with few multi-hit masks for the concave maximization.
    sort(s.begin(), s.end(), [](auto &a, auto &b) { return a.n > b.n; });
    for (int i = 0; i < 4; i++) {
      Group &g = s[i];
      choice u;
      copy(g.d, g.d + 5, u.h);
      copy(g.m, g.m + g.n, u.m);
      opts[i].clear();
      if (i != 3)
        fill(i, u, g.n, 0);
      for (auto &a : opts[i])
        if (accumulate(a.h, a.h + 5, 0) >= cut) {
          for (int x : a.h)
            if (x == 4)
              a.delta += bonus;
          for (int x : a.m)
            if (pc(x) == 4)
              a.delta -= bonus;
        }
    }
    int top = -100000;
    Group &d = s[3];
    int d0 = accumulate(d.d, d.d + 5, 0);
    int neg = 0;
    for (int i = 0; i < d.n; i++)
      if (pc(d.m[i]) == 4)
        neg = 1;
    for (auto &a : opts[0])
      for (auto &b : opts[1]) {
        // Superset sums on the unions of the first two masks.
        int H[32] = {};
        for (int x : a.m)
          for (int y : b.m)
            H[x | y]++;
        for (int z = 1; z < 32; z *= 2)
          for (int t = 0; t < 32; t++)
            if (!(t & z))
              H[t] += H[t | z];
        for (auto &c : opts[2]) {
          // Start with empty masks on all free positions of the last group.
          int gain[5] = {};
          int total = -a.delta - b.delta - c.delta;
          auto score = [&](int z) {
            int n = 0;
            for (int x : c.m)
              n += H[31 ^ (x | z)];
            return n;
          };
          int z = score(0);
          for (int i = 0; i < 5; i++) {
            int P = a.h[i] + b.h[i] + c.h[i] + d.d[i];
            total -= cost * P * (P - 1) / 2;
            for (int v : {a.h[i], b.h[i], c.h[i], d.d[i]})
              total -= (within - cost) * v * (v - 1) / 2;
            gain[i] = d.d[i] < 4 ? 10 * (score(1 << i) - z) - cost * P -
                                       (within - cost) * d.d[i]
                                 : -10000;
            total += 10 * score(i < d.n ? d.m[i] : 0);
          }
          // In each regime successive singleton gains are nonincreasing.
          for (int apply = 0; apply <= 1; apply++) {
            int lo = apply ? max(0, cut - d0) : 0,
                hi = apply ? K - d.n : min(K - d.n, cut - d0 - 1);
            if (hi < lo)
              continue;
            int tmp[5], g[5], obj = total + neg * apply * bonus;
            for (int i = 0; i < 5; i++) {
              tmp[i] = d.d[i];
              g[i] = gain[i] - apply * bonus * (tmp[i] == 3);
              obj -= apply * bonus * (tmp[i] == 4);
            }
            for (int i = 0; i < hi; i++) {
              int j = max_element(g, g + 5) - g;
              if (i >= lo && g[j] <= 0)
                break;
              obj += g[j];
              g[j] -= within + apply * bonus * (tmp[j] == 2);
              if (++tmp[j] == 4)
                g[j] = -10000;
            }
            top = max(top, obj);
          }
        }
      }

    high = max(high, top);
  }
};
int main() {
  Systems<5> systems;
  CheckFive test;
  for (auto &masks : systems.representatives)
    systems.run(test, masks);
  cout << "Five slots: " << systems.representatives.size() << " systems, "
       << test.count << " assignments, maximum " << test.high << endl;
  int bound =
      2 * (4 * test.high + 40 * CheckFive::within + 150 * CheckFive::cost);
  if (test.count != 5723 || systems.representatives.size() != 71 ||
      test.high != 849 || bound >= 2 * 625 * 10)
    throw runtime_error("unexpected five-slot result");
  cout << "PASS total blocked words, counting multiplicity, at most "
       << bound / 10 << " out of 1250 required" << endl;
}
