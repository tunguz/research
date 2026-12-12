#include "systems.hpp"
struct CheckSix {
  static constexpr int K = 6, D = 4;
  array<Group, 4> s{};
  int count = 0, refined = 0;
  int f[5][64];
  int visits[5][64] = {};
  int t = 0;
  // Adaptive upper bound with uncovered set R and the remaining groups.
  int eval(int R, int i, const int *order) {
    if (!R) {
      int k = 1;
      for (int j = i; j < 4; j++)
        k *= K;
      return k;
    }
    if (i == 4)
      return 0;
    if (visits[i][R] == t)
      return f[i][R];
    visits[i][R] = t;
    int ans = 0;
    Group &g = s[order[i]];
    for (int a = 0; a < g.n; a++)
      ans += eval(R & ~g.m[a], i + 1, order);
    if (g.n < K) {
      int h[6];
      for (int j = 0; j < 6; j++)
        h[j] = eval(R & ~(1 << j), i + 1, order) * 8 + (D - g.d[j]);
      sort(h, h + 6, greater<int>());
      int left = K - g.n;
      for (int j = 0; j < 6 && left > 0; j++) {
        int k = min(left, h[j] % 8);
        ans += k * (h[j] / 8);
        left -= k;
      }
      assert(!left);
    }
    return f[i][R] = ans;
  }

  // Fix one complete singleton distribution. When only group zero remains,
  // its adaptive optimum is exact, since there is only one initial state.
  bool fix(int last) {
    if (last < 1)
      return true;
    Group &g = s[last];
    if (g.n == K)
      return fix(last - 1);
    int n = g.n;

    int order[] = {0, 1, 2, 3};
    array<int, 6> w = {0, 1, 2, 3, 4, 5};
    set<Vec> visited;
    do {
      Vec x;
      for (int j : w)
        for (int z = 0; z < D - g.d[j] && n + x.size() < K; z++)
          x.push_back(1 << j);
      sort(x.begin(), x.end());
      if (!visited.insert(x).second)
        continue;
      for (int y : x)
        g.m[g.n++] = y;
      assert(g.n == K);
      ++t;
      int q = eval(63, 0, order);
      if (q >= 324 && fix(last - 1)) {
        g.n = n;
        return true;
      }
      g.n = n;
    } while (next_permutation(w.begin(), w.end()));
    return false;
  }
  void operator()(const array<Group, 4> &groups) {
    s = groups;
    count++;
    int order[] = {0, 1, 2, 3};
    int hi = 9999;
    do {
      ++t;
      hi = min(hi, eval(63, 0, order));
      if (hi < 324)
        break;
    } while (next_permutation(order, order + 4));

    if (hi >= 324) {
      ++refined;
      if (fix(3))
        throw runtime_error("unresolved six-slot system");
    }
  }
};
int main() {
  Systems<6> systems;
  CheckSix test;
  for (auto &masks : systems.representatives)
    systems.run(test, masks);
  cout << "Six slots: " << systems.representatives.size() << " systems, "
       << test.count << " assignments, " << test.refined << " refinements"
       << endl;
  if (test.count != 3034151 || systems.representatives.size() != 585 ||
      test.refined != 25)
    throw runtime_error("unexpected six-slot result");
  cout << "PASS every Bob input blocks at most 323 of 1296 words" << endl;
}
