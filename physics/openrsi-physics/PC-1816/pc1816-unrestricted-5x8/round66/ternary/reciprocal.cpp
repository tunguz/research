// R61 score at a star after removing the source of a reciprocal pair.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "enable assertions"
#endif
using namespace std;
using A = array<int, 4>;

int main() {
  int peak = -1000;
  vector<A> low, high;
  for (int a = 0; a < 4; a++)
    for (int b = 0; b < 4; b++)
      for (int c = 0; c < 4; c++)
        for (int d = 0; d < 4; d++) {
          if (a + b + c + d <= 4)
            high.push_back({a, b, c, d});
          if (a + b + c + d <= 3 && max({a, b, c, d}) <= 2)
            low.push_back({a, b, c, d});
        }
  for (auto a : low)
    for (auto b : high)
      for (auto c : high) {
        int v = -332;
        for (int i = 0; i < 4; i++) {
          int cost[] = {0, 0, 50, 182};
          v -= cost[b[i]] + cost[c[i]] + (a[i] == 2) * 86 +
               10 * b[i] * c[i] + 8 * a[i] * (b[i] + c[i]);
          // The reciprocal group contributes zero or one answer to color i.
          int gain = -8 * a[i] - 10 * b[i] - 10 * c[i];
          for (int u = 0; u < 4; u++)
            for (int t = 0; t < 4; t++)
              for (int r = 0; r < 4; r++)
                if (u != t && u != r && t != r && u != i && t != i && r != i)
                  gain += 15 * a[u] * b[t] * c[r];
          v += max(gain, 0);
        }
        peak = max(peak, v);
      }
  assert(peak == -254);
  constexpr int need = 192 * 15 - 3 * 332 - 3 * 86 - 48 * 10 - 36 * 8;
  static_assert(need == 858 && 286 * 3 == need);
  assert(peak + 3 * 286 < need);
  cout << "PASS reciprocal star peak " << peak << ", total at most "
       << peak + 3 * 286 << ", need " << need << endl;
}
