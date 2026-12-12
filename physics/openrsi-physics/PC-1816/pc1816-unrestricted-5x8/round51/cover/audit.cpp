#include "../frames/bgraphs51.hpp"
using namespace std;
int main() {
  auto all = basis51::bases();
  int allowed = 0;
  static bool covered[1000000] = {};
  for (auto &g : all) {
    int p[] = {0, 1, 2, 3};
    do {
      int code[4][3];
      int k = 0;
      for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 4; j++) {
          code[i][j - 1] = 0;
          for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
              if (g[3 * p[i] + a] & (1u << (3 * p[j] + b)))
                code[i][j - 1] = 1 + 3 * a + b;
        }
      int labels[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2},
                          {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
      for (int j = 0; j < 1296; j++) {
        int l[4] = {j % 6, j / 6 % 6, j / 36 % 6, j / 216};
        k = 0;
        for (int u = 0; u < 4; u++)
          for (int v = u + 1; v < 4; v++) {
            int t = code[u][v - 1];
            k *= 10;
            if (t)
              k +=
                  1 + 3 * labels[l[u]][(t - 1) / 3] + labels[l[v]][(t - 1) % 3];
          }
        covered[k] = true;
      }
    } while (next_permutation(p, p + 4));
  }
  for (int c = 0; c < 1000000; c++) {
    int n = 100000;
    unsigned int h[12] = {};
    for (int u = 0; u < 12; u++)
      for (int v = 0; v < 12; v++)
        if (u != v && u / 3 == v / 3)
          h[u] |= 1u << v;
    for (int u = 0; u < 4; u++)
      for (int v = u + 1; v < 4; v++) {
        int t = (c / n) % 10;
        n /= 10;
        if (t) {
          int i = 3 * u + (t - 1) / 3, j = 3 * v + (t - 1) % 3;
          h[i] |= 1u << j;
          h[j] |= 1u << i;
        }
      }
    bool ok = true;
    for (int i = 0; i < 12; i++)
      for (int j = 0; j < i; j++) {
        unsigned t = h[i] & h[j];
        if (t & (t - 1))
          ok = false;
      }
    if (ok != covered[c]) {
      cerr << "Mismatch " << c << endl;
      return 1;
    }
    allowed += int(ok);
  }
  cout << "Checked all 1,000,000 labelled graph patterns, " << allowed
       << " C4-free, covered exactly" << endl;
}
