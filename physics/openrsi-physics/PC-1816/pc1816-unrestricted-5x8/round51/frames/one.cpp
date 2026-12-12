#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int M = 4, N = 7;
using C = array<int, 3>;
using Column = array<int, M>;
using Row = array<int, N>;
// At each ordinary input the zero against the distinguished opposite
// input already uses answer 0. Use both 1 and 2, up to their interchange.
template <int n> vector<array<int, n>> words() {
  vector<array<int, n>> all;
  int lim = 1;
  for (int i = 0; i < n; i++)
    lim *= 3;
  for (int k = 0; k < lim; k++) {
    int t = k;
    array<int, n> a;
    int seen = 0;
    for (int &v : a) {
      v = t % 3;
      t /= 3;
      if (v == 1)
        seen |= 1;
      else if (v == 2) {
        if (!seen)
          break;
        seen |= 2;
      }
    }
    if (seen == 3)
      all.push_back(a);
  }
  return all;
}
auto A = words<N>();
auto B = words<M>();
Column x0;
Row border, cols;
int domain(int x, int t) { return x0[x] == t ? 2 : 3; }
int need(int t, int x) {
  int ans = 1;
  for (int i = 0; i < M; i++)
    if (i != x)
      ans *= domain(i, t);
  return ans;
}
// Upper bound on completions killed by an ordinary Bob input.
// Fix the matching index t at the distinguished pair. When x >= 0,
// also fix the answer at x, which hits B[r][x] exactly when hit is set.
int contribution(int t, int label, int r, int x, int hit) {
  int f[3] = {1, 1, 1}, g[3] = {1, 1, 1};
  for (int i = 0; i < M; i++)
    if (i != x) {
      int c = B[r][i];
      f[c] *= domain(i, t);
      g[c] *= domain(i, t) - 1;
    }
  if (t == label)
    g[0] = 0;
  if (hit)
    g[B[r][x]] = 0;
  int ans = 1;
  for (int c = 0; c < 3; c++)
    ans *= f[c] - g[c];
  return ans;
}
C table[3][25], upper[N + 1];
int wts[M][25][3][3][2];
long long roots, steps, leaves;
// The first ordinary Alice row must meet the word count on every
// allowed pair (matching index t, answer at this ordinary input).
bool allowed(int x) {
  int v[3][N], base[3];
  for (int t = 0; t < 3; t++) {
    base[t] = -need(t, x);
    for (int j = 0; j < N; j++) {
      auto a = wts[x][cols[j]][t][border[j]];
      base[t] += a[0];
      v[t][j] = a[1] - a[0];
    }
  }
  for (auto a : A) {
    bool good = true;
    for (int t = 0; t < 3; t++) {
      int u[3] = {base[t], base[t], base[t]};
      for (int j = 0; j < N; j++)
        u[a[j]] += v[t][j];
      if ((t != x0[x] && u[0] < 0) || u[1] < 0 || u[2] < 0) {
        good = false;
        break;
      }
    }
    if (good)
      return true;
  }
  return false;
}
// Enumerate ordinary Bob columns, sorting within each border label.
// Prune if even independent best choices in the remaining columns
// fall short for any one of the three matching indices.
void rec(int j, C needs) {
  if (j == N) {
    leaves++;
    if (!allowed(0))
      return;
    for (auto t : x0)
      cout << t;
    cout << " ";
    for (auto t : border)
      cout << t;
    cout << " ";
    for (auto t : cols)
      cout << t << " ";
    cout << endl;
    throw runtime_error("survivor");
  }
  int first = (j > 0 && border[j] == border[j - 1]) ? cols[j - 1] : 0;
  for (int r = first; r < int(B.size()); r++) {
    steps++;
    C rest = needs;
    bool ok = true;
    for (int t = 0; t < 3; t++) {
      rest[t] -= table[border[j]][r][t];
      if (rest[t] > upper[j + 1][t]) {
        ok = false;
        break;
      }
    }
    if (ok) {
      cols[j] = r;
      rec(j + 1, rest);
    }
  }
}
void check() {
  roots++;
  C goal;
  for (int t = 0; t < 3; t++) {
    goal[t] = need(t, -1);
    for (int a = 0; a < 3; a++)
      for (int r = 0; r < int(B.size()); r++) {
        table[a][r][t] = contribution(t, a, r, -1, 0);
        for (int x = 0; x < M; x++)
          for (int h = 0; h < 2; h++)
            wts[x][r][t][a][h] = contribution(t, a, r, x, h);
      }
    for (int j = N - 1; j >= 0; j--) {
      int mx = 0;
      for (int r = 0; r < int(B.size()); r++)
        mx = max(mx, table[border[j]][r][t]);
      upper[j][t] = upper[j + 1][t] + mx;
    }
  }
  rec(0, goal);
}
int main() {
  if (A.size() != 966 || B.size() != 25)
    throw runtime_error("word count");
  // Relabel the distinguished pair simultaneously to sort the three
  // multiplicity pairs, then order the remaining inputs by border label.
  for (int a = 0; a <= M; a++)
    for (int b = a; a + b <= M; b++)
      for (int p = 0; p <= N; p++)
        for (int q = 0; p + q <= N; q++) {
          C u = {a, b, M - a - b}, v = {p, q, N - p - q};
          if (make_pair(u[0], v[0]) > make_pair(u[1], v[1]) ||
              make_pair(u[1], v[1]) > make_pair(u[2], v[2]))
            continue;
          int x = 0, y = 0;
          for (int t = 0; t < 3; t++) {
            for (int i = 0; i < u[t]; i++)
              x0[x++] = t;
            for (int j = 0; j < v[t]; j++)
              border[y++] = t;
          }
          check();
        }
  cout << "PASS 5x8 one exceptional block, " << roots << " border patterns, "
       << steps << " branches, " << leaves << " passing the initial counts"
       << endl;
}
