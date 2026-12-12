#pragma once
// Floating-point phase-I simplex. Failure to find a ray just forces a split.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int N = 25, M = 384;
using Row = array<double, N + 2>;
int64_t ops0 = 0;
struct Feas {
  Row d[M + 1];
  int basic[M], nonbasic[N + 1];
  int m = 0;
  array<double, N> pt;
  vector<double> dual;
  static constexpr int K = N + 1;
  Row &add(double h) {
    Row &a = d[m++];
    a.fill(0);
    a[K] = h;
    a[N] = -1;
    return a;
  }
  void pivot(int i, int j) {
    ++ops0;
    double r = 1 / d[i][j];
    d[i][j] = 1;
    for (int a = 0; a <= K; a++)
      d[i][a] *= r;
    for (int b = 0; b <= m; b++)
      if (b != i && abs(d[b][j]) > 1e-17) {
        double t = d[b][j];
        d[b][j] = 0;
        for (int a = 0; a <= K; a++)
          d[b][a] -= t * d[i][a];
      }
    swap(basic[i], nonbasic[j]);
  }
  bool solve() {
    int i = 0;
    for (int j = 0; j < m; j++) {
      if (d[j][K] < d[i][K])
        i = j;
      basic[j] = N + j;
    }
    d[m].fill(0);
    d[m][N] = 1;
    for (int j = 0; j <= N; j++)
      nonbasic[j] = j;
    nonbasic[N] = -1;
    if (d[i][K] >= 0) {
      pt.fill(0);
      return true;
    }
    pivot(i, N);
    for (int it = 0; it < 350; it++) {
      int entering = -1;
      for (int j = 0; j <= N; j++)
        if (d[m][j] < -1e-10 &&
            (entering < 0 || (it < 120 ? d[m][j] < d[m][entering]
                                       : nonbasic[j] < nonbasic[entering])))
          entering = j;
      if (entering < 0 || d[m][K] > -1e-10) {
        if (d[m][K] < -1e-9) {
          dual.assign(m, 0.);
          for (int j = 0; j <= N; j++)
            if (nonbasic[j] >= N)
              dual[nonbasic[j] - N] = max(0., d[m][j]);
          return false;
        }
        pt.fill(0);
        for (int j = 0; j < m; j++)
          if (basic[j] >= 0 && basic[j] < N)
            pt[basic[j]] = d[j][K];
        return true;
      }
      i = -1;
      double best = 0;
      for (int a = 0; a < m; a++)
        if (d[a][entering] > 1e-10) {
          double v = d[a][K] / d[a][entering];
          if (i < 0 || v < best - 1e-12 ||
              (abs(v - best) < 1e-12 &&
               (it < 120 ? d[a][entering] > d[i][entering]
                         : basic[a] < basic[i]))) {
            best = v;
            i = a;
          }
        }
      if (i < 0)
        break;
      pivot(i, entering);
    }
    pt.fill(.4);
    return true;
  }
};
