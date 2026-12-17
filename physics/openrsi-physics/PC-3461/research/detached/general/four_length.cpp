// Supersolutions of the phase inequality on a grid in (y,s).
// See four_length.md for the continuous interpolation proof.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <thread>
#include <vector>

#if defined(__FAST_MATH__) || defined(NDEBUG)
#error Use strict floating point and enable assertions
#endif

using namespace std;
constexpr int N = 1024, Z = 128;
constexpr double step = 1. / N;
struct Price {
  int cap;
  double v[7];
};
Price table[2 * Z + 1];

void environment() {
  static_assert(numeric_limits<double>::is_iec559 &&
                numeric_limits<double>::digits == 53);
  assert(fegetround() == FE_TONEAREST);
  volatile double tiny = numeric_limits<double>::min();
  assert(tiny * .5 > 0 && (tiny * .5) * 2 == tiny);
}

void load() {
  int n, z, scale;
  assert(scanf("%d%d%d", &n, &z, &scale) == 3);
  assert(n == N && z == Z && scale == 1 << 20);
  for (int i = 0; i < 2 * Z; i++) {
    Price &p = table[i];
    assert(scanf("%d", &p.cap) == 1 && (p.cap == 4 || p.cap == 6));
    for (double &v : p.v) {
      int j;
      assert(scanf("%d", &j) == 1 && j >= 0 && j <= 32 * scale);
      v = double(j) / scale;
    }
  }
  table[2 * Z].cap = 6;
  for (int j = 0; j <= 6; j++)
    table[2 * Z].v[j] = 49. * j / 12;
}

// Sine Taylor polynomial on |x| < 1.58 after reduction modulo pi.
// Its square has absolute error below 1e-11, including reduction.
inline double sin2(double t) {
  constexpr double pi = 0x1.921fb54442d18p1;
  double x = t - nearbyint(t / pi) * pi;
  assert(abs(x) < 1.58);
  double zz = -x * x, v = 1;
  for (int j = 19; j >= 3; j -= 2)
    v = 1 + (zz / (j * (j - 1))) * v;
  return (x * v) * (x * v);
}

double spectral(double s) {
  s = abs(s);
  return s <= 1 ? 1 + s * s / 3 : (s + 3) * (s + 3) / 12;
}

// A and B are upper bounds on the two scaled slopes.
// P and U give upper phase values at consecutive y rows.
vector<double> half(double A, double B) {
  int lo = int((3 - 3 * A) * N), hi = int((3 * B - 3) * N);
  int n = hi - lo;
  vector<double> P(n + 1), U(n + 1);
  for (int i = int((1.5 - 2 * A) * N); i < 0; i++) {
    fill(U.begin(), U.end(), 0);
    for (int j = 0; j < n; j++) {
      double s = (j + lo) * step;
      // Exact dyadics except D. Use the exact value d=F(closest s)
      // for the proof, and guard the bin choice and final increments.
      double d = spectral(s < 0 ? min(0., s + 7 * step) : s);
      double r = s - 2 * i * step;
      double R = max({0., r - 2 * step, -r - 7 * step});
      int k = min(2 * Z, int((1 - 1e-12) * Z * sqrt(R * R / d)));
      double scale = k == 2 * Z ? 1 / (R * R) : 1 / d;
      const auto &v = table[k];
      double a = min(P[j], P[j + 1]), b = max(P[j], P[j + 1]);
      assert(a >= 0 && b < 100);
      double speed =
          max(2., min(12.5 / d, R == 0 ? 100. : 24.5 / (R * R)) * .5) + 1e-11;
      b += step * speed + 1e-12;
      double sn = sin2(.5 * (a + b)), t = (b - a) * .5;
      double e = t * (sqrt(max(0., 4 * sn * (1 - sn)) + 1e-9) + t) + 1e-10;
      double lb = max(0., sn - e), ub = min(1., sn + e);
      // Chord in the nonnegative potential, with the full range of angles.
      double constant = 2 * (1 - lb);
      double slope = .5 * (lb + (ub - lb) * (1 - 2 / speed)) * scale;
      for (int z = 0; z <= v.cap && z + j <= n; z++) {
        double cost = step * (constant + v.v[z] * slope) + 1e-11;
        U[j + z] = max(U[j + z], P[j] + cost);
        if (j + z + 1 <= n)
          U[j + z + 1] = max(U[j + z + 1], P[j + 1] + cost);
      }
    }
    swap(U, P);
  }
  return P;
}

double verify(double A, double B) {
  auto l = half(A, B), r = half(B, A);
  double best = 0;
  assert(l.size() == r.size());
  for (size_t j = 0; j < l.size(); j++)
    best = max(best, l[j] + r[l.size() - 1 - j]);
  return best;
}

int main(int argc, char **argv) {
  environment();
  load();
  assert(argc == 2);
  int jobs = atoi(argv[1]);
  assert(jobs >= 1 && jobs <= 32);
  vector<pair<double, double>> work;
  // For x=|a-h| and length <= 3/2+x^2/4, scaled slopes obey
  // alpha <= 6(1-x)/(2-x^2), beta <= 6(1+x)/(2-x^2).
  constexpr int M = 32;
  for (int i = 0; i < M; i++) {
    auto upper = [](int j, int sign) {
      int d = 2 * M * M - j * j;
      return ((6 * M * (M + sign * j) * N + d - 1) / d) * step;
    };
    double A = upper(i, -1), B = upper(i + 1, 1);
    if (A > 1)
      work.emplace_back(A, B);
  }
  assert(!work.empty());
  vector<double> ans(work.size());
  vector<thread> pool;
  atomic<size_t> id{0};
  for (int j = 0; j < jobs; j++)
    pool.emplace_back([&] {
      environment();
      for (;;) {
        size_t i = id++;
        if (i >= work.size())
          return;
        ans[i] = verify(work[i].first, work[i].second);
      }
    });
  for (auto &w : pool)
    w.join();
  for (size_t j = 0; j < work.size(); j++)
    printf("scaled slopes <= %.10f %.10f   phase sum < %.7f\n", work[j].first,
           work[j].second, ans[j] + 1e-7);
  fflush(stdout);
  assert(*max_element(ans.begin(), ans.end()) < 15.7079);
  puts("PASS order >= 4 requires normalized length > 3/2 + (a-h)^2/4");
}
