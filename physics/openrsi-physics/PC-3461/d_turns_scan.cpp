// Exploratory floating-point diagnostic. No interval bounds are computed.
// See D_TURNS.md for the analytic criterion and limitations.
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdio>
#include <thread>
#include <type_traits>
#include <vector>

namespace {
struct Jet {
  double value, u, h;
  Jet(double v, double du = 0, double dh = 0) : value(v), u(du), h(dh) {}
};
Jet operator+(Jet a, Jet b) {
  return {a.value + b.value, a.u + b.u, a.h + b.h};
}
Jet operator-(Jet a, Jet b) {
  return {a.value - b.value, a.u - b.u, a.h - b.h};
}
Jet operator*(Jet a, Jet b) {
  return {a.value * b.value, a.value * b.u + b.value * a.u,
          a.value * b.h + b.value * a.h};
}
Jet exp(Jet a) {
  double b = std::exp(a.value);
  return {b, b * a.u, b * a.h};
}
double exp(double a) { return std::exp(a); }
double val(Jet a) { return a.value; }
double val(double a) { return a; }

template <typename T> struct State {
  T u, h, p, y, r;
};
template <typename T> State<T> operator+(State<T> a, State<T> b) {
  return {a.u + b.u, a.h + b.h, a.p + b.p, a.y + b.y, a.r + b.r};
}
template <typename T> State<T> operator*(double c, State<T> a) {
  return {c * a.u, c * a.h, c * a.p, c * a.y, c * a.r};
}
struct Probe {
  double distance = -1, score = 0, original = 0;
};
struct Level {
  double K, A, delta, hA, rA;
  explicit Level(double m) {
    rA = 2 * std::sqrt(3 * m - 1);
    hA = -.5 * std::log(2 * m * (1 - m));
    K = 8 * m * m * m * (1 - m) * (1 - m) * (1 - 2 * m);
    A = std::log(2 * m * m * m * (1 - m));
    delta = A - 2 * std::log((1 - 2 * m) * (1 - m));
  }
  // Solve exp(U) = g^2 P_aff(g) on the monotone branch.
  double affine_h(double u) const {
    double b = std::exp(u), lo = 0, hi = std::min(1., std::exp(u / 3));
    for (int i = 0; i < 56; ++i) {
      double g = (lo + hi) / 2, z = g * g * g;
      if (4 * b * (1 - g) * (b - z) > K * z)
        lo = g;
      else
        hi = g;
    }
    return std::log((lo + hi) / 2) - u / 2;
  }
  template <typename T> State<T> flow(State<T> a) const {
    T G = exp(.5 * a.u + a.h);
    T L = exp(-.5 * a.u - 3 * a.h);
    T J = K * exp(-.5 * a.u + 3 * a.h);
    return {a.p, a.y, 6 * G + L + J - 4 - .5 * a.r * a.p,
            -.5 * a.r * a.y - G + .5 * (L - J), 6 * G - 2 - .5 * a.r * a.r};
  }
  // c is the signed reciprocal of the projection. Increasing t means
  // increasing distance in U along a curve passing through the upper pole.
  template <typename T = double>
  int side(double c, double t, double dt, Probe *probe = nullptr) const {
    double d = delta * t / (1 + std::abs(c) + c * c);
    double U = A - d, H = affine_h(U) - c * d;
    if (!std::isfinite(H))
      return 0;
    if (.5 * U + H >= 0)
      return 1;
    T u = U, h = H;
    if constexpr (std::is_same_v<T, Jet>) {
      u.u = 1;
      h.h = 1;
    }
    State<T> v = flow<T>({u, h, 0, 0, 0});
    if (val(v.p) < 0)
      return -1;
    // Regular-axis expansion with x(s) = s^2/4 + O(s^4).
    double s = 1e-5 / std::sqrt(1 + val(v.p));
    State<T> z{u + .25 * s * s * v.p, h + .25 * s * s * v.y, .5 * s * v.p,
               .5 * s * v.y, 2 / s + (s / 3) * v.r};
    for (int i = 0; i < 100000; ++i) {
      double w = dt * std::min({1., 3 * s,
                                4 / (1 + std::abs(val(z.r)) + val(z.p) +
                                     std::abs(val(z.y)))});
      State<T> a = flow(z), b = flow(z + (.5 * w) * a);
      State<T> f = flow(z + (.5 * w) * b), e = flow(z + w * f);
      z = z + (w / 6) * (a + 2 * b + 2 * f + e);
      s += w;
      if (!std::isfinite(val(z.u)) || !std::isfinite(val(z.h)) ||
          !std::isfinite(val(z.p)) || !std::isfinite(val(z.y)) ||
          !std::isfinite(val(z.r)))
        return 0;
      bool high = val(z.u) > A || .5 * val(z.u) + val(z.h) >= 0;
      bool low = val(z.p) < 0 || val(z.r) < -3;
      if (high && low)
        return 0;
      if (high || low) {
        if constexpr (std::is_same_v<T, Jet>) {
          // Sensitivities are evaluated at common proper time, freezing
          // the mesh. This is a finite-time proxy for the stable normal.
          double g = std::exp(U / 2 + affine_h(U)), b = std::exp(U),
                 a0 = g * g * g;
          double slope =
              (2 * b - a0) / (3 * b + g * (b - a0) / (1 - g)) - .5 + c;
          probe->distance =
              std::max({std::abs(z.u.value - A), std::abs(z.h.value - hA),
                        std::abs(z.p.value), std::abs(z.y.value),
                        std::abs(z.r.value - rA)});
          probe->original = z.p.h / std::hypot(z.p.u, z.p.h);
          probe->score = -(z.p.u + slope * z.p.h) / std::hypot(z.p.u, z.p.h);
        }
        return high ? 1 : -1;
      }
      if (!(w > 0))
        return 0;
    }
    return 0;
  }
};
struct Result {
  int changes = 0, unknown = 0, wrong = 0;
  double root = 0;
  Probe probe;
};
constexpr int bins = 144;
Result scan(Level b, double c, double step) {
  Result result;
  double prev = 0, left = 0, right = 0;
  int sign = 0;
  for (int i = 0; i <= bins; ++i) {
    double x = std::exp2(-12. + 14. * i / bins);
    int k = b.side(c, x, step);
    if (!k) {
      ++result.unknown;
      continue;
    }
    if (!sign && k != -1)
      ++result.wrong;
    if (sign && k != sign) {
      ++result.changes;
      if (k == 1) {
        left = prev;
        right = x;
      }
    }
    sign = k;
    prev = x;
  }
  if (sign != 1)
    ++result.wrong;
  if (result.changes != 1 || result.wrong)
    return result;
  for (int i = 0; i < 35; ++i) {
    double mid = (left + right) / 2;
    int k = b.side(c, mid, step);
    if (!k) {
      ++result.unknown;
      return result;
    }
    if (k < 0)
      left = mid;
    else
      right = mid;
  }
  result.root = (left + right) / 2;
  b.side<Jet>(c, result.root, step, &result.probe);
  return result;
}
struct Row {
  int rays = 0, problematic = 0, multiple = 0, disagreements = 0;
  int turns[2] = {}, skipped[2] = {};
  double largest = 0, score = 1e9, discrepancy = 0, distance = 0;
};
Row inspect(double m) {
  Level b(m);
  Row row;
  for (int sign : {-1, 1}) {
    int j = (1+sign)/2, previous = 0;
    for (int i = -108; i <= 60; ++i) {
      double c = sign * std::exp2(i / 6.);
      Result r = scan(b, c, .04), s = scan(b, c, .02);
      ++row.rays;
      if (r.changes > 1 || s.changes > 1)
        ++row.multiple;
      if (r.changes != s.changes)
        ++row.disagreements;
      if (r.unknown || s.unknown || !r.root || !s.root ||
          !(r.probe.distance >= 0 && s.probe.distance >= 0) ||
          !std::isfinite(r.probe.score) || !std::isfinite(s.probe.score)) {
        ++row.problematic;
        continue;
      }
      // A separate probe of turns in the original U projection. Require
      // the two meshes to agree in sign away from the roundoff region.
      double a = r.probe.original, h = s.probe.original;
      if (a*h > 0 && std::min(std::abs(a),std::abs(h)) >
                         std::max(1.e-7, 4*std::abs(a-h))) {
        int current = h > 0 ? 1 : -1;
        if (previous && previous != current)
          ++row.turns[j];
        previous = current;
      } else {
        ++row.skipped[j];
      }
      row.largest = std::max(row.largest, std::abs(r.root / s.root - 1));
      row.distance =
          std::max({row.distance, r.probe.distance, s.probe.distance});
      row.score = std::min({row.score, r.probe.score, s.probe.score});
      row.discrepancy =
          std::max(row.discrepancy, std::abs(r.probe.score - s.probe.score));
    }
  }
  return row;
}
} // namespace
int main() {
  constexpr std::array levels{
      .3336, .3337, .334, .335, .337, .34,   .345,   .35,     .36,
      .375,  .39,   .4,   .41,  .42,  .43,   .44,    .45,     .46,
      .47,   .48,   .49,  .495, .499, .4999, .49999, .499999, .4999999};
  std::array<Row, levels.size()> rows{};
  std::atomic<unsigned> next{0};
  std::vector<std::thread> workers;
  for (int i = 0; i < 4; ++i)
    workers.emplace_back([&]() {
      for (;;) {
        unsigned j = next++;
        if (j >= levels.size())
          break;
        rows[j] = inspect(levels[j]);
      }
    });
  for (auto &w : workers)
    w.join();
  std::puts("m K curves unresolved multiple disagree max_relative_shift "
            "min_score max_score_diff max_distance turns_minus turns_plus skipped_minus skipped_plus");
  for (unsigned i = 0; i < levels.size(); ++i) {
    Row a = rows[i];
    std::printf("%.8g %.9g %d %d %d %d %.6g %.6g %.6g %.6g %d %d %d %d\n", levels[i],
                Level(levels[i]).K, a.rays, a.problematic, a.multiple,
                a.disagreements, a.largest, a.score, a.discrepancy, a.distance, a.turns[0], a.turns[1], a.skipped[0], a.skipped[1]);
  }
}
