// Cone test for the order-zero ridge.
#define main interval_driver
#include "zero_interval.cpp"
#undef main
#ifdef NDEBUG
#error Enable assertions for the order-zero ridge certificate.
#endif
namespace ridge {
using namespace orderzero;
using Vec = std::array<I, 5>;
namespace fixedK {
constexpr int C[5][5] = {{-2011, -1205, -2011, -498, 1408},
                         {-1205, -2011, -670, -1458, 1156},
                         {-2011, -670, 1124, -1086, 217},
                         {-498, -1458, -1086, -2011, -2011},
                         {1408, 1156, 217, -2011, 1237}};
I bil(const Vec &a, const Vec &b) {
  I u(0);
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++)
      u = u + C[i][j] * a[i] * b[j];
  return u;
}
bool positive(Vec a, Vec f, I l, I b) {
  Vec w;
  for (int i = 0; i < 5; i++)
    w[i] = a[i] + (2 * l / b) * f[i];
  I m = bil(w, w);
  return m.lo() > 0;
}
} // namespace fixedK
namespace fixedRatio {
constexpr int C[5][5] = {{-1110, -453, -494, -695, 632},
                         {-453, -1110, -251, -1110, 605},
                         {-494, -251, 318, -1110, 199},
                         {-695, -1110, -1110, -1110, -1110},
                         {632, 605, 199, -1110, 673}};
I bil(const Vec &a, const Vec &b) {
  I u(0);
  for (int i = 0; i < 5; i++)
    for (int j = 0; j < 5; j++)
      u = u + C[i][j] * a[i] * b[j];
  return u;
}
bool twoPlane(Vec a, Vec b) {
  // Numeric preconditioning on the right. No condition on invertibility is
  // needed.
  double c = a[2].x, d = a[4].x, e = b[2].x, f = b[4].x;
  double z = c * f - d * e;
  if (!(abs(z) > 1e-18))
    return false;
  Vec x, y;
  for (int i = 0; i < 5; i++) {
    x[i] = (f / z) * a[i] - (d / z) * b[i];
    y[i] = (-e / z) * a[i] + (c / z) * b[i];
  }
  I xx = bil(x, x), yy = bil(y, y), xy = bil(x, y);
  return xx.lo() > 0 && yy.lo() > 0 &&
         (I(xx.lo()) * I(yy.lo()) - sq(I(xy.mag()))).lo() > 0;
}
} // namespace fixedRatio
struct Path : Series {
  X x;
  Vec s, d;
  void get() {
    for (int i = 0; i < 5; i++) {
      s[i] = I(x[i].x, x[i].yr);
      double err = x[i].d;
      for (int j = 4; j < 9; j++)
        err += abs(x[i].v[j]) * p.s[j];
      d[i] = I(x[i].v[3], wide(err));
    }
  }
  void normalize() {
    for (int j : {3, 4}) {
      s[j] = -s[j];
      d[j] = -d[j];
    }
  }
  Vec physical() const { return {d[0], d[1], -d[2], -d[3], d[4]}; }
};
enum { SPLIT = 0, OUT, RETURN, CONE };
template <bool angular> struct Trial {
  unsigned long count[4]{};
  int depth = 0;
  int test(Axis ax) {
    try {
      Path a, b;
      // The third subdivision coordinate is w + 5g/4 + 7(q-3/8)/16.
      ax.w.x -= 1.25 * ax.g.x + .4375 * (ax.q.x - .375);
      I w(ax.w.x, ax.w.r + 1.25 * ax.g.r + .4375 * ax.q.r);
      I g = ax.g, q = ax.q;
      I ell(0, .01);
      if constexpr (angular) {
        // -1/16 times the h_L derivative at fixed K and U_L.
        a.x = a.initialDir<12>(ax, -g / 16, -3 * q * (1 - q) / 16,
                               (2 - 3 * q) * w / 16, -1.25, -.4375);
      } else {
        a.x = a.initialDir<12>(ax, 0, 0, 1. / 16, -1.25, -.4375);
        b.x = b.initialDir<12>(ax, 1. / 16, 0, -5. / 64, -1.25, -.4375);
      }
      for (int k = 0; k < 110; k++) {
        a.get();
        a.normalize();
        if constexpr (!angular) {
          b.get();
          b.normalize();
        }
        auto [G, A, r, u, v] = a.s;
        I amp(-1);
        I B = -r, U = amp * u, V = -amp * v;
        if (G.lo() >= 1 || G.hi() <= 0 || v.hi() <= 0)
          return OUT;
        if (B.lo() >= 3) {
          I val = B * v - I(-4, 2) * u;
          if (val.lo() > 0 || val.hi() < 0 || u.lo() >= 0)
            return OUT;
        }
        if (U.lo() > 0 && A.lo() > 0 && B.lo() > 0) {
          if ((.5 * B * B - 6 * G + 2).hi() <= 0)
            return OUT;
          if (B.lo() >= 2.25) {
            if ((V - 3 * U).lo() > 0)
              return OUT;
            if constexpr (angular) {
              if (B.lo() >= 2.60 && G.lo() > .60 && A.hi() < .24 &&
                  U.hi() < .12 &&
                  fixedK::positive(a.physical(),
                                   {A, U - B * A * .5, .5 * B * B - 6 * G + 2,
                                    G * V - B * U, 1.5 * B * V - 10 * U},
                                   ell, B))
                return CONE;
            } else {
              if (B.hi() <= 4 && G.lo() > .60 && A.hi() < .24 && U.hi() < .18 &&
                  fixedRatio::twoPlane(a.physical(), b.physical()))
                return CONE;
            }
          }
        }
        if (B.lo() >= 4) {
          I H(-3.5, .5);
          I val = B * v - H * u;
          if (val.lo() > 0 || val.hi() < 0 || u.lo() >= 0)
            return OUT;
          if ((B * A).mag() < 2 && (B * B * U).mag() < 3) {
            auto [dg, da, dr, du, dv] = a.d;
            I dc(0);
            I shift = dr / (2 - 6 * G + r * r * .5);
            dg = dg + shift * A;
            da = da + shift * (r * A * .5 + U);
            du = du + shift * (r * u - G * v);
            dv = dv + shift * (10 * u - 1.5 * r * v);
            double z =
                max(dg.mag(), max((B * da / 8).mag(),
                                  (B * B * (amp * du + dc * u) / 20).mag()));
            I lhs = B * dv - H * du;
            if ((lhs + I(12) * u.mag() * I(z)).hi() < 0)
              return RETURN;
          }
          return SPLIT;
        }
        if (r.r > 3 || G.r > .4 || v.r > 80 || u.r > 50)
          return SPLIT;
        double h = .32 / (1 + .6 * abs(r.x) + .4 * abs(A.x) + .4 * G.x);
        if (!(h > 0 && h < 1))
          throw Bad{};
        a.x = a.step(a.x, h, angular ? &ell : nullptr);
        if constexpr (!angular)
          b.x = b.step(b.x, h);
      }
    } catch (Bad &) {
    }
    return SPLIT;
  }
  void cover(Axis a, int n = 0) {
    int k = test(a);
    count[k]++;
    depth = max(n, depth);
    if (k)
      return;
    if (n >= 40) {
      printf("FAIL %.17g %.17g %.17g\n", a.g.x, a.q.x, a.w.x);
      std::exit(1);
    }
    I &x = (a.q.r >= a.g.r && a.q.r >= 8 * a.w.r)
               ? a.q
               : (8 * a.w.r >= a.g.r ? a.w : a.g);
    double l = x.x - x.r, r = x.x + x.r;
    x.r /= 2;
    x.x -= x.r;
    assert(x.x - x.r == l && (x.x + 2 * x.r) + x.r == r);
    cover(a, n + 1);
    x.x += 2 * x.r;
    cover(a, n + 1);
  }
};
template <bool angular> void batch(int q0, int q1, int jobs) {
  std::vector<Axis> work;
  for (int g = 0; g < 8; g++)
    for (int q = q0 * 8; q < q1 * 8; q++)
      for (int w = 376; w < 456; w++)
        work.push_back(Axis{I((g + .5) / 1024, 1. / 2048),
                            I((q + .5) / 1024, 1. / 2048),
                            I((w + .5) / 512, 1. / 1024)});
  std::vector<Trial<angular>> z(work.size());
  std::vector<std::thread> pool;
  std::atomic_size_t index{0};
  for (int i = 0; i < jobs; i++)
    pool.emplace_back([&] {
      checkEnvironment();
      for (;;) {
        auto j = index++;
        if (j >= work.size())
          return;
        z[j].cover(work[j]);
      }
    });
  for (auto &t : pool)
    t.join();
  Trial<angular> total;
  for (auto &x : z) {
    for (int k = 0; k < 4; k++)
      total.count[k] += x.count[k];
    total.depth = max(total.depth, x.depth);
  }
  auto c = total.count;
  assert(c[0] + work.size() == c[1] + c[2] + c[3]);
  printf("PASS %d %d %zu  %lu %lu %lu %lu %d\n", q0, q1, work.size(), c[0],
         c[1], c[2], c[3], total.depth);
  fflush(stdout);
}
} // namespace ridge
int main(int argc, char **argv) {
  using namespace ridge;
  checkEnvironment();
  assert(argc <= 2);
  int jobs = argc == 2 ? atoi(argv[1]) : 12;
  assert(jobs > 0 && jobs <= 32);
  puts("     q0 q1 boxes  splits out return cone depth");
  puts("fixed K");
  for (int i = 44; i < 58; i++)
    batch<true>(i, i + 1, jobs);
  puts("fixed q");
  for (int i = 44; i < 58; i++)
    batch<false>(i, i + 1, jobs);
  return 0;
}
