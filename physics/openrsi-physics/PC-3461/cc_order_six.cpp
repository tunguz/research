// PC-3461. Check the negative orientation in the order-six C-C rectangle.
// For the sign tests and the finite-time Sturm argument see CC_ORDER_SIX.md.
#define main cc_original_verifier
#include "verify_simple_rays.cpp"
#undef main

namespace cc_six {
using namespace finite_caps;

struct Test {
  int pair;
  double minimum;
  int budget;
  long steps = 0;
  long phaseStops = 0;

  bool run(Flow w, int begin = 0, int depth = 0, int changes = 0, int inside = 0) {
    for (int i = begin; i < 140; i++) {
      if (++steps > budget || depth > 100)
        return false;
      auto [R, p, a, H] = w.z.hull();
      I X = linearForm(w.z, {2, -1, 0, -.5});
      I L = a + 1.;
      I g = sixG(w, R, p, L, H, false);
      // Bounds on L and G, and earlier necessary conditions for a C cap.
      if (L.hi() < .125 || L.lo() > 4 || g.lo() > 5.625 || g.hi() < 0 || quickP(R, X, g))
        return true;
      if (p.lo() > 0 && (g * g * g * L).lo() > 27.001)
        return true;
      if (R.hi() < -1.01 && ((4 * R + X) * R).lo() > 4.51)
        return true;

      // H starts positive in pair 4 and negative in pair 5.
      if (H.hi() < 0 && ((changes % 2) == (pair == 5)))
        ++changes;
      if (H.lo() > 0 && ((changes % 2) == (pair == 4)))
        ++changes;
      if (changes > 6)
        return true;
      if (changes == 6) {
        I A = linearForm(w.z, {0, 1, 0, .5});
        I Z = a + 2 * R * H + sq(H) / 2.;
        if (A.lo() > 0)
          return true;
        if (pair == 4 ? Z.lo() > 0 || (L * minimum).lo() > 1 : Z.hi() < 0 || L.hi() < minimum)
          return true;
      }
      if (R.hi() < -1.01) {
        I gap = -R - root(sq(R) - 1.);
        if ((H - 3 * gap).lo() > 0 || (H + .875 * gap).hi() < 0)
          return true;
        I y = 1 - sq(gap);
        if (pair == 4) {
          if ((L * minimum * y).lo() > 1)
            return true;
          if (changes == 6 && ((H + gap) * minimum - gap).lo() > 0)
            return true;
        } else if ((L - minimum * y * y * y).hi() < 0)
          return true;
      }

      // Reuse the certified proper-time advance and splitting of Check::start.
      V radius = w.z.width();
      if (maximum(radius) > .044) {
        int id = -1;
        double d = largest(w.z, id);
        if (id < 0)
          return false;
        if (d * 1.6 < maximum(radius)) {
          recombine(w.z, std::max_element(radius.begin(), radius.end()) - radius.begin());
          largest(w.z, id);
        }
        auto other = w;
        other.z = splitBand(w.z, id, false);
        if (!run(std::move(other), i, depth + 1, changes, inside))
          return false;
        w.z = splitBand(w.z, id, true);
        return run(std::move(w), i, depth + 1, changes, inside);
      }
      if (X.lo() > 3) {
        Check after;
        after.maxsteps = budget - steps;
        bool ok = after.run(conversion(w, false, X));
        steps += after.n;
        return ok;
      }
      double m = max({abs(R.x), abs(p.x) * .6, abs(H.x) * .5});
      if (m > 20)
        return false;
      double dt = m > 8 ? .015625 : m > 5 ? .03125 : m > 2.3 ? .0625 : m > 1.1 ? .125 : .25;
      // Corrected Prüfer angle, in units of 1/400 radian.
      if (inside >= 7740 && p.lo() > 0 && R.lo() > -.61999) {
        ++phaseStops;
        return true;
      }
      int score = 0;
      if (a.mag() < .00390625 && H.mag() < .00390625) {
        if (p.lo() > 0 && R.lo() > -.5199 && R.hi() < -.4931 && p.hi() <= .025)
          score = 95;
        else if (p.lo() > 0 && R.lo() > -.5299 && R.hi() < -.4701 && p.hi() <= .1)
          score = 93;
        else if (p.lo() > 0 && R.lo() > -.5199 && R.hi() < -.4201 && p.hi() <= .25)
          score = 90;
        else if (p.lo() > 0 && R.lo() >= -.5 && R.hi() < -.3201 && p.hi() <= .625)
          score = 86;
        else if (p.lo() > 0 && R.lo() > -.4499 && R.hi() < -.1001)
          score = 82;
        else if (R.lo() > -.3699 && R.hi() < .1999)
          score = 73;
      }
      inside = score ? inside + int(4 * dt * score) : 0;
      proper(w, false, dt);
    }
    return false;
  }
};

// This pilot calculation only chooses a shear. Its accuracy is irrelevant.
// The verified sweep below covers the required domain for any slope in [-8,8].
V pilotField(V x) {
  auto [r, p, a, h] = x;
  double z = (p * p + p * h + h * h) / 3;
  return {.25 - r * r + r * p - a / 4 - z / 2, r * p - z, (1 + a) * h, -a - r * h};
}

V pilotShift(V x, V y, double k) {
  for (int j = 0; j < 4; j++)
    x[j] += k * y[j];
  return x;
}

double pilot(int pair, double t) {
  double lower = 0, upper = pair == 4 ? 1 : 4;
  for (int n = 0; n < 38; n++) {
    double r = (lower + upper) / 2;
    auto a = initial(22, pair, .125, I(r), I(t));
    V x{a[0].x, a[1].x, a[2].x - 1, a[3].x};
    for (int k = 0; k < 950; k++) {
      if (!(abs(x[0]) < 1.3 && abs(x[1]) < 24 && abs(x[3]) < 18))
        break;
      constexpr double d = .04;
      auto f1 = pilotField(x);
      auto f2 = pilotField(pilotShift(x, f1, d / 2));
      auto f3 = pilotField(pilotShift(x, f2, d / 2));
      auto f4 = pilotField(pilotShift(x, f3, d));
      for (int j = 0; j < 4; j++)
        x[j] += d / 6 * (f1[j] + 2 * f2[j] + 2 * f3[j] + f4[j]);
    }
    if (x[0] > 0)
      upper = r;
    else
      lower = r;
  }
  return (lower + upper) / 2;
}

double chooseShear(int pair, double t) {
  try {
    constexpr double e = 1. / 8192;
    double v = (pilot(pair, t + e) - pilot(pair, t - e)) / (2 * e);
    if (std::isfinite(v))
      return std::max(-8., std::min(8., v));
  } catch (Bad &) {
  }
  return 0.;
}

// j.r stores the coordinate before the shear, j.t the actual angular variable.
// Differentiate in these two coordinates. The first is the radial derivative.
Flow shearJet(Jet j, double t0, double slope) {
  const I r0 = I(j.r.x) + slope * (I(j.t.x) - I(t0));
  const I rb = j.r + slope * (j.t - I(t0));
  double x = (j.pair == 5 ? j.r.x < .9 : j.r.x < .45) ? .5 : .25;
  for (;;) {
    try {
      int N = x > .3 ? 35 : 27;
      auto c = initial(N, j.pair, x, r0, I(j.t.x));
      auto v = initial(N, j.pair, x, AD(rb, 1, slope, 0), AD(j.t, 0, 1, 0));
      Flow w;
      V e{}, a{}, b{}, z{};
      for (int i = 0; i < 4; i++) {
        I m = i == 2 ? c[i] - 1 : c[i];
        w.z.x[i] = m.x;
        w.t.x[i] = v[i].u.x;
        auto p = v[i].u * j.r.r, q = v[i].v * j.t.r;
        a[i] = p.x;
        b[i] = q.x;
        e[i] = wide(m.r + p.r + q.r);
        z[i] = v[i].u.r;
      }
      w.z.cols.push_back(a);
      w.z.cols.push_back(b);
      w.z.box(e);
      w.t.box(z);
      if (x > .07 && maximum(w.z.width()) > .06)
        throw Bad{};
      return w;
    } catch (Bad &) {
      x *= .5;
      if (x < .03)
        throw;
    }
  }
}

struct Sector {
  int pair;
  long calls = 0, steps = 0, accepted = 0, phaseStops = 0;
  double t0 = 0, slope = 0;
  bool run(I r, I t) {
    t0 = t.x;
    slope = chooseShear(pair, t0);
    assert(abs(slope) <= 8 && t.r <= 1. / 256);
    return cover({pair, I(.625, .5), t}, true) && cover({pair, r, t}, false);
  }
  bool cover(Jet j, bool skew) {
    if (++calls > 500000 || steps > 60000000)
      return false;
    // The omitted ordinary boxes lie strictly inside the sheared strip.
    if (!skew && j.r.lo() > .16 && j.r.hi() < 1.075)
      return true;
    if (!skew && j.r.lo() >= (pair == 4 ? 5.34 : 48.01))
      return true;
    if (j.r.r < .1) {
      double minimum = .875;
      int budget = j.t.r < 0x1p-19 ? 1100 : 230;
      Test test{pair, minimum, budget};
      try {
        bool half = pair == 4 && j.r.x < .45;
        auto w = skew ? shearJet(j, t0, slope) : half ? fromJet(j, .5, 35) : fromJet(j);
        if (maximum(w.z.width()) < .14 && test.run(w)) {
          ++accepted;
          steps += test.steps;
          phaseStops += test.phaseStops;
          return true;
        }
      } catch (Bad &) {
        // Fall through to exact bisection.
      }
      steps += test.steps;
    }
    double scale = skew ? (pair == 4 && t0 > 1.921875 ? .00390625 : .015625)
                        : (pair == 4 ? .25 : 2.);
    bool radial = j.r.r > scale * j.t.r;
    auto a = j, b = j;
    I &u = radial ? a.r : a.t, &v = radial ? b.r : b.t;
    double h = u.r / 2, c = u.x;
    if (h < 0x1p-47)
      return false;
    assert(c >= 2 * h && (c + h) - c == h && c - (c - h) == h);
    u = I(c - h, h);
    v = I(c + h, h);
    return cover(a, skew) && cover(b, skew);
  }
};

int mainTest(bool partial) {
  std::atomic_int pos{0};
  std::array<Sector, 35> sectors{};
  std::array<bool, 35> passed{};
  std::vector<std::thread> pool;
  for (int k = 0; k < 6; ++k)
    pool.emplace_back([&]() {
      checkEnvironment();
      for (;;) {
        int seq = pos++;
        if (seq >= (partial ? 4 : 35))
          break;
        int pair = 5;
        int i = seq < 4 ? 944 + seq : (seq < 16 ? 220 + seq : 221 + seq);
        int d = seq < 4 ? 2048 : 512;
        I t((i + .5) / d, .5 / d);
        assert(t.x - t.r == double(i) / d && t.x + t.r == double(i + 1) / d);
        I r = pair == 4 ? I(4, 4) : I(32, 32);
        auto &s = sectors[seq];
        s.pair = pair;
        passed[seq] = s.run(r, t);
        std::printf("%s %d %d %ld %ld %ld %ld\n", passed[seq] ? "PASS" : "FAIL",
                    pair, i, s.calls, s.accepted, s.phaseStops, s.steps);
        std::fflush(stdout);
      }
    });
  for (auto &worker : pool)
    worker.join();
  for (int j = 0; j < (partial ? 4 : 35); ++j)
    if (!passed[j])
      return 1;
  return 0;
}
} // namespace cc_six

int main(int argc, char **) { return cc_six::mainTest(argc > 1); }
