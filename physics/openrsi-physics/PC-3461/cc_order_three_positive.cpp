// PC-3461. Control the positive order-three C-C rectangle.
// For the sign tests and the finite-time Sturm argument see CC_ORDER_THREE_POSITIVE.md.
#define main cc_original_verifier
#include "verify_simple_rays.cpp"
#undef main

namespace cc_positive {
using namespace finite_caps;

struct Test {
  bool central;
  double lambdaMin;
  long steps = 0;
  long phaseStops = 0;

  bool run(Flow w, int begin = 0, int depth = 0, int changes = 0, int inside = 0) {
    for (int i = begin; i < 140; i++) {
      if (++steps > (central ? 1500 : 550) || depth > 100)
        return false;
      auto [R, p, a, H] = w.z.hull();
      I X = linearForm(w.z, {2, -1, 0, -.5});
      I L = a + 1.;
      I g = sixG(w, R, p, L, H, false);
      // Bounds on L and G, and earlier necessary conditions for a C cap.
      if (L.hi() < 0 || L.lo() > 4 || g.lo() > 6 || g.hi() < 0 || quickP(R, X, g))
        return true;
      if (!central && (L.hi() < .125 || g.lo() > 5.625))
        return true;
      if (p.lo() > 0 && (g * g * g * L).lo() > 27.001)
        return true;
      if (R.hi() < -1.01 && ((4 * R + X) * R).lo() > 4.51)
        return true;

      // Initial sign positive. Count only strict alternating signs.
      if (H.hi() < 0 && !(changes % 2))
        ++changes;
      if (H.lo() > 0 && (changes % 2))
        ++changes;
      if (central) {
        // The second zero has passed in the chosen orientation.
        if (p.hi() < 0 || changes >= 2)
          return true;
      } else {
        if (changes > 3)
          return true;
        I A = linearForm(w.z, {0, 1, 0, .5});
        I Z = a + 2 * R * H + sq(H) / 2.;
        if (changes == 3 && (Z.hi() < 0 || A.lo() > 0 || L.hi() < lambdaMin))
          return true;
      }
      if (R.hi() < -1.01) {
        I gap = -R - root(sq(R) - 1.);
        if ((H - 3 * gap).lo() > 0 || (H + (central ? 1. : .875) * gap).hi() < 0)
          return true;
        if (!central) {
          I y = 1 - sq(gap);
          if ((L - lambdaMin * y * y * y).hi() < 0)
            return true;
        }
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
      if (central) {
        // A failed bound requires subdivision, never acceptance.
        if (L.lo() < .15)
          return false;
      } else if (X.lo() > 3) {
        Check after;
        after.maxsteps = 550 - steps;
        bool ok = after.run(conversion(w, false, X));
        steps += after.n;
        return ok;
      }
      double m = max({abs(R.x), abs(p.x) * .6, abs(H.x) * .5});
      if (m > 20)
        return false;
      double dt = m > 8 ? .015625 : m > 5 ? .03125 : m > 2.3 ? .0625 : m > 1.1 ? .125 : .25;
      if (dt == .25 && R.mag() < .53999 && p.mag() < .0625 && a.mag() < .0078125 &&
          H.mag() < .0078125) {
        // The estimates cover this entire next step as well as the previous ones.
        if (++inside >= 58) {
          ++phaseStops;
          return true;
        }
      } else {
        inside = 0;
      }
      proper(w, false, dt);
    }
    return false;
  }
};

struct Sector {
  bool central;
  long calls = 0, steps = 0, accepted = 0, phaseStops = 0;
  bool cover(Jet j) {
    if (++calls > 200000 || steps > 20000000)
      return false;
    if (j.r.lo() >= 5.34)
      return true;
    if (j.r.r < .1) {
      Test test{central, j.t.lo() * .5};
      try {
        bool half = j.r.x < .45 && (!central || j.t.lo() > 1.7);
        auto w = half ? fromJet(j, .5, 35) : fromJet(j);
        if (central) {
          // No tangent condition for the first pass.
          w.t = {};
          w.rel = -1;
        }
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
    bool radial = j.r.r > .5 * j.t.r;
    auto a = j, b = j;
    I &u = radial ? a.r : a.t, &v = radial ? b.r : b.t;
    double h = u.r / 2, c = u.x;
    if (h < 0x1p-47)
      return false;
    assert(c >= 2 * h && (c + h) - c == h && c - (c - h) == h);
    u = I(c - h, h);
    v = I(c + h, h);
    return cover(a) && cover(b);
  }
};

int run(bool central) {
  std::atomic_int pos{64};
  std::array<Sector, 256> sectors{};
  std::array<bool, 256> passed{};
  std::vector<std::thread> pool;
  for (int k = 0; k < 5; ++k)
    pool.emplace_back([&]() {
      checkEnvironment();
      for (;;) {
        int i = pos++;
        if (i >= 256)
          break;
        // p in [0,8], D/p in [1/2,2], i.e. lambda in [1/4,1].
        I t((i + .5) / 128., 1. / 256.);
        assert(t.x - t.r == i / 128. && t.x + t.r == (i + 1) / 128.);
        sectors[i].central = central;
        passed[i] = sectors[i].cover({4, I(4, 4), t});
        if (!passed[i])
          std::fprintf(stderr, "Failed sector %d, central=%d\n", i, int(central));
      }
    });
  for (auto &worker : pool)
    worker.join();
  long calls = 0, steps = 0, accepted = 0, phaseStops = 0;
  for (int i = 64; i < 256; i++) {
    if (!passed[i])
      return 1;
    const auto &s = sectors[i];
    steps += s.steps;
    calls += s.calls;
    accepted += s.accepted;
    phaseStops += s.phaseStops;
  }
  std::printf("PASS order three positive %s, 192 sectors, %ld boxes visited, %ld propagated, "
              "%ld Sturm exclusions, %ld trial steps.\n",
              central ? "minimum" : "transversality", calls, accepted, phaseStops, steps);
  std::fflush(stdout);
  return 0;
}
} // namespace cc_positive

int main() {
  return cc_positive::run(true) || cc_positive::run(false);
}
