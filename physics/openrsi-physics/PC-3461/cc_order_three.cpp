// PC-3461. Exclude the negative order-three C-C rectangle.
// For the sign tests and the finite-time Sturm argument see CC_ORDER_THREE.md.
#define main cc_original_verifier
#include "verify_simple_rays.cpp"
#undef main

namespace order_three {
using namespace finite_caps;

struct Exclusion {
  long steps = 0;
  long phaseStops = 0;

  bool run(Flow w, int begin = 0, int depth = 0, int changes = 0, int inside = 0) {
    for (int i = begin; i < 140; i++) {
      if (++steps > 1100 || depth > 100)
        return false;
      auto [R, p, a, H] = w.z.hull();
      I X = linearForm(w.z, {2, -1, 0, -.5});
      I L = a + 1.;
      I g = sixG(w, R, p, L, H, false);
      // Bounds on L and G, and earlier necessary conditions for a C cap.
      if (L.hi() < .25 || g.lo() > 5.25 || g.hi() < 0 || quickP(R, X, g))
        return true;
      if (p.lo() > 0 && (g * g * g * L).lo() > 27.001)
        return true;
      if (R.hi() < -1.01 && ((4 * R + X) * R).lo() > 4.51)
        return true;

      // A has the sign of E_x, Z the sign of Y_xx.
      I A = linearForm(w.z, {0, 1, 0, .5});
      I Z = a + 2 * R * H + sq(H) / 2.;
      // Initial sign negative. A sign change can only be counted at a strict sample.
      if (H.lo() > 0 && !(changes % 2))
        ++changes;
      if (H.hi() < 0 && (changes % 2))
        ++changes;
      if (changes > 3)
        return true;
      if (changes == 3 && (Z.lo() > 0 || A.lo() > 0 || L.lo() > 4))
        return true;
      if (R.hi() < -1.01) {
        I gap = -R - root(sq(R) - 1.);
        if ((H + .75 * gap).hi() < 0 || (changes == 3 && (H - 3 * gap).lo() > 0))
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
  long calls = 0, steps = 0, accepted = 0, phaseStops = 0;
  bool cover(Jet j) {
    if (++calls > 200000 || steps > 20000000)
      return false;
    if (j.r.lo() >= 48.01)
      return true;
    if (j.r.r < .2) {
      Exclusion test;
      try {
        auto w = fromJet(j);
        // Only the reference state is needed, no tangent conditions.
        w.t = {};
        w.rel = -1;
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
    bool radial = j.r.r > 4 * j.t.r;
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

int run() {
  checkEnvironment();
  long calls = 0, steps = 0, accepted = 0, phaseStops = 0;
  for (int i = 64; i < 256; i++) {
    Sector s;
    // D in [0,64], p/D in [1/8,1/2], i.e. lambda in [1,4].
    I t((i + .5) / 512., 1. / 1024.);
    assert(t.x - t.r == i / 512. && t.x + t.r == (i + 1) / 512.);
    if (!s.cover({5, I(32, 32), t})) {
      std::fprintf(stderr, "Failed sector %d\n", i);
      return 1;
    }
    steps += s.steps;
    calls += s.calls;
    accepted += s.accepted;
    phaseStops += s.phaseStops;
  }
  std::printf("PASS order three negative, 192 sectors, %ld boxes visited, %ld propagated, "
              "%ld Sturm exclusions, %ld trial steps.\n", calls, accepted, phaseStops, steps);
  return 0;
}
} // namespace order_three

int main() { return order_three::run(); }
