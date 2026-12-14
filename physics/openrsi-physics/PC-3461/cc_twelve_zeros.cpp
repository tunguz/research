// PC-3461. Six zeros of L - 1 from each axis before the shared cut.
// The two counting rules and all inequalities are justified in CC_TWELVE_ZEROS.md.
#define main cc_original_verifier
#include "verify_simple_rays.cpp"
#undef main

namespace cc_twelve {
using namespace finite_caps;

struct Test {
  int pair;
  long steps = 0;
  long signStops = 0, timeStops = 0;

  static double upperEnergy(I L, I a, I H) {
    // The calls below guarantee L.lo() >= 1/2 by short circuit.
    assert(L.lo() >= .5);
    return (sq(H) + sq(a) / I(std::min(1., L.lo()))).hi();
  }

  // Only use the cut on G > 1/3. B is increasing, so the right endpoint
  // of R and both extremes of the positive energy give a lower bound on D.
  static bool beforeCut(I g, I R, I p, I a, I H, I L) {
    if (g.lo() <= 2 || L.lo() <= .5)
      return false;
    if (R.hi() < -.334)
      return true;
    I r(R.hi());
    I B = r + 8 * r * sq(r);
    I lo((sq(H) + sq(a) / I(std::max(1., L.hi()))).lo());
    I hi(upperEnergy(L, a, H));
    return (p - B * lo).lo() > 0 && (p - B * hi).lo() > 0;
  }

  bool run(Flow w, int begin = 0, int depth = 0, int changes = 0,
           double elapsed = -1) {
    for (int i = begin; i < 140; i++) {
      if (++steps > 10000 || depth > 100)
        return false;
      auto [R, p, a, H] = w.z.hull();
      I X = linearForm(w.z, {2, -1, 0, -.5});
      I L = a + 1.;
      I g = sixG(w, R, p, L, H, false);
      // Bounds on L and G, and earlier necessary conditions for a C cap.
      if (L.hi() < 0 || g.lo() > 6 || g.hi() < 0 || quickP(R, X, g))
        return true;
      if (p.lo() > 0 && (g * g * g * L).lo() > 27.001)
        return true;
      if (R.hi() < -1.01 && ((4 * R + X) * R).lo() > 4.51)
        return true;

      if (R.hi() < -.5251 && p.lo() > 0)
        return true;
      if (R.lo() > 0 && p.hi() < 1 && p.lo() > 0 &&
          L.lo() > .5 && p.lo() > upperEnergy(L, a, H))
        return true;
      if ((sq(H) + sq(a) / I(std::max(1., L.hi()))).lo() > .00626)
        return true;

      // Pair 4 starts negative, pair 5 positive. Never count a sample
      // that could be zero. An inherited count is valid for either child.
      bool wantPositive = (changes % 2 == 0) == (pair == 4);
      if (wantPositive ? a.lo() > 0 : a.hi() < 0)
        ++changes;
      if (changes >= 6 && beforeCut(g, R, p, a, H, L)) {
        ++signStops;
        return true;
      }
      if (elapsed >= 23 && p.lo() > 0 && R.hi() < 0 && beforeCut(g, R, p, a, H, L)) {
        ++timeStops;
        return true;
      }

      // Reuse the certified proper-time advance and splitting of Check::start.
      V radius = w.z.width();
      if (maximum(radius) > .044 || (p.x < .1 && R.x < 0 && p.r > .002)) {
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
        if (!run(std::move(other), i, depth + 1, changes, elapsed))
          return false;
        w.z = splitBand(w.z, id, true);
        return run(std::move(w), i, depth + 1, changes, elapsed);
      }
      if (p.hi() < -.01)
        return false;
      double m = max({abs(R.x), abs(p.x) * .6, abs(H.x) * .5});
      if (m > 20)
        return false;
      double dt = m > 8 ? .015625 : m > 5 ? .03125 : m > 2.3 ? .0625 : m > 1.1 ? .125 : .25;
      if (changes == 5 && p.x < .002 && R.x > -.39)
        dt = .0625;
      if (elapsed < 0 && R.hi() < 0)
        elapsed = 0;
      if (elapsed >= 0)
        elapsed += dt;
      proper(w, false, dt);
    }
    return false;
  }
};

struct Sector {
  int pair;
  long calls = 0, steps = 0, accepted = 0, signStops = 0, timeStops = 0;
  bool cover(Jet j) {
    if (++calls > 200000 || steps > 4000000)
      return false;
    if (j.r.lo() >= (j.pair == 4 ? 5.34 : 48.01))
      return true;
    if (j.r.r < .1) {
      Test test{pair};
      try {
        // Pair 5 normally uses a half-unit cut only when r < .9.
        bool shortCut = j.pair == 5 && j.r.x < .9 && j.t.lo() < .35;
        auto w = shortCut ? fromJet(j, .125, 27) : fromJet(j);
        w.t = {};
        w.rel = -1;
        if (maximum(w.z.width()) < .14 && test.run(w)) {
          ++accepted;
          steps += test.steps;
          signStops += test.signStops;
          timeStops += test.timeStops;
          return true;
        }
      } catch (Bad &) {
        // Fall through to exact bisection.
      }
      steps += test.steps;
    }
    bool radial = j.r.r > (j.pair == 4 ? .5 : 4.) * j.t.r;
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
} // namespace cc_twelve

int main(int argc, char **argv) {
  using namespace cc_twelve;
  checkEnvironment();
  if (argc != 3)
    return 2;
  int pair = std::atoi(argv[1]), i = std::atoi(argv[2]);
  assert((pair == 4 || pair == 5) && 1020 <= i && i < 1024);
  int d = pair == 4 ? 512 : 2048;
  I t((i + .5) / d, .5 / d);
  assert(t.x - t.r == double(i) / d && t.x + t.r == double(i + 1) / d);
  Sector s{pair};
  bool ok = s.cover({pair, pair == 4 ? I(4, 4) : I(32, 32), t});
  std::printf("%s %d %d %ld %ld %ld %ld %ld\n", ok ? "PASS" : "FAIL", pair, i,
              s.calls, s.accepted, s.signStops, s.timeStops, s.steps);
  return !ok;
}
