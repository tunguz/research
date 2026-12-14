// PC-3461. Bound the angular energy of every C-C match with f >= 59/64.
// For the analytic continuation estimates see CC_ENERGY.md.
#define main cc_original_verifier
#include "verify_simple_rays.cpp"
#undef main

namespace cc_energy {
using namespace finite_caps;

struct Test {
  double bound;
  long steps = 0;
  long energyStops = 0;

  static double upperEnergy(I L, I a, I H, I extra) {
    // The calls below guarantee L.lo() >= 1/2 by short circuit.
    assert(L.lo() >= .5);
    return (sq(H) + sq(a) / I(std::min(1., L.lo())) + extra).hi();
  }

  bool run(Flow w, int begin = 0, int depth = 0) {
    for (int i = begin; i < 140; i++) {
      if (++steps > 3500 || depth > 100)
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

      // P/sqrt(Q) decreases. The opposite orientation covers P < 0.
      if (p.hi() < 0)
        return true;
      // Analytic bounds cover the rest of the segment of nonnegative P.
      if ((R.lo() > .25 && p.hi() < .5 && H.mag() < .15 && a.mag() < .15) ||
          (p.hi() < .00585 && a.mag() < .0625 && H.mag() < .0625 &&
           upperEnergy(L, a, H, 8 * p) < bound)) {
        ++energyStops;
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
        if (!run(std::move(other), i, depth + 1))
          return false;
        w.z = splitBand(w.z, id, true);
        return run(std::move(w), i, depth + 1);
      }
      // Only steps starting in this range can contain a zero of R.
      if (R.lo() <= .25 && R.hi() >= -.25 &&
          (L.lo() < .5 || upperEnergy(L, a, H, I(0)) > bound))
        return false;
      double m = max({abs(R.x), abs(p.x) * .6, abs(H.x) * .5});
      if (m > 20)
        return false;
      double dt = m > 8 ? .015625 : m > 5 ? .03125 : m > 2.3 ? .0625 : m > 1.1 ? .125 : .25;
      proper(w, false, dt);
    }
    return false;
  }
};

struct Sector {
  double bound;
  long calls = 0, steps = 0, accepted = 0, energyStops = 0;
  bool cover(Jet j) {
    if (++calls > 200000 || steps > 4000000)
      return false;
    if (j.r.lo() >= (j.pair == 4 ? 5.34 : 48.01))
      return true;
    if (j.r.r < .1) {
      Test test{bound};
      try {
        // Pair 5 normally uses a half-unit cut only when r < .9.
        bool shortCut = j.pair == 5 && j.r.x < .9 && j.t.lo() < .35;
        auto w = shortCut ? fromJet(j, .125, 27) : fromJet(j);
        w.t = {};
        w.rel = -1;
        if (maximum(w.z.width()) < .14 && test.run(w)) {
          ++accepted;
          steps += test.steps;
          energyStops += test.energyStops;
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

int run(int pair) {
  std::atomic_int pos{236};
  std::array<Sector, 256> sectors{};
  std::array<bool, 256> passed{};
  std::vector<std::thread> pool;
  for (int k = 0; k < 4; ++k)
    pool.emplace_back([&]() {
      checkEnvironment();
      for (;;) {
        int i = pos++;
        if (i >= 256)
          break;
        int d = pair == 4 ? 128 : 512;
        I t((i + .5) / d, .5 / d);
        assert(t.x - t.r == double(i) / d && t.x + t.r == double(i + 1) / d);
        I r = pair == 4 ? I(4, 4) : I(32, 32);
        sectors[i].bound = 6. * (256 - i) / 1024;
        passed[i] = sectors[i].cover({pair, r, t});
        if (!passed[i])
          std::fprintf(stderr, "Failed sector %d, pair=%d\n", i, pair);
      }
    });
  for (auto &worker : pool)
    worker.join();
  long calls = 0, steps = 0, accepted = 0, energyStops = 0;
  for (int i = 236; i < 256; i++) {
    if (!passed[i])
      return 1;
    const auto &s = sectors[i];
    steps += s.steps;
    std::printf("PASS %d %d %ld %ld %ld %ld\n", pair, i, s.calls, s.accepted, s.energyStops, s.steps);
    calls += s.calls;
    accepted += s.accepted;
    energyStops += s.energyStops;
  }
  std::printf("PASS all orders pair %d, 20 sectors, %ld boxes visited, %ld propagated, "
              "%ld energy stops, %ld trial steps.\n",
              pair, calls, accepted, energyStops, steps);
  std::fflush(stdout);
  return 0;
}
} // namespace cc_energy

int main() {
  return cc_energy::run(4) || cc_energy::run(5);
}
