// PC-3461. Check both orientations in the order-four C-C rectangle.
// For the sign tests and the finite-time Sturm argument see CC_ORDER_FOUR.md.
#define main cc_original_verifier
#include "verify_simple_rays.cpp"
#undef main

namespace cc_four {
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
      if (L.hi() < .125 || L.lo() > 8 || g.lo() > 5.625 || g.hi() < 0 || quickP(R, X, g))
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
      if (changes > 4)
        return true;
      if (changes == 4) {
        I A = linearForm(w.z, {0, 1, 0, .5});
        I Z = a + 2 * R * H + sq(H) / 2.;
        if (A.lo() > 0)
          return true;
        if (pair == 4 ? Z.lo() > 0 || (L * minimum).lo() > 1 : Z.hi() < 0 || L.hi() < minimum)
          return true;
      }
      if (R.hi() < -1.01) {
        I gap = -R - root(sq(R) - 1.);
        if ((H - 7 * gap).lo() > 0 || (H + .875 * gap).hi() < 0)
          return true;
        I y = 1 - sq(gap);
        if (pair == 4) {
          if ((L * minimum * y).lo() > 1)
            return true;
          if (changes == 4 && ((H + gap) * minimum - gap).lo() > 0)
            return true;
        } else if ((L - minimum * y * y * y * y * y * y * y).hi() < 0)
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
      int score = 0;
      if (dt == .25 && a.mag() < .0078125 && H.mag() < .0078125) {
        if (R.mag() < .53999 && p.mag() < .0625)
          score = 88;
        else if (R.lo() >= -.5 && R.hi() <= -.125 && p.hi() < .375 && p.lo() > 0)
          score = 75;
        else if (R.lo() > -.3999 && R.hi() < .25)
          score = 45;
      }
      inside = score ? inside + score : 0;
      if (inside >= 6300) {
        ++phaseStops;
        return true;
      }
      proper(w, false, dt);
    }
    return false;
  }
};

struct Sector {
  int pair;
  long calls = 0, steps = 0, accepted = 0, phaseStops = 0;
  bool cover(Jet j) {
    if (++calls > 200000 || steps > 20000000)
      return false;
    if (j.r.lo() >= (pair == 4 ? 5.34 : 48.01))
      return true;
    if (j.r.r < .1) {
      double minimum = j.t.lo() * (pair == 4 ? .5 : 2.);
      int budget = j.t.r < 0x1p-19 ? 1100 : 260;
      Test test{pair, minimum, budget};
      try {
        bool half = pair == 4 && j.r.x < .45;
        auto w = half ? fromJet(j, .5, 35) : fromJet(j);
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
    bool radial = j.r.r > (pair == 4 ? .0625 : 2.) * j.t.r;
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

int mainTest() {
  std::atomic_int pos{0};
  std::array<Sector, 384> sectors{};
  std::array<bool, 384> passed{};
  std::vector<std::thread> pool;
  for (int k = 0; k < 6; ++k)
    pool.emplace_back([&]() {
      checkEnvironment();
      for (;;) {
        int seq = pos++;
        if (seq >= 384)
          break;
        int pair = 4 + seq % 2, i = 64 + seq / 2;
        int d = pair == 4 ? 128 : 512;
        I t((i + .5) / d, .5 / d);
        assert(t.x - t.r == double(i) / d && t.x + t.r == double(i + 1) / d);
        I r = pair == 4 ? I(4, 4) : I(32, 32);
        auto &s = sectors[seq];
        s.pair = pair;
        passed[seq] = s.cover({pair, r, t});
        std::printf("%s %d %d %ld %ld %ld %ld\n", passed[seq] ? "PASS" : "FAIL",
                    pair, i, s.calls, s.accepted, s.phaseStops, s.steps);
        std::fflush(stdout);
      }
    });
  for (auto &worker : pool)
    worker.join();
  for (bool ok : passed)
    if (!ok)
      return 1;
  return 0;
}
} // namespace cc_four

int main() { return cc_four::mainTest(); }
