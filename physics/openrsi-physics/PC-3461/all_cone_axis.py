"""Replay the quarter-cut transfer of ALL_CONE.md using Clang C++20."""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


# Reuse the scalar regular jet, its majorant and the interval operations.
DRIVER = r"""

struct Axis {
  long cells = 0, germs = 0, accepted = 0;
  I logb(I a) {
    I v = (a - 1) / (a + 1);
    if (v.mag() > .5)
      throw Bad{};
    I w = sq(v), p = 1;
    for (int i = 20; i >= 1; i--)
      p = 1 + w * p * (2 * i - 1) / (2 * i + 1);
    return 2 * v * p + I(0, 0x1p-46);
  }
  bool test(I g, I P, I d) {
    I h = d * d, T = d * root(d);
    I m = (1 + h) / 3, L0 = 2 * (1 - m), a = 3 * m / (4 - 2 * m),
      b = .125 + a * a / 6, rho = .5 - a / 3, A0 = m * m * m * L0;
    I eps = h * h * (15 + h * (7 + h * (-9 + h * (-3 + 2 * h)))) / 4;
    I dg = 16 * (1 - eps) / (729 * g * P), la = dg - 2 * (1 - g) * (P - g),
      v = P - 2 * g * (1 - g);
    I A = g * g * P / A0;
    if ((g * P).hi() < .000438 || A.lo() > 1 ||
        (g / 2 + 3 * P / 16 + dg / 48).lo() > 1)
      return true;
    {
      I x = g + .25 * v + I(.0261, .0053) * la;
      if (x.lo() > .46 || x.hi() < .20)
        return true;
      I w = v + I(.184, .067) * la;
      if ((w - 1.8 * x).lo() > 0 || (w + 1.8 * x).hi() < 0)
        return true;
      if (la.lo() >= 0 && g.hi() < .10)
        return true;
    }
    try {
      I u = logb(A);
      if ((u + 12 * h).lo() > 0 &&
          (-.5 * logb(P / (m * L0)) + a * u / 3).mag() < (2.5 * T).lo()) {
        accepted++;
        return true;
      }
    } catch (Bad &) {
    }
    if (g.r > .05 || P.r > .05)
      return false;
    ++germs;
    auto s = scalar(g, P, dg);
    I G = s.G, L = s.L;
    if (G.lo() > .46 || G.hi() < .20)
      return true;
    I q = G * G * G * L / A0, q2 = G * L / (m * L0);
    if (q.lo() > 1 || q.hi() < .52 || q2.lo() > 1.62 || q2.hi() < .53)
      return true;
    I u = logb(q);
    if ((u + qMax * h).hi() < 0)
      return true;
    I e = -.5 * logb(q2) + a * u / 3;
    if ((e - 1.9 * T).lo() > 0 || (e + 1.9 * T).hi() < 0)
      return true;
    I V = root(I(2)) * s.V, R = root(I(2)) * s.R;
    I p = 3 * V + root(I(2)) * s.N / L;
    if (p.hi() < 0 || (p - 17 * d * h).lo() > 0)
      return true;
    I es = V - rho * p, r = R + a * es - b * p;
    if (r.hi() <= 0)
      return true;
    I alpha = 3 * G - 1, beta = 9 * G * L / 4 - 1;
    I D = (6 * sq(alpha) * sq(1 + beta) + 6 * sq(beta) + 4 * beta * sq(beta) -
           2 * eps) /
          (3 * (1 + alpha) * sq(1 + beta));
    if ((D + 3 * sq(es + .5 * r * e) + .75 * sq(r * e) - 19.25 * d * h * r)
            .lo() > 0)
      return true;
    return false;
  }
  bool run(I g, I P, I d, int lev = 0) {
    ++cells;
    try {
      if (g.lo() > 0 && P.lo() > 0 && test(g, P, d))
        return true;
    } catch (Bad &) {
    }
    if (lev > 65 || cells > 10000000) {
      printf("FAIL %ld g %.11g +- %g P %.11g +- %g d %.11g +- %g\n", cells, g.x,
             g.r, P.x, P.r, d.x, d.r);
      return false;
    }
    I *a = g.lo() <= 0                      ? &g
           : P.lo() <= 0                    ? &P
           : 2 * g.r >= max(P.r, d.r * .25) ? &g
           : P.r >= d.r * .25               ? &P
                                            : &d;
    a->r *= .5;
    double x = a->x;
    for (int i : {-1, 1}) {
      a->x = x + i * a->r;
      assert(a->x - x == i * a->r);
      if (!run(g, P, d, lev + 1))
        return false;
    }
    return true;
  }
  double qMax = 9.8;
};
int main() {
  assert(std::fegetround() == FE_TONEAREST);
  volatile double half = std::numeric_limits<double>::min() / 2;
  assert(half > 0. && half + half == std::numeric_limits<double>::min());
  Axis a;
  if (!a.run(I(33. / 64, 31. / 64), I(1.5 + 1. / 2048, 1.5 - 1. / 2048),
             I(21. / 128, 11. / 128)))
    return 1;
  printf("PASS %ld cells %ld accepted %ld germs\n", a.cells, a.accepted,
         a.germs);
}
"""


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    previous = Path(__file__).with_name("verify_ads_exterior.cpp").read_text()
    scalar, marker, _ = previous.partition("struct Ex {")
    assert marker and "Data scalar(" in scalar
    with TemporaryDirectory(prefix="pc3461-cone-") as work:
        source = Path(work) / "axis.cpp"
        exe = Path(work) / "axis"
        source.write_text(scalar + DRIVER)
        run(
            [
                "clang++",
                "-std=c++20",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-ffp-contract=off",
                "-fno-fast-math",
                "-frounding-math",
                source,
                "-o",
                exe,
            ],
            check=True,
        )
        run([exe], check=True)


if __name__ == "__main__":
    main()
