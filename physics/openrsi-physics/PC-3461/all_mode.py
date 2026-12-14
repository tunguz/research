"""Two interval calculations for ALL_MODE.md. Run with python3 -B all_mode.py."""

from fractions import Fraction as Q
import hashlib
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def margins():
    """Exact checks of the two continuation arguments' tight estimates."""
    if not __debug__:
        raise RuntimeError("the proof requires assertions")
    a = Q(".0077")
    eps, theta = Q("1e-45"), Q("1e-10")
    # Section 2. Mode estimate, differentiated oscillator and integral errors.
    assert 3 * Q(11007, 32768) - 1 < Q(19, 64)**4
    assert Q(".004") / a < Q(".52")
    assert 10 / (Q(".99") * a) < 37**2
    assert (Q("1.01")*256**2 + 210*256) / Q(".99") < 130000
    dw = Q(1, 2)*(130000 + 300000)*260
    ds = Q(1, 2)*(1600 + 12*300000) + Q(5, 2)*(520000 + 30*130000)
    assert dw + ds < 10**8
    variation = 10**16 * (10**12 + 100*10**8) * eps
    assert variation < Q("2e-17") < Q("1e-10") * a**3
    # Section 3. The exponential is bounded by the geometric series.
    energy = Q(10) / Q(".0009") * (9*651)**5 / (1-Q(".003"))**2
    assert energy < (4 * 10**11)**2
    assert Q(".024")**5 * 12000**2 > 1
    assert Q(".4")**5 * 10**2 > 1
    bounds = map(Q, ["2e-11", "6e-15", "2e-18", "3e-19"])
    for n, limit in enumerate(bounds, start=1):
        # Square after separating out the rational part of the estimate.
        left = limit - eps * (200 + 4*10**11 * 12000) * 650**n / n
        right_sq = (eps * 4*10**11 * 10)**2 * (1300*theta)**n / theta**5
        assert left > 0 and left**2 > right_sq
    print("PASS continuation margins", flush=True)


def source(name, digest):
    data = (ROOT / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"review the changes in {name} before replaying")
    return data.decode()


def cone():
    # Keep the canonical equations, interval evaluation and sector tests.
    source("mid_cone.cpp", "ee4dfe86644cd6c3e0488fdd5c0ba5a77387760e785d81d51615e7d7f0bfc2fe")
    code = source("all_cone.cpp", "08a89218dbeb39c628421cfa3b60c3bc639bb41ece33e86bce73bde6aed31c91")
    code = code[:code.index("int main()")]
    for old, new in [
        # Smaller state box, with the entire frequency range.
        ("l < 8;", "l < 80;"),
        ("800).l", "8000).l"),
        ("800).h", "8000).h"),
        ("q(308).h", "q(198).h"),
        ("q(14).l", "q(38).l"),
        ("i / 8., (i + 1) / 8.);", "i / 320., (i + 1) / 320.);"),
        ("j = -48; j < 48;", "j = -16; j < 16;"),
        ("j / 32., (j + 1) / 32.", "j / 64., (j + 1) / 64."),
        ("b.d1.mag() < .16", "b.d1.mag() < 1"),
        ("D.F.h < 1.21", "D.F.h < 1.06"),
        ("I t(0, 1.7);", "I t(0, 1.875);"),
        ("g, dmax, Mmax;", "g, dmax, Mmax, low, alpha;"),
        ("qq.l <= .2 || j.l <= .4", "qq.l <= .005 || j.l <= .25"),
        # The variation of the R-dependent allowance contributes -alpha R'.
        ("I At = aa - bb * s;", "I At = aa - bb * s - alpha * (1 + R);"),
        ("I c1 = At * (1 - C * pg.mag());",
         "I c1 = At * (1 - C * pg.mag()) - alpha * (1 - R);"),
        ("I c3 = .5 * bb * qq",
         "I c3 = alpha * s * (3*u - .5*z*F1) + .5 * bb * qq"),
        ("q(120).h", "q(103).h"),
        ("I(-g.h, g.h)", "I(-low.h, g.h)"),
        ("level > 60 || calls > 3000000", "level > 60 || calls > 50000000"),
    ]:
        if code.count(old) != 1:
            raise ValueError(old)
        code = code.replace(old, new)
    # The lower contact is now at -low, upper at +g.
    if code.count("w.l <= -g.l") != 2:
        raise ValueError("lower contacts")
    code = code.replace("w.l <= -g.l", "w.l <= -low.l")
    return code + r"""
int main() {
  assert(fegetround() == FE_TONEAREST);
  state_test(71);
  Audit test{q(80), q(50), q(112), q(40), q(73), q(71), q(4), q(13), q(40)};
  return test.run() ? 0 : 1;
}
"""


def cut():
    code = source("d_next_axis.cpp", "4cb9eb39e74ee36c471d1be127778bc072beea3744b6a5c94e8a9c8211a1540f")
    # Only the interval and first-variation arithmetic.
    return code[:code.index("struct M {")] + r"""
I powlog(I x) {
  assert(x.mag() < .02);
  I y = x / (2 + x), z = y * y;
  return 2 * y * (1 + z * (I(1)/3 + z * (I(1)/5 + z/7))) + sym(1.e-17);
}
D log1p(D x) { return {powlog(x.v), x.d / (1 + x.v)}; }
D exp1(D x) {
  assert(x.v.mag() < .02);
  I t = 1;
  for (int i = 8; i >= 1; --i)
    t = 1 + x.v * t / i;
  t = t + sym(1.e-18);
  return {t, t * x.d};
}

int main() {
  assert(fegetround() == FE_TONEAREST);
  int n = 0;
  for (int j = 44028; j < 65536; j++) {
    D m(I(j / 131072., (j + 1) / 131072.)), a = 3*m - 1;
    // Axis. F is F_v/g, eta is delta g/a. Never divide by g.
    D g = 1 - 2*m + a*D(sym(1.0001e-8)), v = a*a*(1 + D(sym(4.0001e-8)));
    D P = v + 2*g*(1-g);
    D B1 = D(sym(1.e-44)) + 2*(1-g)*(P-g), u = 2 - 4*g;
    D F = 2*(B1 + 2*P*(1-g));
    D N = 2*(P+g*u)*B1 + 4*g*P*((1-g)*(u-1)-(P-g)) - 3*a*g*F;
    assert((N-.1*a).v.lo > 0 && F.v.lo > 1 && F.v.hi < 20);
    D eta = -(a*a*F + 2*P*D(sym(1.e-34)))*g/(a*N);
    D w = 255./256, z = 1-w;
    D ga(sym(1.0001e-8), eta.v), va(sym(4.0001e-8), (1-3*eta).v);

    // At the cut Q denotes a Q_physical and R0 denotes Q_physical,x.
    D dG = a*(-z+ga+va*w) + D(sym(1.e-16), sym(1.e-10));
    D G = m+dG, V = a*a*(1+va) + D(sym(1.e-16), sym(1.e-10));
    D Q = w*(z*z+3*ga*w+va*w*w) + D(sym(1.e-16), sym(1.e-10));
    D R0 = z*(3*z-2)+6*ga*w+3*va*w*w + D(sym(1.e-16), sym(1.e-10));
    Q.d = (w*w*w + 3*eta*w*w*z).v + sym(1.e-10);
    D t = rt(Q), R = R0/(2*t), H = t*V/(a*G), L0 = 2-2*m;
    D Y(sym(1.e-16), sym(1.e-10)), W(sym(1.e-16), sym(1.e-10));
    D B = Q*Y/(a*a*G), C = (4*R-H)*B + Q*t*W/(a*a*a);
    D dL = -2*dG+a*(B+2*R*H-H*H), L = L0+dL;

    // Canonical coordinates and the derivative in the new cone.
    D U = (3*log1p(dG/m) + log1p(dL/L0))/a;
    D alpha = 3*m/(4-2*m), beta = alpha*alpha/6+.125, rho = .5-alpha/3;
    D E = log1p(dG/m)/a-rho*U, h = exp1(a*(beta*U-alpha*E)), root = rt(a);
    D p = ((L+2)*H+a*C)/(a*L);
    D e1 = H-rho*a*p;
    D Z = h*e1/root, Rc = h*(R+alpha*e1-beta*a*p), pc = h*p;
    D X = U+.75*a*E*E, Bc = Z+.5*root*Rc*E, Yc = pc+1.5*root*E*Bc;
    D M0 = -U, f = rt(1-m*(1-m)*M0/(2-m)), Lc = (1.5*f*f-.5)/f;
    I D1 = Yc.d+Lc.v*X.d, T = Yc.v*Rc.d;
    I A = I(112)/100-I(4)/10*(rt(M0.v)+1+Rc.v);
    I n2 = M0.v*((6-8*m.v)*E.d*E.d + Bc.d*Bc.d);
    assert(M0.v.hi < .03999 && pc.v.hi < .04999 && E.v.mag() < .25 &&
           Rc.v.hi < 1.0299 && D1.lo > 0 && X.d.mag() < (I(8)/10*D1).lo &&
           T.mag() < (A*D1).lo && n2.hi < (.25*D1*D1).lo);
    ++n;
  }
  printf("PASS %d axis bins\n", n);
}
"""


def main():
    margins()
    flags = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
             "-ffp-contract=off", "-fno-fast-math", "-frounding-math"]
    with tempfile.TemporaryDirectory() as directory:
        for task in [cut, cone]:
            exe = Path(directory) / task.__name__
            cpp = exe.with_suffix(".cpp")
            cpp.write_text(task())
            subprocess.run(["clang++", *flags, "-I", ROOT, cpp, "-o", exe], check=True)
            subprocess.run([exe], check=True)


if __name__ == "__main__":
    main()
