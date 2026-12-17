"""Angular range near the maximum, using the forced variation of the regular germ."""

from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from subprocess import run
from tempfile import TemporaryDirectory
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from verify_stable_corridor import FLAGS, change
from verify_ads_canonical import I


def margins():
    """All constants below are checked with closed rational intervals."""
    d = Q(81, 1024)
    z = I(0, d**2)
    m = (1 + z) / 3
    a = 3 * m / (4 - 2 * m)
    b = a * a / 6 + Q(1, 8)
    rho = Q(1, 2) - a / 3
    c = 3 * rho - 2 + 2 * b
    f = 3 - 2 * a
    c.within("-.53", "-.51")
    f.within(2, "2.4")
    (6 - 8 * m).within(Q("1.82") ** 2, Q("1.83") ** 2)
    u = -10 * z
    e = I("-.056", ".056")
    g = m * (rho * u + e).exponential()
    g.within(".30", ".36")
    eta = 2 - 4 * m + 4 * (1 - g) * ((2 - 3 * rho) * u - 3 * e).exponential()
    (I(1) / eta).within(".241", ".419")
    W = (c * u + f * e).exponential()
    W.within(".855", "1.22")
    (c * W / 2).within("-.429", "-.211")
    (f * W / 6).within(0, ".50")
    q = Q("2.4") * e.hi
    r = Q(".51") * e.hi**2
    assert (1 - q) / 2 - r > 0
    assert (1 - q) * (1 + q / 2 - r) / 2 > Q(".44")
    assert (1 - q / 2) / (1 - Q(".67") * d**2 * 10 - q) / 2 < Q(".61")
    # Extra cone terms, using (2) of ALL_CONE and M <= 2.
    assert 2 * (1 + Q("1.9") * d**2) < 3
    assert 3 * d**2 * Q(".43") < Q(".01")
    angular = d * W.hi * (f.hi / 6 - c.lo * e.hi / 4)
    assert 2 * angular**2 < Q(".06") ** 2
    assert (Q("25.1") - 4) ** 2 > 2 * Q("14.9") ** 2
    assert (1 - 2 * (m * (1 - m) / (2 - m)).hi) > Q(".85") ** 2
    print("PASS regular forcing and cone margins", flush=True)


def source():
    """Reuse the signed cone solver, replacing the axis tangent and forcing."""

    s = run(
        [sys.executable, "-B", str(HERE / "halfline_comparison.py"), "--source"],
        capture_output=True,
        check=True,
        text=True,
        cwd=HERE.parents[2],
    ).stdout
    assert (
        sha256(s.encode()).hexdigest()
        == "6537cc5a6817634665518a83e36bc48abc7d2eba4d349de83e842a930aed4d82"
    )
    s = change(s, "N == 3", "N == 4")
    s = change(s, "i <= 3; i++", "i <= N; i++", 4)
    s = change(s, "using T = AD<3>;", "using T = AD<4>;")
    s = change(
        s,
        "  T dot(Four<T>",
        """  // Column 4 varies the angular constant with the chart frozen.
  T src(T u, T v, T x, double one) const {
    T t=0.;
    if constexpr (std::is_same_v<T,AD<4>>)
      t[4]=(d*(one+h*(c[2]*rootd*u+f[2]*v+h*x)))[0];
    return t;
  }
  T dot(Four<T>""",
    )
    s = change(
        s,
        "    return a + h * b / 6;",
        """    return a + h * b / 6 + src(u,v,phi2(c[2]*rootd*u+f[2]*v,h),1.);""",
    )
    s = change(
        s,
        "  P &v = a[0];",
        """  if constexpr (N>0){
    mu[4]=K.z[0]*I(.33,.09);
    nu[4]=-K.rho[0]*K.rootd[0]*mu[4];
  }
  P &v = a[0];""",
    )
    # Constant coefficient and higher powers of (sigma/B)^2, respectively.
    for name, one in [("v", "1."), ("u", "0.")]:
        for var in ["c", "f"]:
            target = f"K.dot(K.{var}, {name}.x)"
            s = change(
                s,
                target,
                f"({target}+K.{var}[2]*K.src({name}.u,{name}.v,{name}.x[2],{one}))",
            )
    # Include the extra derivative in the coefficient-tail majorant.
    s = change(
        s,
        "    t.w = (L.omega",
        """    double add=eta*L.d*L.h*(L.c[2]*L.rootd*t.u+L.f[2]*t.v+L.h*t.x[2]);
    t.w = (L.omega""",
    )
    s = change(s, "L.dot(L.f, t.x)", "(L.dot(L.f, t.x)+L.f[2]*add)")
    s = change(s, "L.dot(L.c, t.x)", "(L.dot(L.c, t.x)+L.c[2]*add)")
    s = (
        s[: s.index("    I dx=hull(0.")]
        + """    I dv=v[4], dw=w[4]+.5*(I(1.)/B+B*this->z*r[0])*dv;
    double norm=wide(std::sqrt(B)*hypo(1.83*dv.mag(),dw.mag()));
    return {x[0],y[0],s[0],x[4],y[4],s[4],norm};
  }
"""
        + s[s.index("  I P(I x) const") :]
    )
    s = change(s, "  I rl;", "  I rl, force;")
    s = change(
        s,
        "    N = wide(.42*g*sqrtd(D.hi)",
        """    // The new terms from varying the angular constant at fixed chart.
    double Emax=std::min(.056,wide(d3*sa*f));
    I q=2.4*I(Emax), p=.67*c.z*I(m)+q;
    force=hull((.5*(1-q)*(1+.5*q-.51*I(Emax)*Emax)).lo(),
               (.5*(1-.5*q)/(1-p)).hi());
    N = wide(.50*g*sqrtd(D.hi)""",
    )
    s = change(s, "hull(.48,.52)", "e.force", 2)
    s = change(s, "I(0,wide(.4*c.h))", "I(-.32,.11)*c.z")
    s = change(s, "4.*D.lo()", "(25.09-14.90*std::sqrt(e.m))*D.lo()")
    s = change(s, "i = 0; i < 11; i++", "i = 0; i < 18; i++")
    s = change(
        s,
        "      steps += test.steps;",
        """      printf("tile %zu pass %ld exclusions %ld steps %ld depth %d\\n",i,test.passes,test.drops,test.steps,test.md);
      fflush(stdout);
      steps += test.steps;""",
    )
    return s


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    s = source()
    if "--source" in sys.argv:
        print(s, end="")
        return
    margins()
    with TemporaryDirectory() as td:
        p = Path(td) / "check.cpp"
        p.write_text(s)
        run([*FLAGS, str(p), "-o", str(p.with_suffix(""))], check=True)
        run([str(p.with_suffix("")), "3"], check=True)


if __name__ == "__main__":
    main()
