"""Rational checks for the potential and comparison constants in halfline_comparison.md.

Run from the repository root with Python 3, SymPy and Clang C++20.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from verify_ads_canonical import I, equations, parts  # noqa: E402


def potential():
    u = I('-0.00005', 0)
    e = I('-0.043', '0.043')
    for m in parts(Q(1, 3), Q(1, 2), 32):
        a = 3*m/(4-2*m)
        b = a*a/6 + Q(1, 8)
        rho = Q(1, 2) - a/3
        v = (6*m, 2-2*m, 2-4*m, -4)
        c = [w+2*b for w in (rho, 1-3*rho, 3*rho-2, 0)]
        f = [w-2*a for w in (1, -3, 3, 0)]
        terms = [v[i]*(c[i]*u+f[i]*e).exponential() for i in range(4)]

        def moment(j, k):
            return sum(x*(y**j)*(z**k) for x, y, z in zip(terms, c, f))

        moment(2, 0).within('.7', '1.1')
        moment(2, 1).within('-1.1', '1.1')
        moment(1, 2).within('-5.3', '5.3')
        moment(0, 3).within('-75', '75')
    print("PASS potential bounds (32 angular intervals)")


def exp_upper(x):
    """Upper bound via the linear lower bound for exp(-x/16)."""
    assert 0 <= x < 16
    return (1-x/16)**(-16)


def margins():
    mu = Q('.00708')
    assert mu**2 > Q(1, 20000)
    a1, a2 = Q('1.881'), Q('1.971')
    assert exp_upper(Q('6.3')*mu+mu**2/2)*10/3 < Q('3.5')
    assert Q('3.5')/(4*a1*a2)*(Q('2.11')+Q('1.34')*(1/a1+1/a2)) < Q('.84')
    assert 4*(1-exp_upper(Q('1.2')*mu)/2)*(1-mu**2-9*mu) > Q('1.8')
    for energy, e, y, cost, ue, nrate, scale in (
            (94, '4.2', '5.6', 20, 23, 19, mu),
            ('8.3', '1.24', '1.67', 6, '6.7', 6, Q('.01'))):
        # scale bounds mu in the first row and mu*tau in the second.
        assert Q(energy) < Q('.91')*6*Q(e)**2
        assert Q(energy) < 3*Q(y)**2
        assert Q('1.10')**2*3*Q(energy)/Q('.91') < (cost-mu**2*scale)**2
        assert Q('1.1')*scale+Q('5.3')*Q(e) < Q(ue)
        assert Q('5.3')*scale+75*Q(e) < 12*Q('1.414')*nrate
    assert Q('1.1')+23*mu*Q('4.12')/Q('1.414') < Q('1.6')
    assert Q('.45')+mu*(Q('.94')*23/6+Q('1.94')*Q('.8')*Q('5.6')) < Q('.54')
    assert exp_upper(19*mu)*(Q('.74')/Q('1.8')+Q('.54')) < Q('1.1')
    assert exp_upper(Q('.06')/Q('2.71')) < Q('1.023')
    assert 2/(Q('.707')-6*mu) < Q('3.02')
    assert Q('1.01')*Q('1.6') + Q('.46')*Q('3.02') < Q('3.1')
    assert Q('1.01')*Q('2.6') + Q('2.5')*Q('3.02') < Q('10.3')
    assert max(22*mu, 6*(4*mu+Q(16, 20000))) < Q('.18')
    print("PASS scalar comparison margins")


def germ_margins():
    """Scalar bounds for 0 < d <= (11/64)^2 in Section 5."""
    d, rd = Q('.03'), Q('.174')
    assert Q(11, 64)**2 < d < rd*rd
    z = d*d
    assert Q('1.04')*(47*d+Q('36.75'))+20*d < min(Q('8.65')*Q('2.2')**2, 3*Q('3.7')**2)
    assert (2*Q('4.084')*10*Q('8.042')+20)*d < 3*Q('3.7')**2
    assert Q('2.4')*Q('2.2')*d*rd < Q('.0276')
    assert exp_upper(Q('.0276')+Q('.0061')) < Q('1.035')
    # Direct term in delta Y'. Use q = f*z*E and monotonicity of exp(q)*(1-q/2).
    q = Q('.0276')
    assert (1-q)*(1+q/2)-Q('1.035')*Q('.75')*Q('.67')*(Q('2.2')*d*rd)**2 > Q('.96')
    assert exp_upper(q+Q('.0061'))*(1-q/2) < Q('1.04')
    assert Q('1.035')*Q('2.4')/6 < Q('.42')
    assert Q('1.035')*Q('.67')/2 < Q('.4')
    assert (Q('26.5')/Q('1.82'))**2+Q('11.1')**2 < Q('18.4')**2
    assert Q('.018')+6*z+Q('18.4')*Q('1.3')*d*rd < Q('.15')
    assert (Q('1.3')*d*(14*d+68*Q('2.2')*rd)/(12*Q('1.82'))
            +(11*d+Q('1.4')*Q('2.2')*rd)*Q('1.5')*d/6
            +Q('7.4')*d*rd+Q('.42')) < Q('.53')
    assert Q('1.5')*Q('.35')-11*d*rd > Q('.375')
    assert Q('1.5')*Q('.65')+11*d*rd < Q('1.125')
    assert (Q('25.1')-4)**2 > 2*Q('14.9')**2
    print("PASS upper-strip transfer margins")


def upper_check():
    from verify_projected_strip import projected, FLAGS, change
    from tempfile import TemporaryDirectory
    from subprocess import run
    # Preserve the enclosure of the unvaried germ and replace only its tangent.
    src = projected()
    src = src[:src.index("    I du = u.mu;")] + """
    I dx=hull(0.,wide(2*h)), dy=hull((.375*d).lo(), wide(1.125*g));
    I ds=I(0,wide(4*h*g));
    return {x[0], y[0], s[0], dx, dy, ds, wide(4*h*rootd)};
  }
""" + src[src.index("  I P(I x) const"):]
    src = change(src, 'int which = 1, int n = 18', 'int /* which */ = 1, int n = 18')
    # Add the explicit K-derivative in the angular, slow and radial equations.
    src = change(src, "N = wide(v * ds", "N = wide(.42*g*sqrtd(D.hi) + v * ds")
    src = change(src, "I DY = widen(c.F(u.x) * u.dx, e.edy);",
                 "I DY = hull(.48,.52) + widen(c.F(u.x) * u.dx, e.edy);")
    src = change(src, "I DS = widen(.5 * c.delta", "I DS = I(0,wide(.4*c.h)) + widen(.5 * c.delta")
    src = change(src, "h * widen(ff * dxm, e.edy + wide(h * h * X.mag() * DX.mag()))",
                 "h * (hull(.48,.52) + widen(ff * dxm, e.edy + wide(h * h * X.mag() * DX.mag())))")
    # Keep all state guards and use the first row of ALL_CONE for the tangent.
    src = src[:src.index("  double n = wide(y.n *")] + """
  I m=hull(0.,e.m), h=c.delta/6;
  I L=(1-1.5*h*m)/hull(.85,1.);
  I D=y.dy+L*y.dx;
  if (D.lo() <= 0.) return false;
  double n = wide(y.n/std::sqrt(b.lo)+.75*c.g*e.f*y.ds.mag()/std::sqrt(b.lo));
  return y.dx.mag() < 8.49*D.lo() && y.ds.mag()*y.y.mag() < 4.*D.lo() &&
         std::sqrt(e.m)*n < 19.49*D.lo();
}
""" + src[src.index("struct Tester {"):]
    src = src[:src.index("    if (u.mu.lo() >= -.00077)")] + src[src.index("    if (r < .55 && test(u))"):]
    src = change(src, "i = 0; i < 18; i++", "i = 0; i < 11; i++")
    src = src.replace('inner transversality', 'positive varying-K cone')
    if "--source" in sys.argv:
        print(src)
        return
    with TemporaryDirectory(prefix='pc3461-varyk-') as td:
        cpp = Path(td)/'upper.cpp'
        cpp.write_text(src)
        run([*FLAGS, str(cpp), '-o', str(cpp.with_suffix(''))], check=True)
        run([str(cpp.with_suffix('')), '2'], check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if "--source" not in sys.argv:
        equations()
        potential()
        margins()
        germ_margins()
        sys.stdout.flush()
    upper_check()
