"""Reproduce the jet enclosure and the supporting-field algebra."""

import subprocess
import tempfile
from pathlib import Path

import sympy as sp


def identities():
    ell, h, theta, kappa, length = sp.symbols("ell h theta kappa length")
    a = 1 - h
    b = 3*h - 2
    c = (3*h - 1)/2
    offsets = [-sp.S.Half, 1 - 3*h, b, 1, 1 - 3*h/2, c]
    pl = sum(1/(ell + d) for d in offsets) - 6/ell
    ph = sum(sp.diff(d, h)/(ell + d) for d in offsets)
    s = sp.cancel((1 + ell)*pl + h*ph)
    assert sp.cancel(s - sp.Rational(3, 2)*(
        1/(ell - sp.S.Half) + 2/(ell + b) + 1/(ell + c) - 4/ell)) == 0
    m = sp.S.Half - 2*b*(ell - sp.S.Half)/(ell + b) - c*(ell - sp.S.Half)/(ell + c)
    assert sp.cancel(ell*(ell - sp.S.Half)*s - sp.Rational(3, 2)*m) == 0
    assert sp.cancel(s.subs(ell, 3*h - 1) - (3 - 4*h)/((2*h - 1)*(3*h - 1))) == 0
    f = 2*a**2*(3 - 4*h)**2 - (2*h - 1)**4*(3*h - 1)**2
    assert f.subs(h, sp.Rational(678, 1000)) > 0 > f.subs(h, sp.Rational(679, 1000))

    # Unit left slope cap differential in (T, Delta, H).
    A = 1/(kappa*sp.cos(theta))
    B = 1 - sp.cos(theta) - sp.sin(theta)/sp.sqrt(3) - sp.Rational(2, 3)
    Z = A*(sp.Rational(2, 3)*(length + 1) - kappa*B)
    h0, ell0 = kappa/(1 + kappa), length/(1 + kappa)
    assert sp.cancel((1/(1 + A)).subs(theta, 0) - h0) == 0
    assert sp.cancel((3*Z/(2*(1 + A))).subs(theta, 0) - (1 + ell0)) == 0
    assert sp.cancel(sp.diff(sp.tan(theta)/(1 + A), theta).subs(theta, 0) - h0) == 0
    m, g = sp.symbols("m g")
    pm = 2*m*(1-m)
    angular = lambda x: 8*x**3*(1-x)**2*(1-2*x)
    assert sp.expand(4*m*pm*(1-m)*(pm-m) - angular(m)) == 0
    assert sp.expand(angular((1-g)/2) - angular(g)
                     - g*(1-g)**2*(3*g-1)**2*(7*g+1)/4) == 0
    assert sp.Rational(1, 8)*sp.Rational(7, 8)*(sp.Rational(4, 9)
            - sp.Rational(1, 8)) > sp.Rational(2, 81)
    print("PASS endpoint response, generating function and angular bounds", flush=True)


def verify():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "jet"
        flags = "-std=c++20 -O3 -ffp-contract=off -fno-fast-math -frounding-math -pthread"
        subprocess.run(["clang++", *flags.split(), str(Path(__file__).with_suffix(".cpp")),
                        "-o", str(exe)], check=True)
        subprocess.run([str(exe)], check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    identities()
    verify()
