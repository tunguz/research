"""Verify the J projection on 0 < gamma <= 81/1024. See PROJECTED_STRIP.md."""

from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import extended_strip
import verify_upper_discriminant as upper
from verify_stable_corridor import FLAGS, change


def curvature():
    # On the affine graph, v = log g and L = log B. L' >= 1.5.
    assert (1-10*extended_strip.Z/Q("1.5"))/3 > Q(".31")
    # g in [.31,m], hence the argument of the square root is <= 1+K*/(.31^3*.69)
    assert (1+extended_strip.Z)/3 < Q(".34")
    sigma = Q(".66")
    assert 1+Q(32, 729)/(Q(".31")**3*Q(".69")) < (sigma/(1-sigma))**2
    # l = log of the square root, |l'| <= 1.5.
    second = (Q(9, 4)+Q(".34")/Q(".66")**2)/2
    assert (Q(9, 16)+sigma*second) < Q(".2")*(3-sigma*Q("1.5"))**3
    assert Q(".00077") < Q(1, 1296)
    print("PASS curvature of the affine graph and overlap with upper theorem", flush=True)


def search_domain():
    # PROJECTED_STRIP.md §4. Exponential bounds use e^x <= 1/(1-x)
    # for 0 <= x < 1 or, for exp(2), a partial sum from below.
    assert 96*512/8 < 80**2
    assert Q(1, 2)/Q(".9") < Q(".6")
    assert Q(16, 3)/Q(".8") < 7 and 48/Q(".9") < 54
    assert 54 + 2*Q(".6")*7 + 2*(14+Q(".6")) < 100
    assert (1+2+2+Q(8, 6))**2 > 108/4
    assert Q(".00038") < Q(1, 2592)
    assert (1+Q(".36")*Q(".08"))/(Q(".64")*Q(".08")-Q(".01")) <= 25
    assert Q(".26") < Q(1, 3)
    assert 12*Q(".00038") < Q(".4")*Q(".2")**2
    assert 156/Q(".00038") < (3*840-2)**2
    assert 30*1296*Q(1024, 81)**2 < (3*840-2)**2
    print("PASS explicit search domain inequalities", flush=True)


def projected():
    for name, digest in [
        ("extended_strip.py", "089b40436893ef06dcefdbdeb6ba6131b696e25c79f42aee32e63c926990de42"),
        ("verify_stable_corridor.py", "03843f1cff0a7c2211957ce53b67f2ccf443e68a5e899985d61cc447261af3e8"),
    ]:
        assert sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() == digest
    s = extended_strip.inner()
    # Carry both independent partials through evaluation of the regular
    # data. Only now form the derivative along the J level set.
    s = change(s, "    I e = a.w[which]", """    I du = u.mu;
    I dv = u.nu + I(0,wide(.1*u.rootd.mag()*this->z.hi()*u.mu.mag()*u.mu.mag()));
    for (T *component : {&a.w, &v, &x, &y, &s})
      (*component)[1] = du * (*component)[1] + dv * (*component)[2];
    I e = a.w[which]""")
    s = change(s, "abs(u.nu.x) > .55 && u.mu.x > -6.5 ? 2 : 1", "1")
    s = change(s, "lev >= 38", "lev >= 58")
    s = change(s, "u.rootd.r * 7.",
               "u.rootd.r * std::min(7., 4. * (u.mu.mag() + u.nu.mag()*u.nu.mag()))")
    s = change(s, "(.5 + 4 * abs(u.nu.x))", "(4 * u.nu.mag() + .005)")
    s = change(s, "    if (r < .55 && test(u))",
               """    if (u.mu.lo() >= -.00077)
      return true;  // UPPER_DISCRIMINANT.md or A
    if (r < .55 && test(u))""")
    # The old strip has the smaller necessary bound |nu| <= 7/4.
    s = change(s, "i = 16; i < 18; i++", "i = 0; i < 18; i++")
    return change(s, "I(j * 1., 1.)", "i < 16 ? I(j * .875, .875) : I(j * 1., 1.)")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    upper.potential()
    upper.axis()
    upper.variation()
    curvature()
    search_domain()
    with TemporaryDirectory(prefix="pc3461-projection-") as td:
        out = Path(td) / "projected"
        source = out.with_suffix(".cpp")
        source.write_text(projected())
        run([*FLAGS, str(source), "-o", str(out)], check=True)
        run([str(out), "4"], check=True)


if __name__ == "__main__":
    main()
