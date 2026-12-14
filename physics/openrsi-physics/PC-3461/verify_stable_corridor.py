"""Reproduce STABLE_CORRIDOR.md using SymPy, Python 3 and Clang C++20.

The substitutions below adapt the previously checked axis enclosures
without modifying their files. All arithmetic checks need assertions.
"""

from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FLAGS = "clang++ -std=c++20 -O3 -Wall -Wextra -Werror -ffp-contract=off -fno-fast-math -frounding-math -pthread".split()
DIGEST = {
    "canonical.py": "1fecc0d114d2d62464f3dcb0887d3f4fa5357745f690540b01c95519e333790e",
    "inner.cpp": "84b4b8e9b885ce7535dc1abf52a690932166e75a3b91bf449d1bb8bad981e9f7",
    "exterior.cpp": "de59b7824b69196e4478ea60383d4423e6015e9e84fab6445030a0e0c044361d",
}


def source(name):
    raw = (HERE / ("verify_ads_" + name)).read_text()
    assert sha256(raw.encode()).hexdigest() == DIGEST[name]
    return raw


def change(s, old, new, count=1):
    assert s.count(old) == count, old
    return s.replace(old, new)


def canonical():
    s = source("canonical.py")
    s = change(
        s,
        "parts(0,'0.001',4),parts('-.01','.002',8),parts('-.055','.055',16)",
        "parts(0,'0.00391',8),parts('-.0391','.00782',16),parts('-.045','.045',16)",
    )
    return change(s, "within('.799','.802')", "within('.799','.803')")


def inner():
    s = source("inner.cpp")
    s = change(s, "wt(.125)", "wt(.03125)", 2)
    s = change(s, "grow(0x1p-70, .125)", "grow(0x1p-70, .03125)", 2)
    s = change(s, "lev >= 32", "lev >= 38")
    s = change(s, "11. / 128, 11. / 128", "16. / 128, 16. / 128")
    s = change(s, "i < 11; i++", "i < 16; i++")
    s = change(
        s, ".975 - up(2 * r / 15)), s1 = 1.025", ".935 - up(2 * r / 15)), s1 = 1.065"
    )
    s = change(
        s,
        "      y.y = clamp(y.y, .99999 * a * l, up(d * r));",
        """      double lower = min(l*std::sqrt(.935 - 2*l/15), r*std::sqrt(.935 - 2*r/15));
      double crit = max(l, min(r, 5*1.065));
      double upper = crit*std::sqrt(1.065 - 2*crit/15);
      y.y = clamp(y.y, .99999999*lower-tiny, 1.00000001*upper+tiny);""",
    )
    end = "      a.check();\n      return a;"
    return change(
        s,
        end,
        """      // Scalar comparison with the previous cut.
      if (c.k.x == 1. && c.k.r == 0. && (c.d * c.B + t).lo() >= 1. && w.x.lo() > -6.) {
        const double low = max(0., -w.x.hi()), high = max(0., -w.x.lo());
        auto rate = [](double b, double x) {
          return std::sqrt(b - 2 * x / 15);
        };
        double lo = low * (1 - h*(rate(1.065, low * (1 - 1.05*h)) + .0061));
        double k = rate(.935, high) - .0061;
        double hi = high * (1 - h*k + .5*h*h*k*k);
        a.x = clamp(a.x, -wide(hi), .0 - .99999999 * lo + tiny);
      }
"""
        + end,
    )


def exterior():
    s = source("exterior.cpp")
    for old, new, count in [
        (".004 || z.hi() < -.004", ".016 || z.hi() < -.016", 1),
        ("A.mag() < .02", "A.mag() < .06", 1),
        ("H.mag() < .03", "H.mag() < .1", 1),
        (".00872", ".03906", 1),
        (".00888", ".02734", 1),
        (".00774", ".0378", 2),
        (".0075", ".025", 2),
        (".00019", ".0021", 1),
        (".000241", ".00260", 1),
        ("cells > 2000000", "cells > 30000000", 1),
        ("14641. / 33554432", "1. / 512", 2),
    ]:
        s = change(s, old, new, count)
    return s


def exp_lower(t):
    return sum(t**j / factorial(j) for j in range(25))


def bounds():
    d, z, e = Q(1, 16), Q(1, 256), Q(".045")
    # Common potential and axis bounds.
    assert Q(".55") * z * 10 < Q(".031")
    assert (Q(".55") * z * 10) ** 2 < 4 * Q(".005") * Q(".05")
    assert Q(".55") * z * 10 + Q(".52") * e < Q(".046")
    assert (Q("1.1") * z * 10 + Q("1.4") * e + Q(".75") * Q(".87") * e) / 2 < Q(".07")
    assert (Q("1.04") * (47 + Q("36.75") / d) + 20) * z * z / Q("8.65") < e * e
    assert (2 * Q("4.084") * 10 * Q("8.042") + 20) * z * z / Q("8.65") < e * e
    assert (
        exp_lower(Q(".25")) + Q(2, factorial(25)) + 1 / exp_lower(Q(".25"))
    ) / 2 < Q("1.04")
    for t, c in (("1", "1.32"), (".25", "4.084"), (".125", "8.042")):
        assert exp_lower(2 * Q(t)) > (Q(c) + 1) / (Q(c) - 1)
    assert Q("5.91") * z * Q("1.005") < Q(".024")
    assert Q(".75") * z * Q("1.32") * Q("1.47") < Q(".006")
    # The comparison envelope at t >= 1.
    assert Q("1.46") * Q("1.005") < Q("1.47")
    assert 1 / (1 - Q(".75") * z * Q("1.46")) < Q("1.005")
    assert Q("1.033") ** 2 > Q("1.065")
    assert (2 * Q("1.32") * Q("1.033") + 2 * Q("1.005")) / Q("8.65") < Q(".55")
    assert Q(".55") * Q("6.1") < Q("1.84") ** 2
    # Upper barrier and reverse integration.
    A, R = Q("1.105"), Q("3.5")
    assert (6 + 2 / R) * (1 - 1 / exp_lower(R / 2)) / R - 1 / R > 1
    assert Q(".148") * d * (2 * Q(".027") + Q("2.8")) < Q(".027")
    assert (5 * A) ** 2 * A / 3 < Q("3.354") ** 2
    assert Q("1.052") ** 2 > A
    assert 1 / (1 - Q(".75") * z * (12 * R + 2) / Q("8.65")) < Q("1.016")
    assert (2 * R * Q("1.052") + 2 * Q("1.016")) / Q("8.65") < Q("1.09")
    assert (2 * R * Q("3.354") + Q("2.8")) / Q("8.6") < Q("1.76") ** 2
    for cutoff, M, E, f, fp, L, target in [
        ("6.1", "1.005", "1.84", ".55", "1.1", "1.32", ".04"),
        ("8.29", "1.016", "1.76", "1.09", "1.052", "3.5", ".10"),
    ]:
        C, M, E, f, fp, L = map(Q, (cutoff, M, E, f, fp, L))
        assert Q(".00075") * C + z * (
            Q(".04") * C**2
            + Q(".14") * M * M * C * E
            + Q("2.9") * f * E
            + Q(".75") * L * (L + fp) * f
        ) < Q(target)
    assert (2 * Q("1.7") * d * Q("5.4") + Q("2.8") * z) / Q("8.6") < Q(".368") ** 2
    assert Q("2.9") * Q(".368") / Q("8.6") < Q(".125")
    assert exp_lower(2 * Q(".294")) > (R + 1) / (R - 1)
    assert exp_lower(Q(".129") / d) > Q("1.7") / (R * d)
    assert R**2 / (R**2 - 1) < Q("1.09")
    assert Q("1.09") * (Q(".25") * Q(".129") + Q(".088") * Q("1.7") ** 2) < Q(".313")
    assert Q("1.36") * Q(".294") + Q("2.8") * d * (
        Q(".125") * Q(".294") + Q("1.09") * Q(".088") * Q("1.7")
    ) < Q(".435")
    assert exp_lower(Q(".313")) + Q(2, factorial(25)) < Q("1.368")
    assert (Q("3.354") + Q(".435")) * Q("1.368") < Q("5.2")
    assert Q("5.2") + Q(".148") * (2 * Q("1.7") * Q("5.2") + Q("2.8") * d) < Q("7.9")
    assert Q("7.86") ** 2 * (A - 2 * Q("7.86") / 15) < Q("1.88") ** 2
    assert (Q("1.88") + Q(".435")) * Q("1.368") < Q("3.2")
    assert Q(".294") + Q(".296") * Q("1.09") * Q(".129") < Q(".336")
    assert Q(".42") * d * Q(".294") < Q(".0078")
    assert Q("7.87") + Q(".336") * Q("5.2") + Q(".0078") < Q("9.63")
    assert Q("8.30") + Q(".336") * Q("3.2") + Q(".0078") < Q("9.63")
    # Short scalar transfer.
    assert Q("9.63") * z < Q(".0378")
    assert 1 / (1 - Q(".303") * Q(".025") - Q(".141") * Q(".0378")) < Q("1.014")
    assert Q("1.014") * d**3 * Q("7.9") < Q(".0021")
    assert (Q("1.014") * z) ** 2 * (2 * Q("1.7") * Q("7.9") / d + Q("2.8")) / 3 < Q(
        ".048"
    ) ** 2
    assert Q("1.7") / Q("1.014") - Q(".303") * Q(".048") > Q("1.66")
    assert 1 - 2 * Q("1.66") * Q(".396") + 2 * Q(".396") ** 2 < 0
    assert Q(".396") ** 2 / (1 - 2 * Q(".396") ** 2) < Q(".23")
    assert 2 * Q("1.014") * d**3 * Q("5.2") < Q(".00260")
    assert Q(".03906") < 10 * z and Q(".02734") < Q(7, 4) * Q(1, 64)
    m = (1 + z) / 3
    K = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    assert K > Q(".043")
    m0 = (1 + Q(121, 4096) ** 2) / 3
    K0 = 8 * m0**3 * (1 - m0) ** 2 * (1 - 2 * m0)
    assert Q(32, 729) - K > 20 * (Q(32, 729) - K0)

    def level(n):
        u = (1 - Q(10, 3 * (n + 3) * (n + 4) - 8)) / 3
        return 8 * u**3 * (1 - u) ** 2 * (1 - 2 * u)

    assert level(25) < K < level(26)
    print(f"PASS comparison bounds and K25 < {K} < K26", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    bounds()
    with TemporaryDirectory(prefix="stable-corridor-") as td:
        tmp = Path(td)
        script = tmp / "potential.py"
        script.write_text(canonical())
        run([sys.executable, "-B", str(script)], check=True)
        for name, program, args in (
            ("exterior", exterior(), []),
            ("inner", inner(), ["6"]),
        ):
            out = tmp / name
            src = tmp / (name + ".cpp")
            src.write_text(program)
            run([*FLAGS, str(src), "-o", str(out)], check=True)
            run([str(out), *args], check=True)


if __name__ == "__main__":
    main()
