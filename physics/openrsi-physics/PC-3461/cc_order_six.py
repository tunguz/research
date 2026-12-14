"""Audit the corrected Prüfer angle and strict replay of CC_ORDER_SIX.md."""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re

import sympy as sp

from cc_minimum import audit as audit_minimum
from cc_minimum import check_parameters, comparison, identities, maximum_principle

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def corrected_phase():
    R, p, h, u, H, a, w = sp.symbols("R p h u H a w")
    z = (p * p + p * H + H * H) / 3
    Rt = (1 - a) / 4 - R**2 + R * p - z / 2
    # Complete the square for the no-p box.
    assert sp.expand(
        Rt + (p - 3 * R + H / 2) ** 2 / 6
        - ((1 - a) / 4 + R**2 / 2 - R * H / 2 - H**2 / 8)
    ) == 0
    V = 1 + a - R**2 / 4
    omega2 = V + Rt / 2
    # u = h_t. The classical angle has derivative phi_t.
    phi_t = w * (u**2 + omega2 * h**2) / (u**2 + w**2 * h**2)
    assert sp.cancel(
        (phi_t - Rt / (2 * w)) * (u**2 + w**2 * h**2)
        - ((w - Rt / (2 * w)) * u**2 + V * w * h**2)
    ) == 0


def rates():
    a = H = F(1, 128)
    w, e, q = F(24, 25), F(1, 500), F(1, 4)
    assert F(1, 256) + q * (1 + a) * H < a
    assert F(1, 256) + q * (a + F(3, 4) * H) < H
    # A,B delimit the wider starting box and C,D the propagated one.
    for A, B, C, D, P, score, start, end, pmax in [
        ("-.52", "-.493", "-.54", "-.489", ".0251", 95, -.5199, -.4931, .025),
        ("-.53", "-.47", "-.58", "-.45", ".1001", 93, -.5299, -.4701, .1),
        ("-.52", "-.42", "-.60", "-.39", ".25", 90, -.5199, -.4201, .25),
        ("-.50", "-.32", "-.70", "-.27", ".625", 86, -.5, -.3201, .625),
        ("-.45", "-.10", "-.75", "-.03", None, 82, -.4499, -.1001, None),
    ]:
        A, B, C, D = map(F, (A, B, C, D))
        assert -F(3, 4) <= C < A <= F(start) < F(end) <= B < D < 0
        assert -e * D - (e**2 + e * H + H**2) / 3 > 0
        if P:
            P = F(P)
            assert 0 < F(pmax) <= P and e < P
            lo = q - C**2 + C * P - a / 4 - (P**2 + P * H + H**2) / 6
        else:
            lo = -F(1, 2) - C**2
        hi = q - D**2 - C * e + a / 4
        assert A + q * min(lo, 0) > C
        assert B + q * max(hi, 0) < D
        assert min(w - hi / (2 * w), (1 - a - C**2 / 4) / w) > F(score, 100)
    assert -F(".37") <= F(-.3699) < F(.1999) <= F(".20")
    r = F(".60")
    assert -F(".37") - q * (F(1, 2) + r**2) > -r
    hi = (1 + a) / 4 + r**2 / 2 + r * H / 2
    assert F(".20") + q * hi < F(".45")
    assert min(w - hi / (2 * w), (1 - a - r**2 / 4) / w) > F(73, 100)
    assert F(-.61999) > -F(".621")
    assert F(7740, 400) - F(".821") / (2 * w) > 6 * F(22, 7)


def audit(root):
    audit_minimum(root)
    note = (root / "CC_ORDER_SIX.md").read_text()
    sources = re.findall(r"^([0-9a-f]{64})  (\w+\.cpp)$", note, re.M)
    assert len(sources) == 3
    for digest, name in sources:
        assert sha256((root / name).read_bytes()).hexdigest() == digest, name
    core = (root / "cc_order_six.cpp").read_bytes().split(b"int mainTest(")[0]
    assert sha256(core).hexdigest() == "5cdaea954404ca9a7e35804edf4c1ef442d62507fe5b73d752b73eded9c994c8"
    entries = {}
    for row in (root / "cc_order_six_replay.txt").read_text().splitlines():
        result, *rest = row.split()
        assert result == "PASS", row
        pair, i, calls, propagated, stops, steps = map(int, rest)
        assert (pair, i) not in entries
        assert calls >= propagated > 0 and steps >= stops >= 0
        entries[pair, i] = (calls, propagated, stops, steps)
    indices = (set(range(224, 256)) - {236}) | set(range(944, 948))
    assert entries.keys() == {(5, i) for i in indices}
    intervals = sorted((F(i, d), F(i + 1, d)) for i in indices for d in [2048 if i >= 944 else 512])
    assert intervals[0][0] == F(7, 16) and intervals[-1][1] == F(1, 2)
    assert all(end == start for (_, end), (start, _) in zip(intervals, intervals[1:]))
    totals = tuple(map(sum, zip(*entries.values())))
    expected = (831848, 415637, 21, 326223649)
    assert totals == expected
    print("PASS pair 5, 35 sectors, boxes / propagated / Sturm / steps", *totals)


if __name__ == "__main__":
    identities()
    comparison()
    maximum_principle()
    check_parameters()
    corrected_phase()
    rates()
    print("PASS terminal primitive, shear, corrected Prüfer angle and six phase rates.")
    audit(Path(__file__).resolve().parent)
