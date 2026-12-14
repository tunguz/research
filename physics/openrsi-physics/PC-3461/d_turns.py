"""Exact algebra checks for D_TURNS.md and a summary check of the saved scan."""

from csv import DictReader
from math import isclose, isfinite
from pathlib import Path

from sympy import Poly, cancel, cos, diff, discriminant, exp, factor, log, sin, sqrt
from sympy import symbols


def zero(expr):
    assert factor(cancel(expr)) == 0, factor(cancel(expr))


def verify_affine():
    m, g, p, b, k = symbols("m g p b K", positive=True)
    angular = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
    lam = k / (2 * g * p) - 2 * (1 - g) * (p - g)
    zero(diff(lam, p) + k / (2 * g * p**2) + 2 * (1 - g))
    root = (g**3 + sqrt(g**6 + k * g**3 / (1 - g))) / 2
    relation = 4 * b * (1 - g) * (b - g**3) - k * g**3
    zero(relation.subs(b, root))
    zero((2 * g**4 * p * lam).subs(p, b / g**2) + relation)
    for G, P in [(m, 2 * m * (1 - m)), (1 - 2 * m, (1 - m) ** 2)]:
        zero(lam.subs({g: G, p: P, k: angular}))

    # d log g / d log B, differentiating the implicit equation B(g)=b.
    slope = -b * diff(relation, b) / (g * diff(relation, g))
    target = (2 * b - g**3) / (3 * b + g * (b - g**3) / (1 - g))
    zero((slope - target).subs(k, 4 * b * (1 - g) * (b - g**3) / g**3))
    # At fixed U on the regular plane, G=e^(U/2+h), P=e^(-2h).
    u, h = symbols("u h")
    potential = (6 * g + p / g + k / (g * p**2) - 4).subs(
        {g: exp(u / 2 + h), p: exp(-2 * h)}
    )

    # Formal h derivatives at A can use G_h=G, P_h=-2P.
    def at_a(expr):
        return expr.subs(
            {u: log(2 * m**3 * (1 - m)), h: -log(2 * m * (1 - m)) / 2, k: angular}
        )

    zero(at_a(potential))
    zero(at_a(diff(potential, h)))
    zero(at_a(diff(potential, h, 2)) - (36 - 48 * m))
    zero(at_a(diff(potential, u)) - 2 * (3 * m - 1))


def verify_turns():
    t, rho, d = symbols("t rho d")
    b = rho * sin(2 * t)
    # Leading derivative of E(t)^2 b(t), divided by 2 E(t)^2/(1+b).
    leading = (1 + b) * (diff(b, t) - 2 * d * b / (1 + b)) / 2
    zero(leading - rho * ((1 + b) * cos(2 * t) - d * sin(2 * t)))
    zero(leading - b * (cos(2 * t) / sin(2 * t) + rho * cos(2 * t) - d))
    # H_t and the log-gap identity from the periodic formula.
    h_t = 2 * d / (1 - b**2)
    log_gap_h = b - diff(b, t) / ((1 - b) * h_t)
    zero(leading + d * log_gap_h)
    u, h, a, slope, intercept = symbols("U h A slope intercept")
    c = (intercept + slope * u - h) / (a - u)
    zero(diff(c, u) + (slope + c) * diff(c, h))
    beta, v = symbols("beta v")
    graph = u - a + beta * (h - v) ** 2
    on_graph = {u: a - beta * (h - v) ** 2, intercept: v - slope * a}
    radial = diff(graph, u) + (slope + c) * diff(graph, h)
    zero(radial.subs(on_graph) + 1)


def verify_discriminants():
    c, u, y = symbols("c u y")

    def orders(phi):
        disc = discriminant(phi - y, u)
        return min(Poly(disc, y, c).monoms())

    # A repeated smooth graph, turns of increasing order, a doubled fold,
    # a reducible crossing with one repeated branch, and an isolated real zero.
    for e in range(1, 6):
        assert orders((u - c) ** e) == (e - 1, 0)
        assert orders(u**e - c) == (0, e - 1)
    assert orders((u**2 - c) ** 2) == (2, 2)
    assert orders((u - c) ** 2 * (u + c)) == (1, 3)
    assert orders(-(u**2 + c**2)) == (0, 2)


def audit_table():
    """Check the published totals only. No error estimates for the ODE solves."""
    with Path(__file__).with_name("d_turns_scan.txt").open() as data:
        rows = list(DictReader(data, delimiter=" "))
    assert len(rows) == len({r["m"] for r in rows}) == 27
    outside = skipped = 0
    for row in rows:
        assert all(isfinite(float(x)) for x in row.values())
        m = float(row["m"])
        assert isclose(float(row["K"]), 8*m**3*(1-m)**2*(1-2*m), rel_tol=1e-8)
        assert int(row["curves"]) == 338
        assert all(int(row[k]) == 0 for k in ("unresolved", "multiple", "disagree"))
        assert int(row["turns_minus"]) == (2 if m >= .47 else 0)
        assert int(row["turns_plus"]) == 0
        skipped += int(row["skipped_minus"]) + int(row["skipped_plus"])
        if 3*m - 1 > (81/1024)**2:
            outside += int(row["curves"])
    assert outside == 7774 and skipped == 2143
    assert min(float(r["min_score"]) for r in rows) == .0789069
    assert max(float(r["max_score_diff"]) for r in rows) < .000493
    assert max(float(r["max_relative_shift"]) for r in rows) < .0000144
    assert max(float(r["max_distance"]) for r in rows) < .0107
    print("Saved numerical table agrees with the report. No interval validation.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run the exact checks")
    verify_affine()
    verify_turns()
    verify_discriminants()
    print("D_TURNS: affine graph, pole derivatives, phase, and discriminants passed.")
    audit_table()
