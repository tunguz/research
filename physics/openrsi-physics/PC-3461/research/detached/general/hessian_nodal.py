"""Independent regular-volume Arb check of the order-four curvature candidate.

The certificate takes interval initial data from the stationary-point proof.
It counts G'' zeros on two adjacent volume intervals.
"""

import sys
from pathlib import Path
from types import SimpleNamespace

from flint import arb as B, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
previous_precision = ctx.prec
try:
    from verify_odd_peaks import chart, tails, zeros
finally:
    ctx.prec = previous_precision

DEGREE = 132


def march(g, p, K, a, length, step):
    """Inward regular germ at slope a, on a fixed [-1,1] volume interval."""
    assert 0 < g < 1 and p > 0 and K > 0 and a > 0
    slope = (p - 2 * g * (1 - g)) / a
    D = K / (2 * g * p)
    e = -10 * (D - 2 * (1 - g) * (p - g)) / (3 * a**3)
    assert abs(e) > 0
    state = [g, slope, B(0), a, B(1), -3 * a / 10]
    distance = B(0)
    count = 0
    accepted = 0
    for _ in range(1000):
        axis = distance == 0
        if step > length - distance:
            step = length - distance
        assert step > 0
        charts = chart(state, e, step, DEGREE, axis)
        try:
            error = tails(charts, e, step, DEGREE, axis)
            if not max(error) < B("1e-52"):
                step /= 2
                continue
        except (AssertionError, ArithmeticError):
            # The majorant did not close. Retry the identical initial enclosure.
            step /= 2
            continue
        # The public routine expects coefficient objects carrying the value in .v.
        count += zeros(
            [[SimpleNamespace(v=v) for v in row] for row in charts], error, axis
        )
        G, Q, W, Y = charts

        def derivative(poly):
            return sum(j * c for j, c in enumerate(poly)) / step

        values = sum(G), derivative(G), sum(Q), derivative(Q), sum(W), sum(Y)
        state = [v + B(0, r) for v, r in zip(values, error)]
        distance += step
        accepted += 1
        if distance == length:
            G, u, Q, R, w, y = state
            assert abs(y) > 0
            return count, e, accepted, (G, u, Q, R, e * w, e * y)
        step *= 2
    raise ArithmeticError("Excessive number of steps.")


def certify(logs, a_left, a_right):
    """Given [log g_L, log p_L, log g_R, log p_R, log K] and inward slopes,
    check G,Q positivity, left sign and order. Input slopes refer to [-1,1].
    The calling certificate must independently prove the match.
    """
    assert ctx.prec >= 320
    g, p, G, P, K = [B(x).exp() for x in logs]
    cut = B(1) / 512
    left, e_left, nleft, A = march(g, p, K, B(a_left), cut, B(2) ** -15)
    right, e_right, nright, Bstate = march(G, P, K, B(a_right), 2 - cut, B(2) ** -3)
    assert e_left < 0 < e_right
    assert (left, right) == (1, 4)
    # At the common cut G',Q',G'''/G have opposite signs in the inward gauges.
    assert all(x.overlaps(s * y) for x, y, s in zip(A, Bstate, [1, -1, 1, -1, -1, 1]))
    print(
        "Nodal PASS. Accepted steps",
        nleft,
        nright,
        "G'' zeros",
        left,
        right,
        "W zeros",
        left + right - 1,
        "left W",
        e_left.str(12),
        flush=True,
    )
    return left + right - 1


if __name__ == "__main__":
    # Standalone check of the order throughout a loose input box. The full
    # existence proof calls certify directly with the actual root enclosure.
    ctx.prec = 448
    data = (
        "-3.925567606363258796644921048628655",
        "-7.059414476826091157556131413898903",
        "-8.640522305563603768624932107985958",
        "-1.246874224713148543408204569530724",
        "-9.962208828438852890259915163366069",
    )
    certify(
        [B(z) + B(0, "1e-28") for z in data],
        B("0.000732689338271717016441") + B(0, "1e-19"),
        B("0.999068477176714199419746") + B(0, "1e-19"),
    )
