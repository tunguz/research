"""Arb and Acb certificate of a strict reversal on an order-eight ray.

See reversal.md. Only the analytic estimates there are needed beyond
the finite tests below. Uses python-flint and repository Taylor helpers.
"""

from flint import acb as C, arb as B, ctx
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))

from nodal_shoot import _step
from verify_odd_peaks import chart, tails
from research.census_brackets import classify

CENTRE = (
    "0.25385238051082804820538374587347415534685611764847"
    "04228943808687606968166908214395369512939126055877"
)


def ray():
    return B(1) / 500, B(194672598) / 100000000


def crossings():
    g, j = ray()
    pts = [".253852370", ".253852375", ".253852420", ".253852650"]
    band = B("0.253852510", "0.000000141")
    assert 0 < g < 1 and band > 0 and 2 * g * j * band**2 < B(32) / 729
    assert 2 * (1 - g) * (band - g) - j * band > 0
    for val, side in zip(pts, ("low", "high", "low", "high")):
        p = B(val)
        assert band.contains(p)
        label, sgn, k = classify(g, p, 2 * g * j * p * p, 8, degree=75)
        assert sgn == 1 and label == side
        print("PASS", val, side, "steps", k, flush=True)


def complex_step(state, amp, h, degree, first):
    """Same Taylor estimates as _step, with complex magnitudes."""
    T = chart(state, amp, h, degree, first)
    err = tails(T, amp, h, degree, first)
    G, Q, W, Y = T
    end = (
        sum(G),
        sum(j * x for j, x in enumerate(G)) / h,
        sum(Q),
        sum(j * x for j, x in enumerate(Q)) / h,
        sum(W),
        sum(Y),
    )
    return tuple(a + C(B(0, b), B(0, b)) for a, b in zip(end, err))


def shoot(p, degree, steps=None):
    g, j = ray()
    amp = -10 * (p * j - 2 * (1 - g) * (p - g)) / 3
    state = (g, p - 2 * g * (1 - g), B(0), B(1), B(1), -B(3) / 10)
    complex_box = isinstance(p, C)
    if complex_box:
        state = tuple(C(a) for a in state)
    count = 0
    lengths = []
    for i in range(1000):
        G, a, Q, R, W, Y = state
        if steps is not None:
            if i == len(steps):
                break
            h = steps[i]
        else:
            if i and -R > 300 * Q.sqrt():
                break
            h = (
                (B(".09") * min(Q.sqrt(), Q / (abs(R) + B(".0001")))).mid()
                if i
                else B(1) / 32
            )
        assert h > 0
        lengths.append(h)
        if complex_box:
            state = complex_step(state, amp, h, degree, i == 0)
        else:
            state, nodes = _step(state, amp, h, degree, i == 0)
            count += nodes
    else:
        raise AssertionError("too many steps")
    y, t, H = (G, R * a, R**2 * Y * amp), Q / R**2, R * W / Y
    assert all(abs(x) < 1 for x in y)
    assert abs(t) < B(1) / 80000 and abs(H) < 4
    if not complex_box:
        assert count == 8 and R < 0 and Y > 0 and W > 0 and amp > 0
        assert B(".002") < -R < B(".003")
        assert B(".002") < G < B(".003") and B(".19") < R * a < B(".20")
        assert B(".16") < y[2] < B(".18") and t > 0
    return y, t, H, lengths


def axis(z, t, N):
    """Taylor polynomials of the forward right-axis germ, with e=d*h."""
    g, a, d = ([x] for x in z)
    e = [-10 * d[0] / 3]
    c = [6 * g[0] - 2]
    for i in range(N):

        def op(v, r):
            return sum(c[i - j] * (2 * j + r) * v[j] for j in range(i + 1))

        g.append((a[i] + op(g, 0)) / (i + 1))
        a.append((d[i] + op(a, 1)) / (i + 1))
        d.append((op(d, 2) + sum(g[i - j] * e[j] for j in range(i + 1))) / (i + 1))
        e.append((op(e, 3) - 10 * d[-1]) / (i + 4))
        c.append(6 * g[-1])

    def value(v):
        y = v[-1]
        for f in reversed(v[:-1]):
            y = f + t * y
        return y

    return [value(v) for v in (g, a, d, e)]


def residual(p, steps):
    y, t, H, _ = shoot(p, 150, steps)
    # Only used to find a trial axis triple. No accuracy assumption.
    z = tuple(v.mid() for v in y)
    for i in range(25):
        *F, e = axis(z, t.mid(), min(50, 8 + 3 * i))
        z = tuple((a + b - c).mid() for a, b, c in zip(z, y, F))
    assert all(abs(a) < 1 for a in z)
    # Bound all four forward series by 320 on the disk of radius 1/1024.
    ratio = (1024 * t).abs_upper()
    tail = 320 * ratio**51 / (1 - ratio)
    assert tail < B("1e-90")
    *F, e = [v + B(0, tail) for v in axis(z, t, 50)]
    assert F[2] > B("0.1") and all(abs(a - b) < B("1e-80") for a, b in zip(y, F))
    # Inverse germ contraction makes h Lipschitz with constant <4.
    return H - e / F[2] + B(0, "4e-80")


def strict():
    p = B(CENTRE)
    eps = B("1e-84")
    rad = B("1e-46")
    g, j = ray()
    K = 2 * g * j * (p + B(0, eps)) ** 2
    assert B(".00050179611761146059897") < K < B(".00050179611761146059898")
    assert len(CENTRE) == 102 and B(".253852375") < p - eps < p + eps < B(".253852420")
    y, t, _, steps = shoot(p + B(0, eps), 112)
    print("PASS common real mesh, 8 zeros,", len(steps), "steps", flush=True)
    shoot(C(p + B(0, rad), B(0, rad)), 108, steps)
    print(
        "PASS holomorphic extension, disk radius 1e-46, residual bounded by 8",
        flush=True,
    )
    lo, hi = residual(p - eps, steps), residual(p + eps, steps)
    for v in (lo, -hi):
        assert B("2.6422e-63") < v < B("2.6424e-63")
    # Cauchy on the disk of radius rad/2 bounds |E''| by 64/rad².
    # Compare every E' to the secant slope using the mean value theorem.
    slope = (hi - lo) / (2 * eps) + B(0, 128 * eps / rad**2)
    assert B("-2.643e21") < slope < B("-2.642e21")
    print("PASS residual signs +, - and derivative in (-2.643e21, -2.642e21)")
    # Integrate the exact linear transport of the terminal graph error.
    # On the short regular segment H=1-2Ct >= 1. See reversal.md.
    assert B(".003") + 10 / B(80000) < B(".004")
    assert B(".18") * (B(5) / 80000).exp() < B(".19")
    assert 6 + B(".004") * (4 + B(".19")) < 7
    d = y[2]
    response = 3 * (p + B(0, eps)) * d * t**3 * slope * B(0, 7 * t).exp()
    mode = -10 * d / 3 * B(0, 5 * t).exp()
    assert B("-.569") < mode < B("-.568")
    assert -466300 < response < -466000
    print("PASS unit right axis, W_R in (-.569,-.568), dot I_L in (-466300,-466000)")


if __name__ == "__main__":
    ctx.prec = 630
    crossings()
    strict()
