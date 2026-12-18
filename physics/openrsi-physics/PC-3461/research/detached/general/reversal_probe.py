"""Optional search for the witness in reversal.py. No interval claims.

Begin near the middle crossing with 15 digits in p. At each stage choose
a common mesh, then drop all ball radii to improve the trial parameter
by a secant iteration. The actual certificate uses none of this code.
"""

from reversal import B, ctx, chart, axis, ray, CENTRE
import sys


def trial(p, N, cut, steps=None):
    g, j = ray()
    amp = -10 * (p * j - 2 * (1 - g) * (p - g)) / 3
    (G, a, Q, R, W, Y), mesh, _ = propagate(g, p, amp, N, cut, steps)
    z = cap(G, a, Q, R, Y, amp, N)
    *F, e = axis(z, (Q / R**2).mid(), N // 2)
    return (R * W - Y * e / F[2]).mid(), mesh


def propagate(g, p, amp, N, cut, steps=None):
    state = (g, p - 2 * g * (1 - g), B(0), B(1), B(1), -B(3) / 10)
    mesh = []
    history = []
    for i in range(2000):
        G, a, Q, R, W, Y = state
        if steps is not None:
            if i == len(steps):
                break
            h = steps[i]
        else:
            if i and -R > cut * Q.sqrt():
                break
            h = (
                (B(".09") * min(Q.sqrt(), Q / (abs(R) + B(".0001")))).mid()
                if i
                else B(1) / 32
            )
        mesh.append(h)
        G, Q, W, Y = chart(state, amp, h, N, i == 0)
        state = tuple(
            x.mid()
            for x in (
                sum(G),
                sum(j * x for j, x in enumerate(G)) / h,
                sum(Q),
                sum(j * x for j, x in enumerate(Q)) / h,
                sum(W),
                sum(Y),
            )
        )
        history.append(state)
    else:
        raise ArithmeticError("No terminal cut")
    return state, mesh, history


def cap(G, a, Q, R, Y, amp, N):
    y, t = (G, R * a, R**2 * Y * amp), Q / R**2
    z = tuple(v.mid() for v in y)
    for i in range(N // 6):
        *F, e = axis(z, t.mid(), min(N // 2, 8 + 3 * i))
        z = tuple((a + b - c).mid() for a, b, c in zip(z, y, F))
    return z


def reverse():
    """Finite difference from the right using the exact primitive of P/G."""
    g, j = ray()
    p = B(CENTRE)
    K = 2 * g * j * p * p
    amp = -10 * (j * p - 2 * (1 - g) * (p - g)) / 3
    (G, a, Q, R, _, Y), _, _ = propagate(g, p, amp, 132, 300)
    gr, ar, dr = cap(G, a, Q, R, Y, amp, 132)
    pr = ar + 2 * gr * (1 - gr)
    print("Right initial data", float(gr), float(pr), float(-10 * dr / 3))
    eta = B("1e-42")
    paths = []
    mesh = None
    for t in (eta, -eta):
        u, v = gr * t.exp(), pr * (-2 * t).exp()
        e = -10 * (K / (2 * u * v) - 2 * (1 - u) * (v - u)) / 3
        _, mesh, history = propagate(u, v, e, 88, 10**10, mesh)
        paths.append(history)
    cut = 10**3
    for plus, minus in zip(*paths):
        G, a, Q, R = plus[:4]
        if -R < cut * Q.sqrt():
            continue

        def primitive(state):
            G, a, Q, R = state[:4]
            return Q * a / G - R / 3

        interior = (primitive(plus) - primitive(minus)) / (2 * eta)
        movement = (plus[2] - minus[2]) / (-2 * eta * R)
        ans = interior + p / g * movement
        print(
            "Cut",
            cut,
            "response",
            float(ans),
            "left warp discrepancy",
            float(abs(g - G)),
            flush=True,
        )
        cut *= 100
    assert abs(g - G) < B("1e-12") and -466300 < ans < -466000


if __name__ == "__main__":
    ctx.prec = 640
    if "--reverse" in sys.argv:
        reverse()
        raise SystemExit(0)
    p = B("0.253852380510828")
    for cut, delta, orders in [
        (40, "1e-16", [65, 65, 75]),
        (300, "1e-33", [100, 140, 160, 160]),
    ]:
        r0, steps = trial(p, orders[0], cut)
        p0, p = p, p + B(delta)
        for N in orders:
            r1, _ = trial(p, N, cut, steps)
            p0, p, r0 = p, (p - r1 * (p - p0) / (r1 - r0)).mid(), r1
            print("Trial p", p.str(104), flush=True)
