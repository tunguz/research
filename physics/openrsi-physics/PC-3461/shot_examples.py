"""Certified shots in SHOT_EXAMPLES.md using python-flint 0.6 ball arithmetic."""

from angular_orders import seed
from flint import arb as A, arb_poly as P, ctx
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use assertions.")


def check_germ():
    """Contraction margins for the divided regular germ in SHOT_EXAMPLES.md."""
    R = Q(1, 256)
    B = 1 / (1 - 16 * R)
    weights = (1, 1, 2, 10)
    bounds = (1, 10, 42, 20 + 240 * R)
    lipschitz = (1, 16, 76, 20 + 420 * R)
    for size, m, l, base, scale in zip(
        weights, bounds, lipschitz, (Q(1, 2), Q(1, 10), 1, 0), (R, R, R, Q(1, 3))
    ):
        assert base + scale * B * m < size
        assert scale * (B * l + 12 * R * B**2 * m) < Q(9, 10) * size
    print("PASS divided germ radius 1/256, contraction < 9/10")


def rat(q):
    q = Q(q)
    return A(q.numerator) / q.denominator


def conv(a, b, i):
    return sum((a[k] * b[i - k] for k in range(i + 1)), A(0))


def germ(g, amp, a0, N=62):
    G, a, d, e, C = [g], [a0], [A(1)], [-A(10) / 3], [6 * g - 2]
    for i in range(N):

        def op(y):
            return sum((2 * (i - j) * C[j] * y[i - j] for j in range(i)), A(0))

        G.append((a[i] + op(G)) / (i + 1))
        a.append((amp * d[i] + conv(C, a, i) + op(a)) / (i + 1))
        d.append((2 * conv(C, d, i) + conv(G, e, i) + op(d)) / (i + 1))
        e.append((-10 * d[-1] + 3 * conv(C, e, i) + op(e)) / (i + 4))
        C.append(6 * G[-1])
    er = A(0, (A(1) / 4 ** (N + 1) * 4 / 3).upper())
    g1, a1, d1, e1 = [
        P(w)(A(1) / 1024) + er * c for w, c in zip([G, a, d, e], [1, 1, 2, 10])
    ]
    return [g1, a1 / 32, A(32), d1 / 1024, -e1 / 32768]


def advance(z, amp, h, n):
    G, A1, r, u, v = ([x] for x in z)
    for i in range(n):
        m = h / (i + 1)
        G.append(A1[i] * m)
        A1.append((conv(A1, r, i) / 2 + amp * u[i]) * m)
        r.append((6 * G[i] - (2 if i == 0 else 0) - conv(r, r, i) / 2) * m)
        u.append((conv(r, u, i) - conv(G, v, i)) * m)
        v.append((10 * u[i] - 3 * conv(r, v, i) / 2) * m)
    p = [P(w) for w in [G, A1, r, u, v]]
    G, A1, r, u, v = p
    high = [
        A1,
        r * A1 * 0.5 + u * amp,
        G * 6 - 2 - r * r * 0.5,
        r * u - G * v,
        u * 10 - 1.5 * r * v,
    ]
    defect = max(
        sum((abs(c).upper() for c in list(pol)[n:]), A(0)).upper() for pol in high
    )
    tube = A("1e-12")
    bg, ba, br, bu, bv = [sum((abs(c).upper() for c in pol), A(0)) + tube for pol in p]
    L = max(
        x.upper()
        for x in (
            A(1),
            (br + ba) / 2 + abs(amp).upper(),
            6 + br,
            bu + br + bv + bg,
            10 + 3 * (br + bv) / 2,
        )
    )
    er = (h * L).exp() * h * defect / (n + 1)
    if not er < tube:
        raise ValueError(float(er))
    err = A(0, er.upper())

    def at(t):
        return [w(t) + err for w in p]

    return at


def check_cut(state, amp):
    # Invert the regular germ by enclosure, starting from the proved box.
    g0, a0, d0 = state[0], -32 * state[1], 1024 * amp * state[3]
    assert abs(g0) < 1.25 and abs(a0) < 7 and abs(d0) < 64, (g0, a0, d0)
    G, a, d, h = [A(0, m) for m in (2, 10, 80, 4)]
    span = A(A(1) / 2048, A(1) / 2048)
    for _ in range(7):
        C = 6 * G - 2
        inv = 1 / (1 - 2 * C * span)
        slope = -((5 * h + 20) * C + G * h * h) * inv / 4
        G, a, d, h = (
            g0 - span * a * inv,
            a0 - span * (C * a + d) * inv,
            d0 - span * (2 * C + G * h) * d * inv,
            -A(10) / 3 + span * slope,
        )
    p = a + 2 * G * (1 - G)
    D = d + 2 * (1 - G) * (p - G)
    assert 0 < G < 1 and p > 0 and D > 0 and abs(a) < 6 and abs(d) < 50, (G, p, D, a, d)
    return state[4] - state[3] * (-A(10) / 3 + slope / 1024) / 32


def shoot(g, amp, n=36, *, low_axis=None):
    assert 0 < g < 0.5 and abs(amp) < 1
    a0 = A(0) if low_axis is None else low_axis
    assert abs(a0) < rat(".1")
    z = germ(g, amp, a0)
    assert z[3] > 0
    half = A(1) / 2
    count = 0
    for i in range(1200):
        # Time selection is heuristic. All inequalities use the actual ball step.
        h = (
            rat(Q(1, 12))
            if abs(float(z[2])) < 4
            else rat(Q(1, 4 * int(abs(float(z[2])) + 1)))
        )
        while True:
            try:
                at = advance(z, amp, h, n)
                break
            except ValueError:
                h /= 2
                assert h > 0.000001
        left = z
        z = at(1)
        box = at(A(half, half))
        assert box[0] > 0 and box[0] < 1, (i, box)
        if low_axis is not None:
            # NODAL_DOMAINS.md (4)-(5) before the first zero of v.
            assert box[4] > 0, (i, box)
            G, _, r, u, v = z
            if r < 0 and r * r > 32 and r * r > 60 * G and 40 * u - 5 * r * v > 0:
                return i + 1, z
            continue
        last = z[2] < -32
        if last:
            assert left[2] > -32 and box[2] < -15
            # Interval Newton at the unique transverse crossing.
            x = A(half, half)
            for _ in range(10):
                m = x.mid()
                assert 0 <= m <= 1
                b = at(x)
                x = x.intersection(
                    m - (at(m)[2] + 32) / (h * (6 * b[0] - 2 - b[2] ** 2 / 2))
                )
            z = at(x)
        else:
            assert z[2] > -32
        # Each zero of u has derivative -G v. The sign is fixed in a step
        # where u may vanish, so there cannot be two such zeros.
        assert 0 not in box[3] or 0 not in box[4], (i, box)
        assert 0 not in z[3], (i, z)
        count += int((z[3] > 0) != (left[3] > 0))
        if last:
            return check_cut(z, amp), count
    raise ArithmeticError("Step budget exhausted")


def check_low(width):
    g = rat(".35") + A(0, rat(width).upper())
    a0 = A(0, rat(width).upper())
    amp = -rat(".125")
    p = 2 * g * (1 - g) + a0
    K_aff = 4 * g * p * (1 - g) * (p - g)
    assert 3 * g > 1 and 0 < p and 0 < K_aff + 2 * g * p * amp < K_aff < rat(Q(32, 729))
    assert g**2 * p > rat(Q(4, 81)) and 6 * g + p / g < 4
    steps, (_, _, r, u, v) = shoot(g, amp, low_axis=a0)
    assert v > 10 and 40 * u - 5 * r * v > 280
    print(
        "PASS L0 radius",
        width,
        "steps",
        steps,
        "r",
        r.str(6),
        "v > 10, 40u-5rv > 280",
    )


def verify(order, fixed, center, radius, parts=1, *, vary_d=False):
    def pair(y):
        return (rat(fixed), y) if vary_d else (y, rat(fixed))

    g, amp = pair(rat(center) + A(0, rat(radius).upper()))
    p = 2 * g * (1 - g)
    K = 2 * g * p * (amp + 2 * (1 - g) * (p - g))
    assert 0 < K < rat(Q(32, 729))
    assert 0 not in amp and parts > 0
    step = Q(radius) / parts
    for i in range(parts):
        cell = rat(Q(center) - Q(radius) + (2 * i + 1) * step) + A(0, rat(step).upper())
        _, count = shoot(*pair(cell))
        assert count == order + 1, (order, count)
    left = shoot(*pair(rat(Q(center) - Q(radius))))[0]
    right = shoot(*pair(rat(Q(center) + Q(radius))))[0]
    assert (left > 0 and right < 0) or (left < 0 and right > 0), (left, right)
    gain = K / rat(seed(order))
    assert gain < 1
    print(
        order,
        "g" if vary_d else "d",
        fixed,
        center,
        radius,
        parts,
        "negative to positive" if left < 0 else "positive to negative",
        gain.str(8),
        flush=True,
    )


CASES = [
    (0, ".2", ".122333972971985673118589", "1e-13"),
    (0, "-.1", ".317325861353082139984936", "1e-13"),
    (1, ".06", ".212171257169804295383914", "1e-15"),
    (2, ".02", ".259012519515851098769810", "1e-16"),
    (3, ".001", ".301896354832027871247946", "2e-17", 16),
]
AXIS_CASES = [
    (0, ".35", "-.111509545632610604556465", "1e-11"),
    (1, ".35", "-.033815799968096748825674", "1e-12"),
    (2, ".35", "-.014379664598717351574146", "1e-14"),
    (1, ".4", "-.035617555932053559710528", "1e-12"),
    (2, ".4", "-.014377633844978807374568", "1e-14"),
]
if __name__ == "__main__":
    ctx.prec = 190
    check_germ()
    check_low("1e-7")
    print("n fixed value center-of-other radius parts residual-sign K/K_n")
    for row in CASES:
        verify(*row)
    for row in AXIS_CASES:
        verify(*row, vary_d=True)
