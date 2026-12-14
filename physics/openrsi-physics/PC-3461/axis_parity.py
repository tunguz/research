"""A lower bound for the A–C graph, by the finite test in AXIS_PARITY.md."""

from fractions import Fraction as Q

from shot_examples import A, check_germ, ctx, rat, shoot


def check_boundary():
    """Test the limiting jet at D = 0. Only strict finite tests are used."""
    ctx.prec = 190
    check_germ()
    g = rat(".36")
    lo, hi = Q("1.299"), Q("1.301")
    cells = 500
    h = (hi - lo) / (2 * cells)
    counts = []
    for i in range(cells):
        L = rat(lo + (2 * i + 1) * h) + A(0, rat(h).upper())
        p = g * L
        a0 = p - 2 * g * (1 - g)
        amp = -2 * (1 - g) * (p - g)
        assert p > g and -1 < amp < 0
        steps, (_, _, r, u, v) = shoot(g, amp, low_axis=a0)
        assert r < -6 and v > 10 and 40 * u - 5 * r * v > 300
        counts.append(steps)
    print(f"PASS g=9/25, D=0, {lo} <= p/g <= {hi}")
    print(f"{cells} cells, {min(counts)} to {max(counts)} steps per cell")
    print("At each cut r < -6, v > 10, 40u - 5rv > 300, no previous v-zero")


if __name__ == "__main__":
    check_boundary()
