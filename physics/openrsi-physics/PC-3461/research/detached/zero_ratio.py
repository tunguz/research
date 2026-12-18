"""Order-zero slope counts at rational data. See zero_ratio.md."""

import argparse
from fractions import Fraction as Q

K0 = Q(3267, 117649)
MAX = Q(25, 7)


def sign_bounds(t, mu, depth):
    """Signs of lower and upper bounds for mu + 4 t R1, no rounding."""
    if not (0 <= t <= Q(9, 16) and mu <= 0 and depth >= 1):
        raise ValueError("Use 0 <= t <= 9/16, mu <= 0, depth >= 1.")
    a, b = t.numerator, t.denominator
    c, d = mu.numerator, mu.denominator

    def residual(x):
        y = 1
        for n in range(depth, 0, -1):
            x, y = (
                a * d * n * (n + 3) * (n + 6) * y,
                b * (2 * n + 7) * (d * n * (n + 7) - c) * y
                - a * d * (n + 1) * (n + 4) * (n + 7) * x,
            )
            if y <= 0 or x < 0 or x >= y:
                raise ArithmeticError("Continued fraction outside [0,1).")
        v = c * b * y + 4 * a * d * x
        return (v > 0) - (v < 0)

    return residual(0), residual(1)


def limit_signs(beta, depth=64):
    """A negative sign means beta is below the limiting affine ratio."""
    beta = Q(beta)
    if not 1 <= beta <= MAX:
        raise ValueError("Use 1 <= ratio <= 25/7.")
    t = (beta - 1) / (beta + 1)
    return sign_bounds(t, 10 * t - 6, depth)


def affine_bounds(beta, bits=64):
    """Bound K at the unique possible resonance, taking 0 if none exists."""
    beta = Q(beta)
    if not Q(1, MAX) <= beta <= MAX or bits < 2:
        raise ValueError("Use 7/25 <= ratio <= 25/7 and at least two bits.")
    beta = max(beta, 1 / beta)
    if beta == 1:
        return K0, K0
    t = (beta - 1) / (beta + 1)
    lo, hi = 10 * t - 6, Q(0)
    if sign_bounds(t, lo, bits)[0] > 0:
        return Q(0), Q(0)
    for _ in range(bits):
        mid = (lo + hi) / 2
        a, b = sign_bounds(t, mid, bits)
        if b < 0:
            lo = mid
        elif a > 0:
            hi = mid
        else:
            # Refine a second time. If still unresolved keep the prior bounds.
            a, b = sign_bounds(t, mid, 2 * bits)
            if b < 0:
                lo = mid
            elif a > 0:
                hi = mid
            else:
                break

    def level(mu):
        b = 10 / (28 + 3 * mu)
        m = (1 - b) / 3
        v = (b * t) ** 2
        return 8 * m * (1 - 2 * m) * (m * m - v) * ((1 - m) ** 2 - v)

    return level(lo), level(hi)


def count(K, beta, bits=64):
    """Return the ordered counts (positive, negative), or None if undecided."""
    K, beta = Q(K), Q(beta)
    if K <= 0 or beta <= 0:
        raise ValueError("Both inputs must be positive.")
    if K >= K0:
        return (0, 0)
    if beta == 1:
        return (1, 1)
    ratio = max(beta, 1 / beta)
    # On the upper three quarters r_* decreases strictly, with
    # exp(-r_*) > .24 at the lower edge. On the upper quarter r_* < .606.
    if (K >= K0 / 4 and ratio >= Q(25, 6)) or (K >= 3 * K0 / 4 and ratio >= 2):
        return (0, 0)
    if ratio > MAX:
        return None
    low, high = affine_bounds(beta, bits)
    if K < low:
        return (1, 1)
    # Use only the explicit bounds on the turning point. Equality to the
    # angular level here is safe since the slope bounds are strict.
    if not (
        K <= K0 / 4
        or (K <= K0 / 2 and ratio <= Q(5, 2))
        or (K <= 3 * K0 / 4 and ratio <= Q(7, 4))
    ):
        return None
    if K > high:
        return (0, 2) if beta > 1 else (2, 0)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("K", type=Q, help="positive rational angular constant")
    parser.add_argument("ratio", type=Q, help="positive inward slope ratio k_R/k_L")
    parser.add_argument(
        "--bits", type=int, default=64, help="bisection and truncation depth"
    )
    args = parser.parse_args()
    try:
        pair = count(args.K, args.ratio, args.bits)
    except ValueError as exc:
        parser.error(str(exc))
    if pair is None:
        print("Undecided by the explicit tests at this precision. See zero_ratio.md.")
    else:
        print(f"Order zero, ordered axes. {pair[0]} positive, {pair[1]} negative.")


if __name__ == "__main__":
    main()
