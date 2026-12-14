"""Evaluate the four regular shooting equations (12) of ADS_BIASED_WINGS.md.

This uses floating-point RK4 with step doubling for exploration only. It does
not certify enclosures, zeros or their absence. Inputs t, a, b are log K.
"""

import argparse
import json
from math import exp, isfinite, log


def homogeneous(t, upper):
    """Obtain the upper or lower homogeneous value U and its t derivative."""
    k = exp(t)
    if not 0 < k < 32 / 729:
        raise ValueError("K must be in the open AdS band")
    low, high = (1 / 3, 1 / 2) if upper else (0.0, 1 / 3)
    for _ in range(75):
        m = (low + high) / 2
        value = 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m)
        if (value > k) == upper:
            low = m
        else:
            high = m
    return log(2 * m**3 * (1 - m)), (1 - 2 * m) / (1 - 3 * m)


def potential(t, U, h):
    g = exp(U / 2 + h)
    left = exp(-U / 2 - 3 * h)
    right = exp(t - U / 2 + 3 * h)
    return (
        g,
        6 * g + left + right - 4,
        6 * g - 3 * left + 3 * right,
        6 * g + 9 * left + 9 * right,
    )


def seed(t, U, h, x):
    """Initial first-order series, through quadratic order for Q."""
    g, u, dh, dhh = potential(t, U, h)
    v, q2 = -dh / 6, 6 * g - 2
    du, dv, dq2 = dh, -dhh / 6, 6 * g
    u2 = -u * u / 4 - 3 * v * v
    du2 = -u * du / 2 - 6 * v * dv
    mixed = 6 * g - dh / 2
    v2 = (-(mixed * u + dhh * v) / 6 - q2 * v) / 2
    dv2 = (
        -((6 * g - dhh / 2) * u + mixed * du + (9 * dh - 48 * g) * v + dhh * dv) / 6
        - dq2 * v
        - q2 * dv
    ) / 2
    return (
        U + x * u,
        h + x * v,
        x + q2 * x * x / 2,
        1 + q2 * x,
        u + x * u2,
        v + x * v2,
        x * du,
        1 + x * dv,
        dq2 * x * x / 2,
        dq2 * x,
        du + x * du2,
        dv + x * dv2,
    )


def rhs(t, state):
    U, h, Q, Qx, u, v, dU, dh, dQ, dQx, du, dv = state
    if Q <= 0:
        raise ValueError("encountered Q <= 0 before the requested cut")
    g, _, D_h, D_hh = potential(t, U, h)
    v2 = (-D_h / 6 - Qx * v) / Q
    dD_h = (6 * g - D_h / 2) * dU + D_hh * dh
    dv2 = (-dD_h / 6 - dQx * v - Qx * dv - dQ * v2) / Q
    return (
        u,
        v,
        Qx,
        6 * g - 2,
        -u * u / 4 - 3 * v * v,
        v2,
        du,
        dv,
        dQx,
        6 * g * (dU / 2 + dh),
        -u * du / 2 - 6 * v * dv,
        dv2,
    )


def step(t, state, size):
    def shifted(direction, weight):
        return tuple(y + weight * k for y, k in zip(state, direction))

    k1 = rhs(t, state)
    k2 = rhs(t, shifted(k1, size / 2))
    k3 = rhs(t, shifted(k2, size / 2))
    k4 = rhs(t, shifted(k3, size))
    return tuple(
        y + size * (a + 2 * b + 2 * c + d) / 6
        for y, a, b, c, d in zip(state, k1, k2, k3, k4)
    )


def shoot(t, U, h, cut, tol=1e-11):
    if not (cut > 0 and 0 < tol < 1):
        raise ValueError("a positive cut and tolerance in (0,1) are required")
    x = min(1e-8, cut * 1e-4, tol**0.5 * 1e-2)
    state = seed(t, U, h, x)
    size = x
    for _ in range(100000):
        if x >= cut:
            rhs(t, state)
            return state
        size = min(size, cut - x)
        if size <= 0 or x + size == x:
            raise ValueError("step underflow near a singularity")
        try:
            coarse = step(t, state, size)
            fine = step(t, step(t, state, size / 2), size / 2)
            if fine[2] <= 0 or not all(map(isfinite, coarse + fine)):
                raise ValueError("invalid integration trial")
        except (OverflowError, ValueError):
            size /= 2
            continue
        error = max(abs(a - b) / (1 + abs(b)) for a, b in zip(coarse, fine)) / 15
        if error <= tol:
            state = tuple(b + (b - a) / 15 for a, b in zip(coarse, fine))
            x += size
        size *= min(2, max(0.2, 0.9 * (tol / max(error, 1e-300)) ** 0.2))
    raise ValueError("integration step limit reached")


def residuals(t, Ui, hi, cut, a, b, c=0, tol=1e-11):
    if not a < t < b < log(32 / 729):
        raise ValueError("require a < t < b < log(32/729)")
    upper, upper_t = homogeneous(t, True)
    lower, lower_t = homogeneous(t, False)
    state = shoot(t, Ui, hi, cut, tol)
    U, h, Q, Qx, u, v, dU, dh, dQ, dQx, _, dv = state
    derivatives = rhs(t, state)
    Qxx, v_x = derivatives[3], derivatives[5]
    d1 = v_x + v * Qx / (2 * Q)
    denominator = v**2 + d1**2
    if denominator == 0:
        raise ValueError("homogeneous or singular cut")
    T = (v * dh + d1 * (dv + v * dQ / (2 * Q))) / denominator
    N = dQx - Qxx * T
    A = upper_t + (upper - U) * (
        c + 1 / (t - a) - 1 / (b - t) - (upper_t - lower_t) / (upper - lower)
    )
    energy_error = Qx * u - Q * (u**2 / 4 + 3 * v**2) - potential(t, U, h)[1]
    return {
        "residuals": (u, dU, dQ - Qx * T, (2 - 3 * A) * N + 2 * T),
        "inside_U_bounds": lower < U < upper,
        "energy_error": energy_error,
        "T": T,
        "N": N,
        "Q": Q,
        "U": U,
    }


def self_test():
    # Compare to ordinary finite differences at two noncritical cuts.
    t = log(0.036864)
    up, _ = homogeneous(t, True)
    assert abs(up - log(2 * 0.4**3 * 0.6)) < 1e-12
    for Ui, hi, cut in [(-2.9, 0.67, 0.22), (-3.0, 0.2, 0.7)]:
        value = residuals(t, Ui, hi, cut, -4.0, -3.2)
        assert abs(value["energy_error"]) < 1e-8, value
        hstep = 1e-5
        base = shoot(t, Ui, hi, cut)
        plus = shoot(t, Ui, hi + hstep, cut)
        minus = shoot(t, Ui, hi - hstep, cut)
        for d, p, m in zip(base[6:], plus[:6], minus[:6]):
            fd = (p - m) / (2 * hstep)
            assert abs(fd - d) < 2e-7 * (1 + abs(fd)), (fd, d)
    print("Passed homogeneous, energy and six-component variational checks.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument(
        "--shot", type=float, nargs=6, metavar=("T", "UI", "HI", "X", "A", "B")
    )
    parser.add_argument("--bias", type=float, default=0.0)
    parser.add_argument("--tol", type=float, default=1e-11)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.shot:
        print(json.dumps(residuals(*args.shot, c=args.bias, tol=args.tol), indent=2))
    else:
        parser.print_help()
