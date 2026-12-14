"""Symbolic checks for INTERIOR_AFFINE.md, in the unit interval gauge."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def main():
    g, h, q, r, b, w = sp.symbols("G h Q R b w")
    derivatives = {
        g: h, q: r, r: 6 * g - 2,
        b: g * w, w: -(10 * b + 3 * r * w) / q,
    }

    def derivative(expr):
        return sp.cancel(sum(expr.diff(k) * v for k, v in derivatives.items()))

    def check(expr):
        residual = sp.factor(sp.cancel(expr))
        assert residual == 0, residual

    C = 4 * g**3 - 11 * g**2 + 6 * g + (3 - 2 * g) * h * r + 2 * h**2 * q
    check(derivative(C))
    check(q * derivative(derivative(w)) + 4 * r * derivative(w) + (28*g - 6) * w)
    H = q**2 * (g * b + q * h * w / 2)
    D4H = H
    for _ in range(4):
        D4H = derivative(D4H)
    check(D4H - 4 * C * b)

    F = q * h / g
    P = sp.cancel(g * (derivative(F) - 2 * g + 2))
    L = P / g
    T = 2 * q * h / P
    check(T - q * derivative(g * P) / (g * P))
    K = sp.factor((derivative(T) - 4 * g + 2) * g * P**2)
    check(derivative(K))

    A = sp.cancel(-q * derivative(derivative(H))
                  + (r + F) * derivative(H) + (4 - 6 * g) * H)
    check(A - q**2 * P * (4*b + T*w))
    B = sp.cancel((-q * derivative(derivative(A)) + (r + T - F) * derivative(A)
                   - (L + 6 * g) * A + 4 * L * H) / (6 * g))
    check(B - q**2 * K * b / (g**2 * P))
    y = derivative(sp.cancel(3 * B * g**2 * P / (2 * C * K * q**2))) / (6 * g)
    check(y - w / (4 * C))
    print("Affine Jacobi field, constant C, clamped lift, A, B and y verified.")


if __name__ == "__main__":
    main()
