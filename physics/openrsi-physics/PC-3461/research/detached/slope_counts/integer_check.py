"""Independent fixed-point check of the finite slope inequalities.

The triangular Taylor coefficient and tail computation is shared with verify.py.
The rectangle tests below have separate integer interval and derivative code.
"""

from fractions import Fraction as Q
from math import factorial, isqrt
import verify

r = verify.r
S = 10**40
N = r.D
if not __debug__:
    raise RuntimeError("Enable assertions")


class I:
    def __init__(self, a, b=None):
        self.a = a
        self.b = b if b is not None else a
        assert self.a <= self.b

    def __add__(self, x):
        if isinstance(x, int):
            x = I(S * x)
        return I(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return x + (-self)

    def __mul__(self, x):
        if isinstance(x, int):
            return I(self.a * x, self.b * x) if x >= 0 else -self * (-x)
        p = (self.a * x.a, self.a * x.b, self.b * x.a, self.b * x.b)
        return I(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def zero(self):
        return self.a <= 0 <= self.b


def enclose(q):
    return I(q * S // 1, -(-q * S // 1))


def root(x):
    a = isqrt(x * S * S // 1)
    return I(a, a + 1)


def transformed(pol):
    by_derivative = []
    for a, b in [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]:
        terms = []
        for n, row in enumerate(pol):
            for i, value in enumerate(row):
                j = n - i
                if i < a or j < b or value == 0:
                    continue
                c = Q(value) * Q(
                    factorial(i) * factorial(j), factorial(i - a) * factorial(j - b)
                )
                y = root(c * c * 3**i * 7**j)
                terms.append((i - a, j - b, y if c > 0 else -y))
        rho = Q(factorial(a) * factorial(b)) / verify.DS**a / verify.DZ**b
        by_derivative.append((terms, rho))
    return by_derivative


def powers(a, b):
    # Signed powers, with the exact minimum zero when appropriate.
    out = []
    for n in range(N + 1):
        p, q = a**n, b**n
        den = S**n
        lo = 0 if n and n % 2 == 0 and a <= 0 <= b else min(p, q)
        out.append(I(lo * S // den, -(-max(p, q) * S // den)))
    return out


def evaluate(p, U, V, err, size=6):
    result = []
    for terms, rho in p[:size]:
        upper = -(-rho * err * S // 1)
        v = I(-upper, upper)
        for a, b, c in terms:
            v += U[a] * V[b] * c
        result.append(v)
    return result


def bound(j, hi):
    # sqrt(3) tanh(j/2) via a rational exponential bound.
    e = sum(j**k / factorial(k) for k in range(16))
    if hi:
        e += 2 * j**16 / factorial(16)
    return root(3 * ((e - 1) / (e + 1)) ** 2)


def endpoints(a, b):
    return bound(Q(a, 10000), True), bound(Q(b, 10000), False)


def main():
    r.ray = verify.ray_with_mean
    fp, hp, terms = r.coeffs()
    ops = verify.operators()
    energy = r.energy()
    for a, b in verify.RECTANGLES:
        u = (Q(a, 1000) + verify.DS) / r.R
        v = (Q(b, 1000) + verify.DZ) / r.R
        assert u**2 + v**2 < 1
        rows = r.limits(terms, u, v)
        dx, dw = r.close(rows, ops, v)
        assert dx[0] * 10**9 < r.S
        assert r.series_tail(rows, dx, dw, v, energy) * 50000 < 1
    print("PASS uniform Taylor tail bounds 1/50000 and 1/10^9", flush=True)
    f, h = transformed(fp), transformed(hp)
    q = enclose(Q(9, 14))
    aff, ext = endpoints(5757, 5759), endpoints(6058, 6060)
    leaves = [0, 0]

    def accept(a, b, c, d, edge):
        U, V = powers(a, b), powers(c, d)
        val = evaluate(f, U, V, Q(1, 50000), 1 if edge else 6)
        edge_test = 25 * val[0] + 49
        if edge:
            return edge_test.b < 0
        _, fs, fz, fss, fsz, fzz = val
        h0, hs, hz, hss, hsz, hzz = evaluate(h, U, V, Q(1, 10**9))
        t = q * U[1]
        H = 1 - q * h0
        D = H + t * hs
        if min(H.a, D.a) <= S // 2:
            return False
        R = -t * hz
        # Multiply the second derivative inequality by D^3.
        upper = D * (D * D * (fzz + 10) + 2 * D * R * fsz + R * R * fss) - t * fs * (
            D * D * hzz + 2 * D * R * hsz + R * R * hss
        )
        if upper.b >= 0:
            return False
        if edge_test.zero():
            mag = I(0 if t.zero() else min(abs(t.a), abs(t.b)), max(abs(t.a), abs(t.b)))
            for check, (l, u) in ((c <= 0 <= d, aff), ((fz * D + fs * R).zero(), ext)):
                if check and not ((mag - H * l).a > 0 and (mag - H * u).b < 0):
                    return False
        return True

    def cover(a, b, c, d, edge, depth=0):
        if accept(a, b, c, d, edge):
            leaves[int(edge)] += 1
            return
        assert depth < 36
        if b - a >= d - c:
            m = (a + b) // 2
            cover(a, m, c, d, edge, depth + 1)
            cover(m, b, c, d, edge, depth + 1)
        else:
            m = (c + d) // 2
            cover(a, b, c, m, edge, depth + 1)
            cover(a, b, m, d, edge, depth + 1)

    # Reflect in the origin and sweep by |z|, opposite to the main check.
    prev = 0
    rect = [(a * S // 1000, b * S // 1000) for a, b in reversed(verify.RECTANGLES)]
    for k, (x, y) in enumerate(rect):
        nxt = rect[k + 1][0] if k + 1 < len(rect) else 0
        assert prev < y and 0 <= nxt < x
        cover(-x, x, prev, y, False)
        cover(x, x, prev, y, True)
        cover(-x, -x, prev, y, True)
        cover(nxt, x, y, y, True)
        cover(-x, -nxt, y, y, True)
        prev = y
    print(
        "PASS fixed-point check with",
        leaves[0],
        "interior and",
        leaves[1],
        "boundary leaves",
    )


if __name__ == "__main__":
    main()
