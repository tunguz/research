"""Validated real-axis transfer from an irregular end and a regular singular end."""

from math import comb
from flint import arb as R, arb_mat as M, ctx
from coeffs import data


def eye(n):
    return M([[int(i == j) for j in range(n)] for i in range(n)])


I = eye(20)


def block(A, ii, jj):
    return M([[A[i, j] for j in jj] for i in ii])


def stack(*args):
    return M(sum([A.tolist() for A in args], []))


def join(*args):
    return stack(*(a.transpose() for a in args)).transpose()


def norm(A):
    return max(sum(map(abs, row)).upper() for row in A.tolist())


def inflate(A, e):
    return A + M(A.nrows(), A.ncols(), [R(0, e.upper())] * (A.nrows() * A.ncols()))


def add(dest, i, j, v):
    dest[i, j] = dest[i, j] + v


def system(lam, inner):
    k = lam * (R(2793) / 16900).sqrt()
    beta = k * 685 / 2184
    B = [M(20, 20) for _ in range(18)]
    f = [R(0)] * 18
    TT = M(5, 10)
    for r, line in enumerate(data):
        for n, m, c, d in line:
            v = R(c) / d * lam**m
            if r > 200:
                add(TT, (r - 201) // 10, (r - 201) % 10, v)
            elif r == 0:
                if inner:
                    f[n - 2] += k * v
                    f[n - 1] += v
                    # y^2 d_y of extracted state (Q, y/(k+y) DQ)
                    for i in range(10):
                        for j in [i, 10 + i]:
                            add(B[n - 2], j, j, -k * k * v)
                            add(B[n - 1], j, j, -(beta + 1) * k * v)
                            add(B[n], j, j, -beta * v)
                        add(B[n - 2], i, 10 + i, k * k * v)
                        add(B[n - 1], i, 10 + i, 2 * k * v)
                        add(B[n], i, 10 + i, v)
                        add(B[n - 1], 10 + i, 10 + i, k * v)
                else:
                    f[17 - n] += v
                    for i in range(10):
                        for j in [i, 10 + i]:
                            add(B[17 - n], j, j, -2 * v)
                        add(B[17 - n], i, 10 + i, -v)
            else:
                i, j = divmod(r - 1, 20)
                if inner:
                    if j < 10:
                        add(B[n], 10 + i, j, v)
                    else:
                        assert n >= 2
                        add(B[n - 1], 10 + i, j, k * v)
                        add(B[n], 10 + i, j, v)
                else:
                    add(B[17 - n], 10 + i, j, -v)
    # scale local time, fibre, base covectors by constant factors
    w = [R(1), R(2), R(1) / 2, R(1) / 2] if inner else [R(1), R(1), R(1) / 2, R(1) / 2]
    weights = [w[i] * w[j] for i in range(4) for j in range(i, 4)] * 2
    S = M([[v * int(i == j) for j in range(20)] for i, v in enumerate(weights)])
    inv = S.inv()
    B = [inv * a * S / f[0] for a in B]
    f = [v / f[0] for v in f]
    return f, B, S, TT


def basis(TT):
    pivot = [0, 2, 5, 8, 9]
    free = [1, 3, 4, 6, 7]
    X = block(TT, range(5), pivot).solve(-block(TT, range(5), free))
    W = M(10, 5)
    for j in range(5):
        W[free[j], j] = 1
        for i in range(5):
            W[pivot[i], j] = X[i, j]
    return stack(W, -2 * W)


def convolution(A, c, i, lo=0):
    return sum(
        (A[j] * c[i - j] for j in range(max(lo, i - len(c) + 1), min(i + 1, len(A)))),
        M(20, c[0].ncols()),
    )


def weighted(A, v):
    return [a * v**j for j, a in enumerate(A)]


def sum_norm(A):
    return sum(map(norm, A)).upper()


def endpoint(lam, inner, degree, v, system_data, *, extra_bound=None):
    f, B, S, TT = system_data
    if not (v > 0 and all(d >= 0 for d in f)):
        raise ArithmeticError("positive endpoint denominator required")
    A = weighted(B, v)
    f = weighted(f, v)
    k = lam * (R(2793) / 16900).sqrt()
    if inner:
        L = B[0] / k + I
        Z = L * L * L * L
        P = Z * (I + L) / 2
        K = norm(P) + norm(Z - P)
        J = I - Z
        for j in range(4):
            K += norm(J)
            J = L * J
        W = (P - B[0]).inv() * (I - P)
        c = [block(P, range(20), [4, 5, 6, 8, 9])]
        for n in range(1, degree + 1):
            r = convolution(A, c, n, 1) - sum(
                (
                    c[n - 1 - j] * (v * f[j] * (n - 1 - j))
                    for j in range(min(n, len(f)))
                ),
                M(20, 5),
            )
            u = W * r
            c.append(u)
            r = convolution(A, c, n + 1, 1) - sum(
                (c[n - j] * (v * f[j] * (n - j)) for j in range(1, min(n + 1, len(f)))),
                M(20, 5),
            )
            c[-1] = u + P * r / (n * v)
    else:
        K = norm(I + B[0] / 2) + norm(B[0] / 2)
        c = [S.inv() * basis(TT)]
        for n in range(1, degree + 1):
            r = convolution(A, c, n, 1) - sum(
                (c[n - j] * (f[j] * (n - j)) for j in range(1, min(n + 1, len(f)))),
                M(20, 5),
            )
            c.append((I + B[0] / (n + 2)) * r / n)
    # coefficients through degree vanish identically
    residual = []
    for n in range(degree + 1, degree + 1 + len(A)):
        i = n - int(inner)
        residual.append(
            convolution(A, c, n)
            - sum(
                (
                    c[i - j] * (f[j] * (i - j) * (v if inner else 1))
                    for j in range(max(0, i - degree), min(i + 1, len(f)))
                ),
                M(20, 5),
            )
        )
    eta = sum_norm([a - B[0] * d for a, d in zip(A[1:], f[1:])])
    div = degree * (v if inner else 1) / K - eta
    if not div > 0:
        raise ValueError(("contraction", div, K, eta))
    rho = sum_norm(residual)
    err = rho / div
    if extra_bound is not None:
        # A separate certificate can ask for a wider starting box.
        widened = extra_bound(inner, degree, v, K, eta, rho)
        if not widened > err:
            raise ArithmeticError("Additional endpoint bound must widen the box")
        err = widened
    T = sum(c, M(20, 5))
    print(
        "endpoint",
        inner,
        degree,
        "K %.2f eta %.3g err %.3g rad %.3g"
        % (float(K), float(eta), float(err), radius(T)),
        flush=True,
    )
    return inflate(T, err)


def radius(A):
    return max(float(v.rad()) for v in A.entries())


def shift(p, x, h):
    return [
        sum((p[k] * comb(k, j) * x ** (k - j) for k in range(j, len(p))), p[0] * 0)
        * h**j
        for j in range(len(p))
    ]


def patch(x, h, inner, system_data, degree, details=False):
    f, B, S, TT = system_data
    g = shift([R(0)] * (1 + int(inner)) + f, x, h)
    A = [a * h / g[0] for a in shift(B, x, h)]
    g = [v / g[0] for v in g]
    m = sum_norm(A)
    if details:
        print(
            "patch",
            float(x),
            float(h / x),
            "m",
            float(m),
            "g",
            float(sum(g)),
            flush=True,
        )
    if not (x > 0 and h > 0 and all(q >= 0 for q in g)):
        raise ArithmeticError("positive transfer denominator required")
    # on [0,1] all denominator coefficients are nonnegative
    c = [I]
    for i in range(1, degree + 1):
        q = convolution(A, c, i - 1)
        for j in range(1, min(i, len(g))):
            q -= c[i - j] * (g[j] * (i - j))
        c.append(q / i)
    e = R(0)
    for i in range(degree + 1, degree + max(len(A) + 1, len(g))):
        q = convolution(A, c, i - 1)
        for j in range(i - degree, min(i, len(g))):
            q -= c[i - j] * (g[j] * (i - j))
        e += norm(q) / i
    T = sum(c, M(20, 20))
    # g >= 1. Gronwall with a coefficient bound and the integrated residual.
    err = e * m.exp()
    if details:
        print(
            "transfer err %.2g rad %.2g norm %.2g"
            % (float(err), radius(T), float(norm(T))),
            flush=True,
        )
    return inflate(T, err)


def transfer(lam, inner, verbose=False, *, extra_bound=None):
    sys = system(lam, inner)
    v = R("0.000008") if inner else R(1) / 16
    T = endpoint(lam, inner, 130 if inner else 116, v, sys, extra_bound=extra_bound)
    S = sys[2]
    x = v
    patches = []
    while True:
        frac = (
            (min(0.16, 6000 * float(x)) if x < R(".00008") else 0.23) if inner else 0.15
        )
        if float(x) * (1 + frac) >= 1:
            h = 1 - x
            end = True
        else:
            h = x * frac
            end = False
        A = patch(
            x,
            h,
            inner,
            sys,
            (215 if x < R(".0001") else 145) if inner else 100,
            verbose,
        )
        patches.append(A)
        if end:
            break
        x = x + h
    while len(patches) > 1:
        patches = [
            patches[i + 1] * patches[i] if i + 1 < len(patches) else patches[i]
            for i in range(0, len(patches), 2)
        ]
    W = S * patches[0] * T
    if inner:
        k = lam * (R(2793) / 16900).sqrt()
        W = stack(
            block(W, range(10), range(5)), block(W, range(10, 20), range(5)) * (1 + k)
        )
    print(
        "solution %s norm %.4g rad %.4g" % (inner, float(norm(W)), radius(W)),
        flush=True,
    )
    return W


def det(sigma, verbose=False):
    from junction import drop, terms

    lam = R(sigma) / (R(19) / 14).sqrt()
    X = transfer(lam, True, verbose)
    Y = transfer(lam, False, verbose)
    G = M(20, 5, [sum((R(c) / d * lam**i for i, c, d in line), R(0)) for line in terms])
    Z = join(X, Y, G)
    H = block(Z, [i for i in range(20) if i - 10 not in drop], range(15))
    d = H.det()
    print(sigma, d, flush=True)

    return d


if __name__ == "__main__":
    import sys

    ctx.prec = 448
    bounds = ["0.00282020163615369383", "0.00282020163615369385"]
    ds = [det(s, "--verbose" in sys.argv) for s in bounds]
    if not (ds[0] > 0 and ds[1] < 0):
        raise ArithmeticError("Inconclusive determinant signs")
    print("Opposite signs verified.")
