from time import monotonic

from flint import nmod_mpoly_ctx

r = nmod_mpoly_ctx.get(("e", "g", "y"), 3)
e, g, y = r.gens()
Z = r.constant(0)
I = r.constant(1)


def mul(a, b, upto=None):
    d = len(a) + len(b) - 1
    if upto is not None:
        d = min(d, upto + 1)
    return [
        sum(a[i] * b[t - i] for i in range(max(0, t + 1 - len(b)), min(t + 1, len(a))))
        for t in range(d)
    ]


def read(f, d):
    return r.from_dict(
        {(i, j, 0): int(v) for (i, j, k), v in f.to_dict().items() if k == d}
    )


# b=1, recover b powers by homogeneity in weights (1,2,2). The y exponent is offset by z degree.
V = [Z, y, (g + 2 * e) * y**2 - e * (y**3 + y)]
D = [I, Z, 2 * e * y**2 + e * (y**3 + y)]
v, d = mul(V, V), mul(D, D)
f = [a + b for a, b in zip(v, d)]
Y = mul(v, [b - a for a, b in zip(v, d)])
# Compute G by solving F G^2 = 1, not by Frobenius.
G = [I]
gg = [I]
for n in range(1, 271):
    h = sum((G[i] * G[n - i] for i in range(1, n)), Z)
    cur = h + sum(f[i] * gg[n - i] for i in range(1, min(4, n) + 1))
    G.append(cur)
    gg.append(h + 2 * cur)
S = [read(G[i], i) for i in range(10)]
assert S[9] == S[3] ** 3 + S[3] * S[2] ** 3
for N in (3, 9, 27, 81):
    st = monotonic()
    H = Y
    for j in range((N - 3) // 2):
        H = mul(H, f)
    L = read(H[N], N)
    K = read(H[2 * N], 2 * N)
    R = 2 * e**3 * (2 * e**2) ** ((N - 3) // 2)
    assert read(H[2 * N], 3 * N) == read(H[2 * N], N) == R
    m = {}
    for a in (1, 2, 5):
        t = 2 * a * N
        m[a] = read(
            sum(
                Y[i] * G[(t - i) // 3] ** 3
                for i in range(len(Y))
                if 0 <= i <= t and (t - i) % 3 == 0
            ),
            t,
        )
    assert m[1] == K
    A = m[2] - m[1] * S[2] ** N
    B = m[5] - m[1] * S[8] ** N - A * S[2] ** (3 * N)
    assert A == L * S[3] ** N + R * e**N
    assert B == L * S[3] ** (3 * N)
    assert A**3 - B * L**2 == (R * e**N) ** 3
    print(
        "N",
        N,
        "moment lengths",
        *[len(m[j].to_dict()) for j in (1, 2, 5)],
        "all identities exact",
        monotonic() - st,
        flush=True,
    )
