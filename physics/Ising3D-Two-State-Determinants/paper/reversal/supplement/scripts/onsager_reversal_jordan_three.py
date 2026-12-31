"""Check repeated eigenvalues modulo three with a graded Macaulay calculation."""

from flint import nmod_mpoly_ctx

from scripts.pressure import target

RING = nmod_mpoly_ctx.get(tuple("egdbuxzt"), 3)
E, G, D, B, U, X, Z, _ = RING.gens()
ORDERS = (4, 12, 8, 24, 10, 30, 14, 16, 20, 22, 26, 28, 32)


def reduced(walks, q):
    # The only right sides above degree 22 are zero by the scaling argument.
    if q not in (0, 1, 2):
        raise ValueError("unexpected secondary case")
    rows = {}
    z = target()
    ratios = {}
    for n in range(4, 23 if q else 33, 2):
        ratios[n] = z[n // 2 - 2] % 3 if q else 0
        p = RING.from_dict(
            {tuple(map(int, m)): int(v) % 3 for m, v in walks[n].to_dict().items() if int(v) % 3}
        )
        if n % 6 == 0:
            root = RING.from_dict(
                {tuple(int(j) // 3 for j in m): int(v) for m, v in p.to_dict().items()}
            )
            if root**3 != p:
                raise ArithmeticError(f"expected a cube at {n}")
            p = root
        rows[n] = p
    _, b, _, _, e, _, _, i = RING.gens()
    if rows[6] != i - b**2 - e or rows[18] != rows[6] ** 3:
        raise ArithmeticError("unexpected Frobenius equations")
    if q and (ratios[6] != 2 or ratios[18] != 2):
        raise ArithmeticError("unexpected pressure ratios")
    return rows, ratios


def jordan(rows, ratios, q):
    # x is the repeated root, u=a-x. Z has weight two and will be set to one.
    args = (
        U + X,
        B,
        2 * (U - X),
        D,
        E,
        G,
        2 * (U**2 - X**2) + U * X - D,
        B**2 + E - q * Z,
    )
    return {
        n: rows[n].compose(*args) - q * ratios[n] * Z ** (n // (6 if n % 6 == 0 else 2))
        for n in ORDERS
        if n <= (22 if q else 32)
    }


def write_poly(stream, weights, p, test=False):
    data = []
    degree = None
    for m, c in p.to_dict().items():
        if any(m[len(weights) :]) or any(j >= 64 for j in m):
            raise ArithmeticError("invalid support")
        d = sum(int(x) * w for x, w in zip(m, weights))
        if degree is not None and degree != d:
            raise ArithmeticError("expected a weighted homogeneous polynomial")
        degree = d
        data.append((sum(int(x) << (6 * j) for j, x in enumerate(m)), int(c)))
    if degree is None or degree <= 0 or degree >= 64:
        raise ArithmeticError("unexpected degree")
    print(-degree if test else degree, len(data), file=stream)
    for m, c in data:
        print(m, c, file=stream)


def secondary_chart(stream, walks, q):
    rows, ratios = reduced(walks, q)
    # Substitute u=M/x, b=B/x, e=E/x^2 and retain the constant in 1/x.
    # D still denotes d, so D-U is d-M after this substitution.
    weights = (2, 1, 1, 1, 1, 1) if q else (2, 1, 1, 1, 1)
    print(len(weights), *weights, file=stream)
    order = (4, 12, 8, 10, 14, 16, 20, 22) if q else (12, 8, 24, 10, 30, 14, 16, 20, 22, 26, 28, 32)
    system = jordan(rows, ratios, q)
    if not q:
        del system[4]
    assert tuple(system) == order
    for n, f in system.items():
        terms = {}
        for (e, g, d, b, m, x, z, unused), v in f.to_dict().items():
            excess = 2 * e + b + m - x
            if excess < 0 or unused:
                raise ArithmeticError("invalid degree at the secondary scale")
            if not excess:
                terms[tuple(map(int, (e, g, d, b, m, z, 0, 0)))] = int(v)
        write_poly(stream, weights, RING.from_dict(terms))
    # After extracting excess zero, the slot named X holds the new Z.
    tests = (X**27,) if q else (E**10, G**20, (D - U) ** 20)
    for p in tests:
        write_poly(stream, weights, p, test=True)
