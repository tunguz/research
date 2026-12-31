"""Produce the seven weight-32 identities for direct convolution."""

from flint import nmod_mpoly_ctx

from scripts.onsager_reversal_jordan_three import write_poly
from scripts.pressure import Z30_MOD_3, target

SOURCE = nmod_mpoly_ctx.get(tuple("abrdeghi"), 3)
RING = nmod_mpoly_ctx.get(tuple("hgebadrz"), 3)
H, G, E, B, A, D, R, Z = RING.gens()
WEIGHTS = (2, 2, 2, 1, 1, 2, 1, 2)
CASES = (-8, 2, 4, 5, 7, 8, 0)
ORDERS = (4, 6, 12, 18, 8, 24, 10, 30, 14, 16, 20, 22, 26, 28)


def reduced(walks):
    """Take the integral divided difference before reducing and taking cube roots."""
    rows = {}
    for n in ORDERS:
        f = walks[n]
        if n == 18:
            diff = f - walks[6] ** 3
            f = diff // 3
            if f * 3 != diff:
                raise ArithmeticError("nonintegral divided difference")
        poly = SOURCE.from_dict(
            {tuple(map(int, m)): int(c) % 3 for m, c in f.to_dict().items() if int(c) % 3}
        )
        if n % 6 == 0:
            root = SOURCE.from_dict(
                {tuple(int(j) // 3 for j in m): int(c) for m, c in poly.to_dict().items()}
            )
            if root**3 != poly:
                raise ArithmeticError(f"row {n} is not a cube")
            poly = root
        rows[n] = poly
    if [len(rows[n].to_dict()) for n in (6, 12, 18, 24, 30)] != [3, 25, 95, 339, 943]:
        raise ArithmeticError("unexpected number of terms after taking cube roots")
    _, b, _, _, e, _, _, i = SOURCE.gens()
    if rows[6] != i - b**2 - e:
        raise ArithmeticError("unexpected sixth trace")
    return rows


def equations(rows, q):
    """Case zero uses the same left sides with vanishing right sides from order six."""
    if q not in CASES:
        raise ValueError("unknown residue case")
    values = {n: q * z for n, z in zip(range(4, 31, 2), [*target(), Z30_MOD_3], strict=True)}
    values[18], rem = divmod(values[18] - values[6] ** 3, 3)
    if rem:
        raise ArithmeticError("nonintegral divided target")
    args = (A, B, R, D, E, G, H, B**2 + E - q * Z)
    result = {}
    for n in ORDERS:
        power = n // (6 if n % 6 == 0 else 2)
        f = rows[n].compose(*args) - values[n] * Z**power
        if n == 6:
            if f:
                raise ArithmeticError("failed to eliminate i")
        else:
            result[n] = f
    return result


def write_case(stream, rows, q):
    polys = equations(rows, q)
    if q:
        weights, test = WEIGHTS, Z**16
    else:
        weights, test = WEIGHTS[:-1], polys.pop(4) ** 8
    assert tuple(polys) == ((4,) if q else ()) + (12, 18, 8, 24, 10, 30, 14, 16, 20, 22, 26, 28)
    print(len(weights), *weights, file=stream)
    for f in polys.values():
        write_poly(stream, weights, f)
    write_poly(stream, weights, test, test=True)
