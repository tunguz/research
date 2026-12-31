"""Construct a direct integer certificate for the sharp spinor exclusion.

Use a homogenizing variable H of weight two. Reduction modulo the monic
form of S_6 - 11 H S_4 in the variable m reduces the linear problem from
10830 to 5390 columns. Modular pivots select a subsystem. After solving
over the rationals we recover the multiplier for the order-six equation
by polynomial division and verify the complete integer identity at H=1.

Invoke with --check to recompute without writing any data files.
"""
from argparse import ArgumentParser
from collections import defaultdict
from math import gcd

from spin_elim import ctx, fmpz_mat, fmpz, nmod_mat, pivots, s

DEGREE = 34
PRIME = 32003
ORDERS = (8, 10, 12, 14)


def add(e, v):
    return tuple(x + y for x, y in zip(e, v, strict=True))


def clean(poly):
    return {e: c for e, c in poly.items() if c}


def times(p, q):
    out = defaultdict(int)
    for v, a in p.items():
        for w, b in q.items():
            out[add(v, w)] += a * b
    return clean(out)


def div(p, g):
    """Exact integer division with remainder when each pivot divides."""
    leading = g[0, 6, 0, 0, 0]
    out = {}
    r = defaultdict(int, p)
    while r:
        k = max(v[1] for v in r)
        if k < 6:
            break
        data = [(v, c) for v, c in r.items() if v[1] == k]
        for (a, m, n, d, h), c in data:
            w = (a, m - 6, n, d, h)
            assert c % leading == 0
            out[w] = c // leading
            for e, x in g.items():
                r[add(e, w)] -= x * out[w]
        r = defaultdict(int, clean(r))
    return clean(out), dict(r)


def remainder(p, g):
    """Return denominator-cleared remainder of p and the denominator."""
    scale = 2**64
    out = div({e: c * scale for e, c in p.items()}, g)[1]
    h = gcd(scale, *out.values())
    return {e: c // h for e, c in out.items()}, scale // h


def basis(degree):
    return [e for e in s.monomials(degree, 5) if e[1] < 6]


def shifted(items, k, v):
    """Use the cached remainder of m^j E_k, then shift the other variables."""
    r, scale = items[k, v[1]]
    return r, scale, (v[0], 0, *v[2:])


def choose(items, target):
    cols = basis(DEGREE)
    ids = {e: i for i, e in enumerate(cols)}
    data = [(k, v) for k in ORDERS for v in basis(DEGREE - k)]
    matrix = nmod_mat(len(data) + 1, len(cols), PRIME)
    for i, (k, v) in enumerate(data):
        r, _, u = shifted(items, k, v)
        for e, c in r.items():
            matrix[i, ids[add(e, u)]] = c % PRIME
    for e, c in target.items():
        matrix[len(data), ids[e]] = c % PRIME
    rows = pivots(matrix.transpose())
    assert len(data) not in rows
    js = pivots(matrix)
    assert len(rows) == len(js)
    return [data[i] for i in rows], {cols[j]: i for i, j in enumerate(js)}


def solve(eqs, target):
    g = {e: c // 16 for e, c in eqs[6].items()}
    assert {e: c * 16 for e, c in g.items()} == eqs[6]
    items = {(k, j): remainder({add(e, (0, j, 0, 0, 0)): c for e, c in eqs[k].items()}, g)
             for k in ORDERS for j in range(6)}
    tr, td = remainder(target, g)
    rows, ids = choose(items, tr)
    rank = len(rows)
    matrix = fmpz_mat(rank, rank)
    rhs = fmpz_mat(rank, 1)
    ds = []
    for i, (k, v) in enumerate(rows):
        r, d, shift = shifted(items, k, v)
        content = gcd(*r.values())
        ds.append((d, content))
        for e, c in r.items():
            j = ids.get(add(e, shift))
            if j is not None:
                matrix[j, i] = c // content
    for e, c in tr.items():
        j = ids.get(e)
        if j is not None:
            rhs[j, 0] = c
    sol = matrix.solve(rhs)
    den = fmpz(1)
    for i, (d, content) in enumerate(ds):
        den = den.lcm((sol[i, 0] * d / (content * td)).denominator)
    w = {k: {} for k in (6, *ORDERS)}
    left = defaultdict(int, {e: c * int(den) for e, c in target.items()})
    for i, (k, v) in enumerate(rows):
        d, content = ds[i]
        value = sol[i, 0] * d * den / (content * td)
        assert value.denominator == 1
        if value:
            c = int(value.numerator)
            w[k][v] = c
            for e, a in eqs[k].items():
                left[add(e, v)] -= a * c
    # The remaining polynomial is a multiple of E6. Scale first to permit
    # exact integer division and divide all common factors out afterwards.
    scale = 2**100
    w[6], rem = div({e: c * scale for e, c in left.items() if c}, eqs[6])
    assert not rem
    den = int(den) * scale
    for k in ORDERS:
        w[k] = {e: c * scale for e, c in w[k].items()}
    common = gcd(den, *(c for f in w.values() for c in f.values()))
    ws = {k: {e[:4]: c // common for e, c in f.items()} for k, f in w.items()}
    assert all(len(ws[k]) == len(w[k]) for k in w)
    return den // common, ws


def verify(traces, den, ws):
    """Verify the entire dehomogenized identity over the integers."""
    assert den > 0 and tuple(ws) == (6, *ORDERS)
    total = defaultdict(int)
    for k, w in ws.items():
        z = k * s.PRESSURE[k] / 12
        assert z.denominator == 1
        for e, c in times(w, traces[k]).items():
            total[e] += c
        for e, c in times(w, traces[4]).items():
            total[e] -= z.numerator * c
    for e, c in times(times(traces[4], traces[4]), traces[4]).items():
        total[e] -= den * c
    assert not any(total.values())


def certificate():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active")
    if s.STOP != 16:
        raise RuntimeError("The generator expects the original rooted-walk cutoff 16")
    traces = s.rooted()
    eqs = s.equations(traces)
    del traces[16], eqs[16]
    target = {e + (11,): c for e, c in times(times(traces[4], traces[4]), traces[4]).items()}
    old_threads = ctx.threads
    try:
        ctx.threads = 6
        den, ws = solve(eqs, target)
    finally:
        ctx.threads = old_threads
    verify(traces, den, ws)
    return traces, den, ws


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the integer identity (default)")
    parser.parse_args()
    traces, den, ws = certificate()
    products = sum(len(w) * (len(traces[k]) + len(traces[4])) for k, w in ws.items())
    print(f"Verified degree 14 with {den.bit_length()} denominator bits and {products} products.")
