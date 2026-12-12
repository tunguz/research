"""Interval tests for all-state word obstructions on a four-parameter CKM cell."""
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parents[2] / "round11" / "order5_m6"
sys.path.insert(0, str(PRIOR))
import verify_order5_m6_r11 as exact

sys.path.insert(0, str(HERE.parent / "geometry"))
from f3_geometry import Interval, S, O, Z, mul, conj, perp, inner


def require(ok, message):
    if not ok:
        raise ValueError(message)


def enclosure(bounds):
    a, b = bounds
    return Interval(a.numerator * S // a.denominator, -((-b.numerator * S) // b.denominator))


def projector(v):
    """Nine real coordinates for the unnormalized Hermitian matrix vv*."""
    coordinates = [mul(x, conj(x))[0] for x in v]
    for i, j in combinations(range(3), 2):
        coordinates.extend(mul(v[i], conj(v[j])))
    return tuple((z.lo, z.hi) for z in coordinates)


def trace_bounds(form, proj):
    lo = hi = 0
    for x, (a, b) in zip(form, proj):
        lo += x * (a if x >= 0 else b)
        hi += x * (b if x >= 0 else a)
    return lo, hi


def packed(matrix):
    return tuple([matrix[i][i][0] for i in range(3)] +
                 [2*x for i, j in combinations(range(3), 2) for x in matrix[i][j]])


@lru_cache(None)
def forms(coefficients):
    matrix = exact.unpack_herm_zi(coefficients)
    adjugate = []
    for i in range(3):
        row = []
        for j in range(3):
            # adj(H)_ij deletes row j and column i.
            r, s = [k for k in range(3) if k != j]
            u, v = [k for k in range(3) if k != i]
            value = exact.zi_sub(exact.zi_mul(matrix[r][u], matrix[s][v]),
                                 exact.zi_mul(matrix[r][v], matrix[s][u]))
            row.append(exact.zi_neg(value) if (i+j) % 2 else value)
        adjugate.append(row)
    return packed(matrix), packed(adjugate), sum(coefficients[:3])


@lru_cache(None)
def check_sum(form, cuts):
    summed = [a + sum(h[i] for _, h in cuts) for i, a in enumerate(form)]
    require(exact.zi_is_pd_3x3(exact.unpack_herm_zi([-x for x in summed])),
            "the negative sum of the bundle must be positive definite")


@lru_cache(maxsize=32)
def supports_at(bounds, sign):
    chart = exact.u_box_intervals("H_5_1", *bounds, sign)
    unitary = [[tuple(enclosure(z) for z in x) for x in row] for row in chart]
    z5 = [tuple(enclosure(z) for z in root) for root in exact.ALG["z5"]]
    axes = [tuple(O if i == j else Z for i in range(3)) for j in range(3)]
    rays = axes + [tuple(mul(z5[k*i % 5], unitary[i][j]) for i in range(3))
                   for k in range(5) for j in range(3)]
    planes = [projector(r) for r in rays]
    lines = {}
    possible = set()
    for a, b in combinations(range(18), 2):
        v = perp(rays[a], rays[b])
        require(any(x.lo > 0 or x.hi < 0 for z in v for x in z),
                "ray coincidence cannot be excluded")
        lines[a, b] = projector(v)
        for c in range(b+1, 18):
            det = inner(v, rays[c])
            if all(x.lo <= 0 <= x.hi for x in det):
                possible.add((a, b, c))
    return planes, lines, frozenset(possible)


@lru_cache(maxsize=20000)
def eligible(words, possible):
    generator = exact.triple_gens_exact if len(words) == 3 else exact.quad_gens_exact
    planes, lines = generator(*words, possible)
    return ([3*i+a for i, a in planes], [(3*i+a, 3*j+b) for i, a, j, b in lines])


def corner_obstructions(bounds, sign, doc, words):
    """Keep only bundles whose line and plane forms have certified signs throughout."""
    possible = supports_at(bounds, sign)[2]
    corners = [supports_at(tuple((x, x) for x in t), sign)[:2] for t in product(*bounds)]
    width_factor = sum((b-a)**2 for a, b in bounds) / 8

    @lru_cache(None)
    def error(factor, entries):
        norm2 = sum(x*x for x in entries[:3]) + 2 * sum(x*x for x in entries[3:])
        ceiling = isqrt(norm2)
        ceiling += ceiling*ceiling < norm2
        value = width_factor * factor * ceiling * S
        return -((-value.numerator) // value.denominator)

    @lru_cache(None)
    def plane_ok(h, p):
        matrix, adjugate, trace = forms(h)
        entries = adjugate[:3] + tuple(x//2 for x in adjugate[3:])
        trace_error, det_error = error(24, h), error(24, entries)
        return all(trace_bounds(matrix, planes[p])[1] + trace_error <= trace*S and
                   trace_bounds(adjugate, planes[p])[0] >= det_error for planes, _ in corners)

    @lru_cache(None)
    def line_ok(h, line):
        margin = error(80, h)
        matrix = forms(h)[0]
        return all(trace_bounds(matrix, lines[line])[0] >= margin for _, lines in corners)

    forbidden = set()
    for field, key, target in (("orb_bundles", "triple", "H_tri"),
                               ("quad_bundles", "quad", "H_quad")):
        for bundle in doc[field]:
            ids = tuple(bundle[key])
            h = tuple(bundle[target])
            cuts = tuple((tuple(w), tuple(g)) for w, g in bundle["w_cuts"])
            check_sum(h, cuts)
            if not all(plane_ok(g, 3*i+x) for w, g in cuts for i, x in enumerate(w)):
                continue
            planes, lines = eligible(tuple(words[i] for i in ids), possible)
            if all(plane_ok(h, p) for p in planes) and all(line_ok(h, p) for p in lines):
                for shift in range(5):
                    forbidden.add(sum(1 << (5*(v//5)+(v+shift) % 5) for v in ids))
    return forbidden
