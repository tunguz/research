"""Cabello's nine fixed bases, with or without a tenth coordinate basis,
require at least five settings at every state.

Run with python3, with assertions enabled. The proof uses one trace-one
marginal G shared by all settings of the free party. For a perfect game,
each deterministic word of the fixed party has to be excluded. A setting
excluding several words decomposes G into positive rank-one terms, each
orthogonal to some selected ray in every one of those words. This necessary
condition applies to arbitrary finite POVMs, including for mixed states.

Step 1. For each off-diagonal Hermitian coordinate H and its negative, find
a word on whose perpendicular planes H is positive semidefinite. Its
exclusion implies tr(HG) >= 0. Both signs together force G to be diagonal.

Step 2. The set W where every individual word is excludable is convex
(an intersection of convex cones sliced by trace one) and invariant under
coordinate permutations. Thus each diagonal entry t of a viable G gives a
point diag(t,(1-t)/2,(1-t)/2) in W by swapping and averaging the other
two entries. Two word inequalities bound t between 4/25 and 11/25.

Step 3. Use symmetry to take g0 <= g2 <= g1. At every vertex of the
resulting polygon, the retained separating matrices have negative pairing
with G. For each subset of the 11 test words, enumerate all eligible lines
and planes. A separator nonnegative on them rules out a joint exclusion
anywhere in the polygon. Exhaust all covers of the words by four remaining
subsets. This allows each subset its own point in the polygon and therefore
also rules out a cover at a common G. The companion verify_nine.py checks
the five-setting upper witness at I/3 and its exact fractional optimum.

For the ten-basis extension, each of the eleven cover words and both endpoint
words already contains a coordinate ray. Choose that same ray at the tenth
setting. Each word then has precisely the same set of distinct rays. The
off-diagonal inequalities and permutation symmetries are checked separately
with all ten bases. The original five-setting upper witness still covers
every word, because restricting a ten-setting word gives a nine-setting word.
"""
import itertools
import json
from fractions import Fraction
from functools import lru_cache

import verify_nine as fixed

V = fixed.V
LOW, HIGH = Fraction(4, 25), Fraction(11, 25)
# The marginal at the indicated endpoint pairs strictly negatively with H.
# Matrix coordinates are the integer convention of verify_nine.py.
ENDPOINTS = (
    (LOW, (0, 0, 0, 1, 1, 1, 0, 0, 0), (59, 27, -51, -13, 0, -11, 11, -16, 16)),
    (HIGH, (1, 1, 1, 1, 1, 1, 2, 2, 2), (-17, 13, 13, -4, 4, -4, 4, -4, 0)),
)
EXTRA = (
    (-1, -4, 3, -5, 2, -2, 1, 1, 0),
    (-7, -4, 3, -19, -1, 3, 1, 2, 2),
    (-1, -10, 8, -16, 4, -2, 3, 2, 3),
)


def check_marginals(rays, measurements):
    # Coordinate permutations preserve complete bases, including their grouping.
    bases = {frozenset(b) for b in measurements}
    ids = set().union(*bases)
    for perm in itertools.permutations(range(3)):
        def transform(r):
            v = [rays[r][i] for i in perm]
            return next(s for s in ids if V.parallel(v, rays[s]))
        assert {frozenset(map(transform, b)) for b in measurements} == bases

    axes = [tuple((int(i == j), 0) for i in range(3)) for j in range(3)]
    planes = {}
    for r in ids:
        candidates = [V.vconj(V.cross(rays[r], e)) for e in axes]
        planes[r] = next([u, v] for u, v in itertools.combinations(candidates, 2)
                         if not V.parallel(u, v))
        assert all(V.is_zero(V.vdot(rays[r], v)) for v in planes[r])
    for index in range(3, 9):
        for sign in (-1, 1):
            h = [0] * 9
            h[index] = sign
            H = V.hermitian(h)
            assert all(any(V.psd_on_plane(H, planes[r]) for r in basis) for basis in measurements)
    for t, word, h in ENDPOINTS:
        H = V.hermitian(h)
        assert len(word) == 9 and all(V.psd_on_plane(H, planes[b[o]])
                                      for b, o in zip(measurements[:9], word))
        assert all(any(V.psd_on_plane(H, planes[r]) for r in b)
                   for b in measurements[9:])
        # This pairing is affine in t. Positivity at 1/3 and negativity at
        # the selected endpoint exclude the entire ray beyond that endpoint.
        assert sum(h[:3]) > 0 and h[0]*t + (h[1]+h[2])*(1-t)/2 < 0


def polygon_vertices():
    # In (x,y,z)=(g0,g2,g1) order: LOW <= x <= y <= z <= HIGH and z=1-x-y.
    lines = [(1, 0, LOW), (1, -1, 0), (1, 2, 1), (1, 1, 1-HIGH)]
    vertices = set()
    for (a,b,c), (d,e,f) in itertools.combinations(lines, 2):
        det = a*e-b*d
        if det:
            x, y = Fraction(c*e-b*f, det), Fraction(a*f-c*d, det)
            z = 1-x-y
            if LOW <= x <= y <= z <= HIGH:
                vertices.add((x, z, y))  # original coordinate order
    assert len(vertices) == 4
    return vertices


def check_cover(weights, generators, matrices):
    vertices = polygon_vertices()
    usable = [V.ok_mask(V.hermitian(h), generators) for h in matrices
              if all(sum(a*b for a, b in zip(h[:3], p)) < 0 for p in vertices)]
    full = (1 << len(weights)) - 1
    allowed = set()
    for mask in range(1, full+1):
        eligible = sum(1 << j for j, (_, _, hit, _) in enumerate(generators)
                       if mask & hit == mask)
        if not any(eligible & ~s == 0 for s in usable):
            allowed.add(mask)
    maximal = [mask for mask in allowed
               if all(mask | (1 << j) not in allowed for j in range(len(weights))
                      if not mask & (1 << j))]

    @lru_cache(None)
    def can_cover(rest, count):
        if not rest or not count:
            return not rest
        first = rest & -rest
        return any(can_cover(rest & ~mask, count-1) for mask in maximal if mask & first)

    assert not can_cover(full, 4), "four settings survived the relaxation"
    return len(usable), len(maximal)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    data = json.loads((fixed.HERE / "nine_at_I_certificate.json").read_text())
    rays, triples, nine, weights, generators = fixed.geometry(data["weighted_words"])
    check_marginals(rays, nine)
    used, remaining = check_cover(weights, generators, [*data["separators"], *EXTRA])
    print(f"Verified a diagonal marginal with every entry between {LOW} and {HIGH}.")
    print(f"{used} separators valid on the full polygon, {remaining} maximal subsets left.")
    print("No four subsets cover the 11 words. At least five settings at every state.")
    axes = triples[0]
    assert all(sum(z != V.ZERO for z in rays[r]) == 1 for r in axes)
    words = [w for w, _ in data["weighted_words"]] + [w for _, w, _ in ENDPOINTS]
    for word in words:
        original_rays = {b[o] for b, o in zip(nine, word)}
        assert original_rays.intersection(axes), "adding the coordinate basis changed a word"
    check_marginals(rays, [*nine, axes])
    print("The same lower and upper bounds extend to the nine plus the coordinate basis.")
