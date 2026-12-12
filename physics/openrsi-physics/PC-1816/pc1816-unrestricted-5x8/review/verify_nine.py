"""Exact certificate for the nine fixed Cabello bases against four arbitrary POVMs.

Each rank-one effect which excludes every word of a collection lies on a
listed common perpendicular or in a listed common-ray plane. Nonnegativity
of a Hermitian H on all these generators, together with tr(H)<0, excludes
the collection at the maximally entangled state. All tests use integers in
Z[sqrt(-3)] and the standard library.
"""
import itertools
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "search"))
sys.path.insert(0, str(ROOT / "round2/e57/unresolved"))
import verify_e1 as V
from e57_search import e57, bases_of


def geometry(support=None):
    """Return the exact E57 library, weighted words, and line/plane constraints."""
    library = e57()
    _, triples = bases_of(library)
    # 2(a+b*omega) = 2a-b + b*sqrt(-3). Scaling every vector is immaterial.
    rays = [tuple((2*a-b, b) for a, b in v) for v in library]
    nine = triples[1:10]
    weights = [sum(z != V.ZERO for z in v) for v in rays]
    assert [b for b in triples if sorted(weights[r] for r in b) == [1, 2, 2]] == nine
    if support is None:
        support = json.loads((HERE / "nine_at_I_certificate.json").read_text())["weighted_words"]
    assert all(len(w) == 9 and all(o in (0, 1, 2) for o in w)
               and type(n) == int and n > 0 for w, n in support)
    assert len({tuple(w) for w, _ in support}) == len(support)
    words = [set(nine[x][o] for x, o in enumerate(w)) for w, _ in support]
    weights = [n for _, n in support]
    distinct = sorted(set(itertools.chain.from_iterable(nine)))
    lines = []
    for i, j in itertools.combinations(distinct, 2):
        u = V.vconj(V.cross(rays[i], rays[j]))
        assert V.is_nonzero_vec(u)
        if not any(V.parallel(u, v) for v in lines):
            lines.append(u)
    generators = []
    for v in lines:
        mask = sum(1 << i for i, w in enumerate(words)
                   if any(V.is_zero(V.vdot(v, rays[a])) for a in w))
        generators.append(("line", [v], mask, None))
    axes = [tuple((1, 0) if i == j else V.ZERO for j in range(3)) for i in range(3)]
    for a in distinct:
        candidates = [V.vconj(V.cross(rays[a], axis)) for axis in axes]
        u, v = next((u, v) for u, v in itertools.combinations(candidates, 2)
                    if not V.parallel(u, v))
        mask = sum(1 << i for i, w in enumerate(words) if a in w)
        generators.append(("plane", [u, v], mask, None))
    assert (len(lines), len(generators)) == (57, 78)
    return rays, triples, nine, weights, generators


def required_sets(weights):
    masks = range(1, 1 << len(weights))
    def weight(m):
        return sum(w for i, w in enumerate(weights) if m & (1 << i))
    tight = [m for m in masks if weight(m) == 14]
    heavy = [m for m in masks if weight(m) > 14 and
             all(weight(m ^ (1 << i)) <= 14 for i in range(len(weights)) if m & (1 << i))]
    return tight, heavy


def prove(data):
    rays, triples, nine, weights, gens = geometry(data["weighted_words"])
    tight, heavy = required_sets(weights)
    seps = []
    for h in data["separators"]:
        assert len(h) == 9 and all(type(v) == int for v in h) and sum(h[:3]) < 0
        # For trace-one G, bound tr(H(G-I/3)) by ||H - tr(H)I/3||_F ||G-I/3||_F.
        # The following integer inequality says tr(HG)<0 whenever ||G-I/3||_F<=1/20.
        trace = sum(h[:3])
        norm_squared = sum(x*x for x in h[:3]) + 2*sum(
            h[i]**2 + 3*h[i+1]**2 for i in (3, 5, 7))
        assert 400*trace**2 > 3*(3*norm_squared-trace**2), "radius 1/20 failed"
        seps.append(V.ok_mask(V.hermitian(h), gens))
    def separated(m):
        eligible = sum(1 << i for i, (_, _, mask, _) in enumerate(gens) if m & mask == m)
        return any(eligible & valid == eligible for valid in seps)
    assert len(heavy) == 70 and all(separated(m) for m in heavy), "overweight subset survives"
    possible = [m for m in tight if not separated(m)]
    full = (1 << len(weights)) - 1
    def split(rem):
        if not rem:
            return True
        first = rem & -rem
        return any(m & first and m & rem == m and split(rem ^ m) for m in possible)
    assert sum(weights) == 56 and not split(full), "four-block partition survives"
    # Lower-bound coverage from above also applies within the certified radius.
    # An exact fractional cover of total weight 4, and an integral five-cover.
    frac = data["fractional_cover"]
    basis_ids = list(map(int, frac["numerators"]))
    nums = [frac["numerators"][str(b)] for b in basis_ids]
    assert all(0 <= b < len(triples) for b in basis_ids)
    den = frac["denominator"]
    assert type(den) == int and den > 0 and all(type(n) == int and n >= 0 for n in nums) and sum(nums) == 4 * den
    five = data["five_bases"]
    assert len(five) == len(set(five)) == 5 and set(five) <= set(basis_ids)
    # Precompute which vectors of each Bob basis any one fixed-party choice hits.
    hits = {a: [sum(1 << j for j, r in enumerate(triples[b]) if V.is_zero(V.vdot(rays[r], rays[a])))
                for b in basis_ids] for a in set(itertools.chain.from_iterable(nine))}
    five_at = {basis_ids.index(b) for b in five}
    for word in itertools.product(*nine):
        covered = [0] * len(basis_ids)
        for a in word:
            covered = [u | v for u, v in zip(covered, hits[a])]
        assert sum(n for n, m in zip(nums, covered) if m == 7) >= den
        assert any(covered[j] == 7 for j in five_at)
    return len(heavy), len(tight), len(possible)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "nine_at_I_certificate.json"
    counts = prove(json.loads(path.read_text()))
    print(f"Exact: {counts[0]} overweight sets blocked, {counts[1]} tight sets tested, "
          f"{counts[2]} retained, no four-way split. All 19,683 words covered by five "
          "projective settings. At I/3 the fractional optimum is 4 and the integral optimum is 5.\n"
          "At Frobenius distance at most 1/20 from I/3 at least five settings are required.")
