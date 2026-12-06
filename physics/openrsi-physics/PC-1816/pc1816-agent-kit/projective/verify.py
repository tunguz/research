#!/usr/bin/env python3
"""Exact support and projective-measurement audit of Cabello's five qutrit bases."""
import argparse
from functools import reduce
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd
from operator import or_
from pathlib import Path

SOURCE_SHA256 = "ad30f60095a2c219d257ad6da13a6bb55e94c276c54eeba62e3ec5226b8b9772"
ZERO = (0, 0)


# A pair (a,b) denotes a + i sqrt(3) b. All operations below use integers.
def conjugate(x):
    return x[0], -x[1]


def multiply(x, y):
    return x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def subtract(x, y):
    return x[0] - y[0], x[1] - y[1]


def canonical(v):
    """Remove nonzero complex scalar freedom by making the first nonzero coordinate positive real."""
    factor = conjugate(next(z for z in v if z != ZERO))
    coords = [multiply(z, factor) for z in v]
    divisor = gcd(*(a for z in coords for a in z))
    return tuple((a // divisor, b // divisor) for a, b in coords)


def orthogonal(v, w):
    z = [multiply(conjugate(x), y) for x, y in zip(v, w)]
    return sum(a for a, b in z) == sum(b for a, b in z) == 0


def perpendicular(v, w):
    """Unique common Hermitian-perpendicular ray to two distinct rays in dimension three."""
    x = [conjugate(subtract(multiply(v[j], w[k]), multiply(v[k], w[j])))
         for j, k in ((1, 2), (2, 0), (0, 1))]
    return canonical(x)


def coordinate(value):
    if type(value) is int:
        return value, 0
    (a, real_surd), (imag_const, b) = value
    assert real_surd == imag_const == 0
    return a, b


def read_game(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == SOURCE_SHA256, "Expected the pinned Cabello control file"
    game = json.loads(raw)
    assert game["number_system"]["polynomial"] == [-3, 0, 1]
    assert game["state"] == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    sides = []
    for side in ("alice", "bob"):
        bases = []
        for base in game[side]:
            vectors = []
            for effect in base:
                v = tuple(coordinate(z) for z in effect["vector"])
                # The maximally entangled state steers Bob to the conjugate Alice ray.
                if side == "alice":
                    v = tuple(conjugate(z) for z in v)
                square_norm = sum(a*a + 3*b*b for a, b in v)
                assert len(v) == 3 and effect["weight"] == [1, square_norm]
                vectors.append(canonical(v))
            assert len(vectors) == 3 and all(orthogonal(v, w) for v, w in combinations(vectors, 2))
            bases.append(tuple(vectors))
        sides.append(bases)
    return sides


def count(mask):
    return bin(mask).count("1")


def union(masks):
    return reduce(or_, masks, 0)


def main(path):
    alice, bob = read_game(path)
    alice_rays = set().union(*alice)
    assignments = list(product(*alice))
    assert len(alice_rays) == 15 and len(bob) == 9 and len(assignments) == 243
    universe = (1 << len(assignments)) - 1
    picks = {a: sum(1 << i for i, s in enumerate(assignments) if a in s) for a in alice_rays}
    excluded_by_ray = {}

    def hit(ray):
        if ray not in excluded_by_ray:
            excluded_by_ray[ray] = union(picks[a] for a in alice_rays if orthogonal(ray, a))
        return excluded_by_ray[ray]

    def mask(base):
        return reduce(int.__and__, map(hit, base))

    original = [mask(b) for b in bob]
    assert union(original) == universe
    private_counts = [count(universe ^ union(original[:i] + original[i+1:])) for i in range(len(bob))]
    assert private_counts == [8] * 9
    assert [count(x) for x in original] == [50] * 9

    # Library formed in one step, all rays perpendicular to two different Alice rays.
    special = {perpendicular(a, b) for a, b in combinations(alice_rays, 2)}
    assert alice_rays <= special
    finite_bases = set()
    for v, w in combinations(special, 2):
        if orthogonal(v, w):
            z = perpendicular(v, w)
            if z in special:
                finite_bases.add(frozenset((v, w, z)))
    reference_bases = {frozenset(b) for b in alice + bob}
    assert finite_bases == reference_bases
    assert len(special) == 69 and len(finite_bases) == 14

    # All projective Bob bases with at least one special ray r. If another
    # outcome is orthogonal to an Alice ray a distinct from r, r and a fix
    # this outcome and then fix the third one. See the note for the continuum case.
    positive_masks = set()
    for r in special:
        for a in alice_rays:
            if r == a:
                continue
            v = perpendicular(r, a)
            w = perpendicular(r, v)
            cut = mask((r, v, w))
            if cut:
                positive_masks.add(cut)
        if r in alice_rays:
            generic_upper = hit(r) & picks[r]
            if generic_upper:
                positive_masks.add(generic_upper)
    # Dominance suffices. No setting in this class covers any more than
    # a single known original mask, even when its other rays are outside the library.
    assert all(any((cut & orig) == cut for orig in original) for cut in positive_masks)
    assert set(original) <= positive_masks

    # With eight Bob settings, replace every special class by an original.
    # If k >= 1 are distinct originals, 8*(9-k) private assignments remain
    # against at most 8-k ordinary settings of capacity 9 apiece.
    assert all(8 * (9-k) > 9 * (8-k) for k in range(1, 9))
    assert 8 * 9 < len(assignments)  # Case k=0 uses only ordinary settings.
    print(json.dumps(dict(source_sha256=SOURCE_SHA256, alice_settings=len(alice),
                          alice_rays=len(alice_rays), classical_alice_assignments=len(assignments),
                          pair_perpendicular_rays=len(special), library_bases=len(finite_bases),
                          assignments_excluded_by_original=[count(x) for x in original],
                          assignments_unique_to_original=private_counts,
                          positive_special_case_masks_or_bounds=len(positive_masks),
                          original_masks_cover_all_assignments=True,
                          projective_bob_minimum_for_these_five_bases=9), indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("control", nargs="?", type=Path, default=Path(__file__).with_name("control-game.json"))
    main(parser.parse_args().control)
