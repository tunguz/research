#!/usr/bin/env python3
"""Exact all-state 5-by-8 exclusion within projector distance 1/4000 of Cabello."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import reduce
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd, isqrt
from operator import and_, or_
from pathlib import Path


HERE = Path(__file__).resolve().parent
CONTROL_SHA = "ad30f60095a2c219d257ad6da13a6bb55e94c276c54eeba62e3ec5226b8b9772"
MASK_SHA = "8410df1e0acc6f4f995abd68dbe9a0e2903f87ab66dfb3308c557b7c38747bf1"
ZERO = (0, 0)
ONE = (1, 0)
AXES = [tuple((int(i == j), 0) for i in range(3)) for j in range(3)]
PAIRS = [(0, 1), (0, 2), (1, 2)]
bit_count = getattr(int, "bit_count", lambda n: bin(n).count("1"))


def require(test, message):
    if not test:
        raise ValueError(message)


# Integral pairs represent a + b i√3. Unnormalized vectors suffice throughout.
def conj(z):
    return z[0], -z[1]


def times(z, w):
    a, b = z
    c, d = w
    return a*c - 3*b*d, a*d + b*c


def minus(z, w):
    return z[0] - w[0], z[1] - w[1]


def sum_complex(terms):
    a = b = 0
    for x, y in terms:
        a += x
        b += y
    return a, b


def inner(v, w):
    return sum_complex(times(conj(x), y) for x, y in zip(v, w))


def abs2(z):
    return z[0]**2 + 3*z[1]**2


def ray(v):
    pivot = next((z for z in v if z != ZERO), None)
    require(pivot is not None, "zero vector does not define a ray")
    coords = [times(z, conj(pivot)) for z in v]
    scale = gcd(*(x for z in coords for x in z))
    return tuple((a//scale, b//scale) for a, b in coords)


def cross(v, w):
    return tuple(minus(times(v[i], w[j]), times(v[j], w[i]))
                 for i, j in ((1, 2), (2, 0), (0, 1)))


def perpendicular(v, w):
    return ray(tuple(conj(z) for z in cross(v, w)))


def plane(v):
    u = perpendicular(v, next(e for e in AXES if e != v))
    return (u, perpendicular(v, u))


def signed_fourier_bases():
    # phase = 2 * (1, ω, ω²). The column order matches the steered-ray control.
    two, w, wc = phase = ((2, 0), (-1, 1), (-1, -1))
    fourier = [(two, w, wc), (two, two, two), (two, wc, w)]
    alice = [tuple(AXES)]
    for flip in (None, 2, 1, 0):
        alice.append(tuple(ray(tuple((-a, -b) if i == flip else (a, b)
                                     for i, (a, b) in enumerate(v))) for v in fourier))
    bob = []
    for i, j in PAIRS:
        for p in phase:
            directions = [AXES[3-i-j]]
            for sign in (1, -1):
                v = [ZERO]*3
                v[i], v[j] = two, (sign*p[0], sign*p[1])
                directions.append(ray(v))
            bob.append(tuple(directions))
    return alice, bob


def public_bases(data):
    require(sha256(data).hexdigest() == CONTROL_SHA, "pinned control hash")
    doc = json.loads(data)
    require(doc["state"] == [[1,0,0], [0,1,0], [0,0,1]], "control state")
    require(doc["number_system"]["polynomial"] == [-3,0,1], "control number field")

    def coordinate(value):
        if type(value) is int:
            return value, 0
        (a, s), (t, b) = value
        require(s == t == 0, "unsupported control coefficient")
        return a, b

    sides = []
    for side in ("alice", "bob"):
        bases = []
        for effects in doc[side]:
            vectors = []
            for effect in effects:
                v = tuple(coordinate(z) for z in effect["vector"])
                require(len(v) == 3 and effect["weight"] == [1, inner(v, v)[0]],
                        "incorrect control projector normalization")
                vectors.append(ray(tuple(conj(z) for z in v)) if side == "alice" else ray(v))
            bases.append(tuple(vectors))
        sides.append(bases)
    return tuple(sides)


def e57_bases():
    # E57 uses the order of triples i<j<k in this fixed ray dictionary.
    phase = [ZERO, (2,0), (1,1), (-1,1), (-2,0), (-1,-1), (1,-1)]
    library = [AXES[2]] + [ray((ZERO, (2,0), p)) for p in phase]
    library += [ray(((2,0), p, q)) for p, q in product(phase, repeat=2)]
    bases = [frozenset(t) for t in combinations(library, 3)
             if all(inner(v, w) == ZERO for v, w in combinations(t, 2))]
    require(len(set(library)) == 57 and len(bases) == 22, "E57 library")
    return bases


def e57_match(alice, bases):
    ids = sorted(bases.index(frozenset(b)) for b in alice)
    require(ids == [0,10,13,18,21], "genuine Cabello E57 projector matching")
    return ids


def check_geometry(alice, bob):
    for base in alice + bob:
        require(len(base) == 3 and all(inner(x, y) == ZERO for x, y in combinations(base, 2)),
                "basis orthogonality")
    rays = [v for base in alice for v in base]
    require(len(set(rays)) == 15, "15 distinct Cabello rays")
    norm = {v: inner(v, v)[0] for v in rays}
    overlaps = Counter(Fraction(abs2(inner(v, w)), norm[v]*norm[w])
                       for a, b in combinations(alice, 2) for v, w in product(a, b))
    expected = {Fraction(1, 9):18, Fraction(1, 3):36, Fraction(4, 9):36}
    require(overlaps == expected, "Cabello cross-basis overlap histogram")
    dets = []
    for v, w, u in combinations(rays, 3):
        det = sum_complex(times(x, y) for x, y in zip(cross(v, w), u))
        dets.append(Fraction(abs2(det), norm[v]*norm[w]*norm[u]))
    min_det = min(d for d in dets if d)
    require(len(dets) == 455 and dets.count(0) == 18 and min_det == Fraction(1, 9),
            "Cabello normalized triple Gram determinants")

    words = list(product(*alice))
    planes = [plane(v) for v in rays]
    plane_masks = [sum(1 << i for i, w in enumerate(words) if v in w) for v in rays]
    lines = sorted({perpendicular(v, w) for v, w in combinations(rays, 2)})
    masks = {l: reduce(or_, (m for v, m in zip(rays, plane_masks) if inner(v, l) == ZERO), 0)
             for l in lines}
    require(len(lines) == 69, "Cabello pair perpendiculars")
    bob_masks = [reduce(and_, (masks[v] for v in base)) for base in bob]
    require(sha256(b"".join(m.to_bytes(31, "little") for m in bob_masks)).hexdigest() == MASK_SHA,
            "all nine labelled word masks")
    universe = (1 << len(words)) - 1
    require(all(bit_count(m) == 50 for m in bob_masks) and reduce(or_, bob_masks) == universe,
            "nine-setting upper construction")
    private = [w for w in range(len(words)) if sum((m >> w) & 1 for m in bob_masks) == 1]
    require(len(private) == 72 and all(sum((m >> w) & 1 for w in private) == 8 for m in bob_masks),
            "reference private-word partition")
    generators = [(v,) for v in lines] + planes
    all_masks = [masks[v] for v in lines] + plane_masks
    private_masks = [sum(((mask >> w) & 1) << i for i, w in enumerate(private)) for mask in all_masks]
    return words, dict(zip(rays, planes)), generators, private_masks, min_det


def matrix(h):
    m = [[ZERO]*3 for _ in range(3)]
    for i in range(3):
        m[i][i] = (h[i], 0)
    for k, (i, j) in enumerate(PAIRS):
        m[i][j] = (h[3+2*k], h[4+2*k])
        m[j][i] = conj(m[i][j])
    return m


def applied(m, v):
    return tuple(sum_complex(times(x, y) for x, y in zip(row, v)) for row in m)


def nonnegative_on(m, basis):
    v = basis[0]
    mv = applied(m, v)
    a, im = inner(v, mv)
    require(im == 0, "Hermitian restriction")
    if len(basis) == 1 or a < 0:
        return a >= 0
    w = basis[1]
    b, im = inner(w, applied(m, w))
    require(im == 0, "Hermitian restriction")
    return b >= 0 and a*b >= abs2(inner(w, mv))


def build_forms(cert, words, planes):
    cuts = []
    norms_sq = []
    for record in cert["cuts"]:
        h, word = record["H"], record["word"]
        require(len(h) == 9 and all(type(x) is int for x in h), "integral Hermitian cut")
        require(type(word) is int and 0 <= word < len(words), "cut word index")
        neg = matrix([-x for x in h])
        require(all(nonnegative_on(neg, planes[v]) for v in words[word]), "word cut sign")
        norms_sq.append(sum(x*x for x in h[:3]) + 2*sum(abs2(h[i:i+2]) for i in (3,5,7)))
        cuts.append(h)
    require(len(cuts) == 36 and max(norms_sq) == 49, "36 cuts of Frobenius norm at most seven")
    identity = tuple(range(len(cuts)))
    permutations = cert["permutations"]
    require(all(all(type(i) is int for i in p) and sorted(p) == list(identity)
                for p in permutations), "cut permutation")
    group, queue = {identity}, [identity]
    while queue:
        p = queue.pop()
        for q in permutations:
            g = tuple(p[i] for i in q)
            if g not in group:
                group.add(g)
                queue.append(g)
    forms = set()
    masses = []
    for seed in cert["mixtures"]:
        require(all(type(i) is int and 0 <= i < len(cuts) and type(c) is int and c > 0
                    for i, c in seed), "positive cut mixture")
        masses.append(sum(c for i, c in seed))
        for p in group:
            forms.add(tuple(sum(c*cuts[p[i]][j] for i, c in seed) for j in range(9)))
    require(len(masses) == 15 and max(masses) == 34, "15 mixtures with mass at most 34")
    require(len(group) == 144 and len(forms) == 1836, "expanded certificate sizes")
    return sorted(forms), isqrt(max(norms_sq))*max(masses)


def generator_separators(forms, generators, margin):
    # Bit j records D_j >= margin*I on the entire indicated old line or plane.
    accepted = [0]*len(generators)
    for j, form in enumerate(forms):
        h = [margin.denominator*x for x in form]
        for k in range(3):
            h[k] -= margin.numerator
        shifted = matrix(h)
        for i, basis in enumerate(generators):
            if nonnegative_on(shifted, basis):
                accepted[i] |= 1 << j
    return accepted


def check_targets(masks, accepted, n_forms):
    n_words = 72
    targets = {(1 << n_words) - 1}
    for mask in masks:
        children = {parent & mask for parent in targets}
        targets.update(child for child in children if bit_count(child) >= 9)
    require(len(targets) == 1026802, "number of distinct heavy generator intersections")

    # Six-bit lookups speed up two exact intersections. The first finds *all*
    # eligible types of a target. The second intersects their separator lists.
    width, block_mask = 6, 63
    eligible_blocks = []
    for start in range(0, n_words, width):
        local = [(m >> start) & block_mask for m in masks]
        eligible_blocks.append([sum(1 << i for i, m in enumerate(local) if m & t == t)
                                for t in range(block_mask + 1)])
    all_forms = (1 << n_forms) - 1
    dual_blocks = []
    for start in range(0, len(masks), width):
        row = [all_forms]
        for bits in accepted[start:start+width]:
            row += [a & bits for a in row]
        dual_blocks.append(row)
    for target in targets:
        eligible = (1 << len(masks)) - 1
        remaining = target
        for row in eligible_blocks:
            eligible &= row[remaining & block_mask]
            remaining >>= width
        common = all_forms
        for row in dual_blocks:
            common &= row[eligible & block_mask]
            eligible >>= width
        require(common != 0, "no common separator for nine or more private words")
    return len(targets)


def check_radius(d, min_det, bound, margin):
    # A normalized triple has trace 3, so the largest two eigenvalues have
    # product at most 9/4. For a pair the smaller eigenvalue is >= 1−2/3.
    require(3*d*d < 4*min_det/9, "independent triple could become incident")
    stretch = Fraction(5, 2)
    require(stretch**2 >= 2/(1-Fraction(2,3)) and stretch*d < 1, "pair projection bound")
    error = 2*bound*(1+stretch)*d
    require(error < margin, "insufficient perturbation margin")
    return error


def check_negative_controls(alice, bob, library, words, planes, raw, forms, generators, masks, min_det, bound):
    def rejected(expected_message, run):
        try:
            run()
        except ValueError as exc:
            if str(exc) == expected_message:
                return
            raise
        raise RuntimeError("negative control accepted: " + expected_message)

    wrong = [tuple(library[i]) for i in (0, 1, 10, 12, 14)]
    rejected("15 distinct Cabello rays", lambda: check_geometry(wrong, bob))
    rejected("all nine labelled word masks", lambda: check_geometry(alice, list(reversed(bob))))
    cert = json.loads(raw)
    cert["cuts"][0]["H"] = [1,1,1,0,0,0,0,0,0]
    rejected("word cut sign", lambda: build_forms(cert, words, planes))
    rejected("insufficient perturbation margin",
             lambda: check_radius(Fraction(1, 3000), min_det, bound, Fraction(1, 2)))
    # Strengthening D >= I/2 to D >= I leaves an actual heavy target unseparated.
    stronger = generator_separators(forms, generators, Fraction(1))
    rejected("no common separator for nine or more private words",
             lambda: check_targets(masks, stronger, len(forms)))
    return 5


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=HERE/"short.json")
    parser.add_argument("--self-test", action="store_true", help="also exercise five negative controls")
    args = parser.parse_args()
    alice, bob = signed_fourier_bases()
    require((alice, bob) == public_bases((HERE/"control-game.json").read_bytes()),
            "coordinate formula disagrees with labelled public projectors")
    library = e57_bases()
    ids = e57_match(alice, library)
    words, planes, generators, masks, min_det = check_geometry(alice, bob)
    raw = args.certificate.read_bytes()
    forms, bound = build_forms(json.loads(raw), words, planes)
    radius, margin = Fraction(1, 4000), Fraction(1, 2)
    error = check_radius(radius, min_det, bound, margin)
    accepted = generator_separators(forms, generators, margin)
    total = check_targets(masks, accepted, len(forms))
    require(8*8 < 72, "private-word pigeonhole")
    report = {
        "result": "5x8 excluded throughout the aligned Cabello projector ball, all states and finite Bob POVMs",
        "E57": ids, "distinct_Alice_rays": 15, "ordered_mask_sha256": MASK_SHA,
        "private_words": 72, "private_word_capacity_per_setting_in_viable_game": 8,
        "radius_operator_norm": str(radius), "min_positive_normalized_triple_Gram_det": str(min_det),
        "mixture_norm_bound": bound, "separation_margin": str(margin),
        "perturbation_error_upper_bound": str(error), "distinct_separators": len(forms),
        "heavy_intersections_checked": total, "certificate_sha256": sha256(raw).hexdigest(),
    }
    if args.self_test:
        report["negative_controls_rejected"] = check_negative_controls(
            alice, bob, library, words, planes, raw, forms, generators, masks, min_det, bound)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
