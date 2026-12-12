#!/usr/bin/env python3
"""Round 45. Finite checks for grouped five- and six-anchor theorems."""
from collections import Counter
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, permutations, product
from pathlib import Path
import json

BASE = Path(__file__).resolve().parents[2]
_spec = spec_from_file_location("signed44", BASE / "round44/signed/verify.py")
signed = module_from_spec(_spec)
_spec.loader.exec_module(signed)
D, F, SLOTS = signed.D, signed.F, signed.SLOTS
PINS, require = signed.PINS, signed.require
FIVE = tuple(c for c in combinations(PINS, 5)
             if sorted(Counter(t for k, t in c).values()) == [2, 3])
SIX = tuple(c for c in combinations(PINS, 6)
            if sorted(Counter(t for k, t in c).values()) == [2, 2, 2])
MODEL = ((0, 0), (1, 0), (2, 0), (0, 1), (1, 1))


def matches(mask, *, active=False, projective=False):
    """Alice labels fixed. Active means all Alice effects are nonzero.
    Projective additionally asserts rank one on all five Alice triples.
    Bob's slots at a given input may be grouped in any way.
    """
    if not active or mask["alice"] != [3]*5 or not 5 <= len(mask["bob"]) <= 8:
        return False
    start = 0
    eligible = {p: [] for p in PINS}
    for y, n in enumerate(mask["bob"]):
        for p, blocks in PINS.items():
            if all(any(all(mask["rows"][i][j] == "0" for i in z) for z in blocks)
                   for j in range(start, start+n)):
                eligible[p].append(1 << y)
        start += n
    for chosen in (FIVE if projective else ()) + SIX:
        assignments = {0}
        for p in chosen:
            assignments = {a | bit for a in assignments for bit in eligible[p] if not a & bit}
            if not assignments:
                break
        if assignments:
            return True
    return False


def controls():
    require((len(FIVE), len(SIX)) == (18, 27), "subsets")
    ref = json.loads((BASE / "round43/controls/cabello.json").read_text())
    inputs = [tuple(frozenset(i for i in SLOTS if ref["rows"][i][3*y+b] == "0")
                    for b in D) for y in range(9)]
    require(set(inputs) == set(PINS.values()), "Cabello labels")
    require(not matches(ref, active=True, projective=True), "nine-input control")
    orbit = {tuple(sorted((pi[k], pj[t]) for k, t in MODEL))
             for pi in permutations(D) for pj in permutations(D)}
    require(orbit == set(FIVE), "five-anchor symmetry")
    for c in combinations(PINS, 6):
        require(c in SIX or any(set(s).issubset(c) for s in FIVE), "six-anchor coverage")
    for c in FIVE + SIX:
        blocks = [(2, 0, 1, 2, 0)[:3+i % 3] for i in range(len(c))]
        mask = dict(alice=[3]*5, bob=list(map(len, blocks))+[4]*(8-len(c)),
                    rows=["".join("0" if i in PINS[p][b] else "?"
                                  for p, group in zip(reversed(c), blocks) for b in group)
                          + "?"*(4*(8-len(c))) for i in SLOTS])
        require(matches(mask, active=True, projective=True) and not matches(mask),
                "grouped matcher")
        require(matches(mask, active=True) == (c in SIX), "rank hypothesis")
        mask["rows"] = ["?"+r[1:] for r in mask["rows"]]
        require(not matches(mask, active=True, projective=True), "uncovered Bob slot")
    print("PASS reference, orbit, six-anchor coverage and grouped masks")


def splits():
    """One of three branches on each repeated anchor after ruling out rank two."""
    frames = tuple(signed.frame_supports())
    five = Counter()
    for c in FIVE:
        for opts in product(D, repeat=5):
            if all(any(all(signed.fits(u, p, h, f) for p, h in zip(c, opts))
                       for u in frames) for f in F):
                five[sum(bool(s) for s in opts)] += 1
    require(five == {0: 18}, "five-anchor split")
    six = Counter()
    pairs = (3, 5, 6)  # coordinate pairs as bit masks
    for c in SIX:
        for opts in product(D, repeat=6):
            diagonal = True
            for f in F:
                # For a nonzero PSD effect use its positive diagonal support.
                # One allowed mask forces rank one, see proof in README.
                masks = [[m for m in range(1, 8)
                          if all(signed.fits((m, m, m), p, h, f)
                                 for p, h in zip(c, opts) if p[1] == t)]
                         for t in D]
                possible = False
                for u in product(*masks):
                    if u[0] | u[1] | u[2] != 7:
                        continue
                    ranks = [len(m) == 1 for m in masks]
                    if all(ranks) and any(a & b in (1, 2, 4) for a, b in combinations(u, 2)):
                        continue
                    contributors = [[one for m, one in zip(u, ranks) if m & p == p]
                                    for p in pairs]
                    if [True] in contributors:
                        continue
                    possible = True
                    diagonal &= all(len(v) <= 1 for v in contributors)
                if not possible:
                    break
            else:
                six[sum(bool(s) for s in opts), diagonal] += 1
    require(six == {(0, False): 27, (6, True): 48}, "six-anchor split")
    print("PASS split assignments (five, six)", dict(five), dict(six))


def sign(slot, k):
    """Relative sign on the pair complementary to k."""
    return 1 if F[slot//3-1] in (None, k) else -1


def coefficient(z, k, twice_p):
    """Real coefficients of the projected term in (H0,H1,H2), up to scale.
    Here twice_p substitutes for 2 p_h. None leaves the direction unrestricted.
    """
    if len(z) < 2:
        return None
    v = [0, 0, 0]
    if not z.isdisjoint(set(D)-{k}):
        return v
    if k in z:
        a = min(z-{k})
        v[a % 3] = -sign(a, k)
        return v
    if len(z) == 3:
        z = [i for i in z if i % 3 != 2]  # exceptional pair in a single basis
    a, b = sorted(z)
    t, u = a % 3, b % 3
    if a//3 == b//3:
        v[3-t-u] = sign(a, k)
    else:
        require(t != u, "one label in two signed settings")
        c = (1-twice_p, 1-twice_p, 2*twice_p-1)
        # Relative signs come from the OTHER incident Alice column.
        v[t] = sign(b, k)*c[u]
        v[u] = sign(a, k)*c[t]
    return v


def check_coefficients():
    """Independent checks with Gaussian integers on two asymmetric frames."""
    def mul(z, w):
        a, b = z
        c, d = w
        return a*c-b*d, a*d+b*c

    def conj(z):
        return z[0], -z[1]

    def scale(s, z):
        return s*z[0], s*z[1]

    def total(terms):
        return tuple(map(sum, zip(*terms)))

    def cross(x, y):
        def minor(i, j):
            return conj(total([mul(x[i], y[j]), scale(-1, mul(x[j], y[i]))]))
        return [minor((k+1) % 3, (k+2) % 3) for k in D]

    for p in [(3, 4, 5), (5, 12, 13)]:
        # Alice rays have row factors sqrt(p_i), Bob rays 1/sqrt(p_i).
        # Normalize Alice columns only when computing their projectors.
        x = [[(1, 0)]*3, [(0, p[2]), (p[2], 0), (-p[1], -p[0])]]
        x.append(cross(*[[scale(p[i], col[i]) for i in D] for col in x]))
        norms = [sum(p[i]*mul(col[i], conj(col[i]))[0] for i in D) for col in x]
        for u, v in combinations(x, 2):
            require(total(scale(p[i], mul(u[i], conj(v[i]))) for i in D) == (0, 0),
                    "control orthogonality")
        rays = [[(int(i == k), 0) for i in D] for k in D]
        rays.extend([[scale(-1 if i == f else 1, col[i]) for i in D] for f in F for col in x])
        for z in signed.plane_list([0, 1], 0 if p[0]*4 == sum(p) else None):
            if len(z) < 2:
                continue
            a, b = sorted(z)[:2]
            r = cross(rays[a], rays[b])
            require({i for i, y in enumerate(rays)
                     if total(mul(conj(t), u) for t, u in zip(y, r)) == (0, 0)} == z,
                    "control incidence")
            h = 0
            if len(z) == 2 and a >= 3 and a//3 != b//3:
                h, = [i for i in D if sign(a, i) == sign(b, i)]
            for k in D:
                i, j = sorted(set(D)-{k})
                actual = mul(r[i], conj(r[j]))
                c, d = (coefficient(z, k, e) for e in (0, 1))
                predicted = total(scale(((sum(p)-2*p[h])*c[t]+2*p[h]*d[t])
                                        * norms[(t+1) % 3] * norms[(t+2) % 3],
                                        mul(x[t][i], conj(x[t][j]))) for t in D)
                s, im = mul(actual, conj(predicted))
                require(actual == predicted == (0, 0) or im == 0 and s > 0,
                        "control phase orientation")
    print("PASS exact Gaussian controls at weights (3,4,5) and (5,12,13)")



def transverse_cuts(planes):
    for k in D:
        endpoints = [[coefficient(z, k, p) for p in (0, 1)] for z in planes]
        for a, b in permutations(D, 2):
            up = down = 0
            for i, line in enumerate(endpoints):
                if any(v is None or v[a] > v[b] for v in line):
                    up |= 1 << i
                if any(v is None or v[a] < v[b] for v in line):
                    down |= 1 << i
            yield up, down


def bitcount(n):
    return bin(n).count("1")


def three_inputs(exceptional):
    tiles = [PINS[p] for p in MODEL]
    words = [w for w in product(*(range(i, i+3) for i in range(0, 15, 3)))
             if all(any(z.isdisjoint(w) for z in cols) for cols in tiles)]
    require(len(words) == 75, "surviving words")
    planes = signed.plane_list([0, 1], exceptional)
    hits = [sum(1 << i for i, w in enumerate(words) if not s.isdisjoint(w)) for s in planes]
    full = (1 << len(words))-1
    universe = (1 << len(planes))-1
    free = sum(1 << i for i, z in enumerate(planes) if len(z) < 2)
    forced = [ij for ij in combinations(SLOTS, 2)
              if any(sum(z.isdisjoint(ij) for z in cols) == 1 for cols in tiles)]
    tests = [sum(1 << i for i, z in enumerate(planes) if z.isdisjoint(pair))
             for pair in [(a,) for a in SLOTS]+forced]
    cuts = list(transverse_cuts(planes))

    @lru_cache(maxsize=None)
    def viable(side):
        while True:
            if not side & free and bitcount(side) < 3:
                return False
            if not all(side & t for t in tests):
                return False
            before = side
            for up, down in cuts:
                if not side & up:
                    side &= ~down
            if side == before:
                return True

    def eligible(targets):
        return sum(1 << i for i, h in enumerate(hits) if h & targets == targets)

    # Some measurement excludes at least 25 of the 75 words.
    targets = {full}
    for h in hits:
        targets.update([a & h for a in targets if bitcount(a & h) >= 25])
    maximal = []
    for a in sorted(targets, key=bitcount, reverse=True):
        if all(a & s != a for s in maximal) and viable(eligible(a)):
            maximal.append(a)

    def common(side, neighbours):
        result = universe
        while side:
            bit = side & -side
            result &= neighbours[bit.bit_length()-1]
            side -= bit
        return result

    for a in maximal:
        neighbours = [eligible(full & ~a & ~h) for h in hits]
        sides = {universe}
        for n in set(neighbours):
            if viable(n):
                sides.update([b & n for b in sides if viable(b & n)])
        for b in sides:
            require(not viable(common(b, neighbours)), "two-input completion")
    return len(planes), len(targets), len(maximal)


def replay():
    controls()
    splits()
    check_coefficients()
    stats = [three_inputs(h) for h in (None, 0, 1, 2)]
    require(stats == [(85, 28508, 222), (77, 32014, 202), (77, 32014, 202), (77, 32690, 210)],
            "unexpected cover counts")
    print("PASS (signatures, targets, maximal targets)", stats, "zero completions")


if __name__ == "__main__":
    replay()
