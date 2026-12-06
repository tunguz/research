#!/usr/bin/env python3
"""Independently enumerate a cover relaxation of every projective Bob setting."""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path


# Eisenstein integers are pairs (a, b) representing a + b*w, where w^2 + w + 1 = 0.
ZERO, ONE, W, W2 = (0, 0), (1, 0), (0, 1), (-1, -1)


def mul(z, t):
    a, b = z
    c, d = t
    return a*c-b*d, a*d+b*c-b*d


def conj(z):
    a, b = z
    return a-b, -b


def sub(z, t):
    return z[0]-t[0], z[1]-t[1]


def orthogonal(x, y):
    parts = [mul(conj(z), t) for z, t in zip(x, y)]
    return all(sum(column) == 0 for column in zip(*parts))


def ray_id(ray):
    # The positive outer product removes the arbitrary scalar phase. Reduce its
    # 18 integer entries by their common divisor to remove the square magnitude.
    outer = [part for z in ray for t in ray for part in mul(z, conj(t))]
    divisor = gcd(*outer)
    if divisor == 0:
        raise ValueError("zero direction")
    return tuple(n//divisor for n in outer)


def perpendicular(x, y):
    return tuple(conj(sub(mul(x[i], y[j]), mul(x[j], y[i]))) for i, j in [(1,2),(2,0),(0,1)])


def expected_geometry():
    axes = [tuple(ONE if i == j else ZERO for i in range(3)) for j in range(3)]
    # Equivalent to the columns of Renner et al., Appendix F, equation (57).
    fourier = [(ONE,W,W2), (ONE,ONE,ONE), (W2,W,ONE)]
    alice = [axes]
    for flipped in [None, 2, 1, 0]:
        alice.append([tuple(sub(ZERO,z) if i == flipped else z for i,z in enumerate(v)) for v in fourier])
    bob = []
    for i,j in combinations(range(3),2):
        for phase in [ONE,W,W2]:
            plus = [ZERO]*3
            plus[i],plus[j] = ONE,phase
            minus = plus.copy()
            minus[j] = sub(ZERO,phase)
            bob.append([axes[3-i-j],plus,minus])
    return alice, bob


def family_key(bases):
    return sorted(sorted(ray_id(v) for v in base) for base in bases)


def observed_geometry(source):
    def decode(z):
        if type(z) is int:
            return z,0
        (a, extra_real), (extra_imag, b) = z
        if extra_real or extra_imag:
            raise ValueError("input is outside the prescribed number field")
        return a+b, 2*b  # i sqrt(3) = 1 + 2*w
    doc = json.loads(source.read_text())
    if doc.get("number_system") != {"polynomial":[-3,0,1],"bracket":[[1,1],[2,1]]}:
        raise ValueError("wrong coefficient field")
    if doc.get("state") != [[1,0,0],[0,1,0],[0,0,1]]:
        raise ValueError("wrong shared state")
    sides = []
    for side in ("alice","bob"):
        bases = []
        for base in doc[side]:
            rays = []
            for effect in base:
                v = tuple(decode(z) for z in effect["vector"])
                square_norm = sum(mul(z,conj(z))[0] for z in v)
                if effect.get("weight") != [1,square_norm]:
                    raise ValueError("incorrect normalization")
                rays.append(tuple(map(conj, v)) if side=="alice" else v)
            if len(rays)!=3 or any(not orthogonal(x,y) for x,y in combinations(rays,2)):
                raise ValueError("input contains a non-orthogonal triple")
            bases.append(rays)
        sides.append(bases)
    return sides


def calculate(source):
    alice, bob = expected_geometry()
    for original, encoded in zip((alice,bob),observed_geometry(source)):
        if family_key(original)!=family_key(encoded):
            raise ValueError("measurements disagree with the independent phase/sign construction")

    rays = sum(alice, [])
    words = list(product(*[range(i,i+3) for i in range(0,15,3)]))
    all_words = (1<<len(words))-1
    supports = [sum(1<<i for i,word in enumerate(words) if ray in word) for ray in range(15)]

    def hit(v):
        coverage = 0
        for u,support in zip(rays,supports):
            if orthogonal(v,u):
                coverage |= support
        return coverage

    def mask(base):
        result = all_words
        for v in base:
            result &= hit(v)
        return result

    special = {}
    for x,y in combinations(rays,2):
        v = perpendicular(x,y)
        special[ray_id(v)] = v
    # Overapproximate the no-special case by EVERY triple cylinder, without
    # checking geometric realizability of the corresponding Bob basis.
    candidates = {supports[x] & supports[y] & supports[z] for x,y,z in combinations(range(15),3)}
    candidates.discard(0)
    num_cylinders = len(candidates)
    for rid,r in special.items():
        for aid,a in enumerate(rays):
            if rid == ray_id(a):
                candidates.add(hit(r) & supports[aid])
            else:
                v = perpendicular(r,a)
                candidates.add(mask([r,v,perpendicular(r,v)]))
    candidates.discard(0)
    # Larger masks dominate smaller ones in this relaxed search.
    maximal = sorted(m for m in candidates if not any(m!=s and (m|s)==s for s in candidates))
    covering = [[m for m in maximal if (m>>i)&1] for i in range(len(words))]
    ordering = sorted(range(len(words)), key=lambda i:len(covering[i]))

    population = getattr(int, "bit_count", lambda n: bin(n).count("1"))
    @lru_cache(None)
    def can_cover(missing, remaining):
        if not missing:
            return True
        if not remaining:
            return False
        needed = population(missing)
        if all(remaining * population(missing & m) < needed for m in maximal):
            return False
        word = next(i for i in ordering if missing & (1<<i))
        return any(can_cover(missing & ~m, remaining-1) for m in covering[word])

    if can_cover(all_words,8):
        raise ValueError("eight masks cover every word, so this relaxation cannot certify the bound")
    nine = 0
    for base in bob:
        nine |= mask(base)
    if nine != all_words:
        raise ValueError("nine-setting upper witness failed")
    return {"outcome":"nine sufficient and eight projective settings impossible for the fixed model",
            "control_sha256":sha256(source.read_bytes()).hexdigest(), "words":len(words),
            "special_rays":len(special), "ordinary_cylinder_upper_bounds":num_cylinders,
            "maximal_masks_in_relaxation":len(maximal), "eight_mask_cover_exists":False,
            "cached_cover_states":can_cover.cache_info().currsize}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("control",type=Path,help="Path to the kit's control-game.json")
    print(json.dumps(calculate(p.parse_args().control),indent=2))
