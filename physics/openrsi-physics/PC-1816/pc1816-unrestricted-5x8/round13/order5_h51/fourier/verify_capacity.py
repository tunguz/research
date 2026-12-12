#!/usr/bin/env python3
"""Exclude seven settings on the closed 1/1100 Fourier neighbourhood on both sheets."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import isqrt
from capacity_box import PRIOR, exact, require, corner_obstructions

CENTER = tuple(F(n, 10**7) for n in (4142136, 3178372, 4142136))
RADIUS = F(1, 1100)
DATA = PRIOR / "certs/cert_h51_f3_allstate_r11.json.gz"
size = getattr(int, "bit_count", lambda n: bin(n).count("1"))


def load_data():
    require(sha256(DATA.read_bytes()).hexdigest() ==
            "4f8b054c7fa70b5f3a3b96b173de48094afff7b9724e871b5a0cdeae961394be",
            "wrong Fourier certificate")
    doc = exact.load_exact_json_gz(str(DATA))
    old_box = doc["allstate_4d_box"]
    require(tuple(F(x, old_box["center_den"]) for x in old_box["center_num"]) == CENTER
            and F(old_box["rho_num"], old_box["rho_den"]) == F(1, 100000),
            "historical Fourier box differs")
    scale = 10**12
    root2, root3 = (isqrt(n*scale**2) for n in (2, 3))
    # sqrt(2)-1 and sqrt(3)-sqrt(2) give the exact Fourier half-angles.
    t1 = (F(root2, scale)-1, F(root2+1, scale)-1)
    t2 = (F(root3-root2-1, scale), F(root3-root2+1, scale))
    require(all(abs(y-x) < F(1, 10**7) for x, interval in zip(CENTER, (t1, t2, t1))
                for y in interval), "exact Fourier coordinates outside centre tolerance")
    words = [(a, *b[k:], *b[:k]) for a, b in doc["Q_seeds"] for k in range(5)]
    require(doc["fam"] == "H_5_1" and len(set(words)) == 25 and
            words == [exact.req_word6(w) for w in doc["Q_words"]], "word orbit mismatch")
    return doc, words


def admissible_sets(forbidden, n):
    conflicts = [[] for _ in range(n)]
    for mask in forbidden:
        for i in range(n):
            if mask >> i & 1:
                conflicts[i].append(mask ^ (1 << i))

    def extend(prefix, candidates):
        if not candidates:
            yield prefix
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            larger = prefix | bit
            extensions = candidates
            for i in range(bit.bit_length(), n):
                if extensions >> i & 1 and any(c & larger == c for c in conflicts[i]):
                    extensions ^= 1 << i
            yield from extend(larger, extensions)

    # Every maximal admissible set is visited by inserting its elements in order.
    maximal = []
    for mask in sorted(extend(0, (1 << n)-1), key=size, reverse=True):
        if not any(other & mask == mask for other in maximal):
            maximal.append(mask)
    return maximal


def can_cover(sets, n, limit):
    by_word = [[s for s in sets if s >> i & 1] for i in range(n)]

    @lru_cache(None)
    def search(remaining, k):
        if not remaining:
            return True
        if not k or size(remaining) > k*max(size(remaining & s) for s in sets):
            return False
        word = min((i for i in range(n) if remaining >> i & 1), key=lambda i: len(by_word[i]))
        return any(search(new, k-1) for new in sorted({remaining & ~s for s in by_word[word]}, key=size))

    return search((1 << n)-1, limit)


def main():
    # Four words split into two incompatible pairs give a direct check of both answers.
    toy = admissible_sets({0b0011, 0b1100}, 4)
    require(set(toy) == {5, 6, 9, 10} and can_cover(toy, 4, 2) and not can_cover(toy, 4, 1),
            "cover control failed")
    doc, words = load_data()
    root = tuple((x-RADIUS, x+RADIUS) for x in CENTER) + ((1-RADIUS, F(1)),)
    for sign in (1, -1):
        counts = []
        for side0, side1 in product((0, 1), repeat=2):
            bounds = list(root)
            for axis, side in enumerate((side0, side1)):
                lo, hi = bounds[axis]
                mid = (lo+hi)/2
                bounds[axis] = (mid, hi) if side else (lo, mid)
            forbidden = corner_obstructions(tuple(bounds), sign, doc, words)
            maximal = admissible_sets(forbidden, len(words))
            require(not can_cover(maximal, len(words), 7), f"seven-cover survives in {sign, side0, side1}")
            counts.append(len(forbidden))
        print(f"Sheet {sign:+}: forbidden word subsets on the four cells {counts}.", flush=True)
    print("Verified the all-state 1/1100 Fourier neighbourhood for all finite Bob POVMs.")


if __name__ == "__main__":
    main()
