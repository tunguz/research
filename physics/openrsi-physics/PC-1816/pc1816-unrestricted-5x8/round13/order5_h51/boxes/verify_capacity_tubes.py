#!/usr/bin/env python3
"""Check a C5-invariant weighted-word obstruction in each certified H51 box."""
from fractions import Fraction as F
from itertools import combinations
import gzip
import json
from math import isqrt

from verify_allstate_tubes import HERE, kernel, case_geometry, WORDS


def possible_triples(centres, errors):
    rays = sum((list(b) for b in centres), [])
    eta = sum((list(b) for b in errors), [])
    sup = [kernel.isqrt_ceil(sum(kernel.zi_norm2(x) for x in v)) for v in rays]
    possible = set()
    for i, j, k in combinations(range(18), 3):
        det = kernel.zi_vec_dot(rays[i], kernel.zi_cross_conj(rays[j], rays[k]))
        lb = F(isqrt(kernel.zi_norm2(det)), sup[i] * sup[j] * sup[k])
        ub = (1 + eta[i]) * (1 + eta[j]) * (1 + eta[k]) - 1
        if lb <= ub:
            possible.add((i, j, k))
    # Each pair must stay independent throughout the box. At least one
    # uniformly independent triple containing that pair is sufficient.
    for i, j in combinations(range(18), 2):
        if all(tuple(sorted((i, j, k))) in possible for k in range(18) if k not in (i, j)):
            raise ValueError("undetermined pair independence")
    return possible


def masks_for(words, possible):
    hit = [sum(1 << j for j, w in enumerate(words) if w[i // 3] == i % 3) for i in range(18)]
    edges = {}
    for i, j in combinations(range(18), 2):
        mask = hit[i] | hit[j]
        for k in range(18):
            if tuple(sorted((i, j, k))) in possible:
                mask |= hit[k]
        edges[i, j] = mask
    return hit, edges


def supports(T, masks):
    hit, edges = masks
    planes = [i for i, m in enumerate(hit) if (m & T) == T]
    lines = [
        pair for pair, m in edges.items() if (m & T) == T and all(i not in planes for i in pair)
    ]
    return planes, lines


def rank_short(planes, lines):
    if not planes and len(lines) < 3:
        return True
    common = set(planes) if len(planes) == 1 else set(range(18)) if not planes else set()
    for p in lines:
        common.intersection_update(p)
    return bool(common)


def rotate(T):
    # The words are stored in consecutive C5 orbits of left rotations.
    return sum(1 << (5 * (i // 5) + (i + 1) % 5) for i in range(T.bit_length()) if T >> i & 1)


def max_admissible_weight(weights, forbidden):
    n = len(weights)
    strips = [[] for i in range(n)]
    for T in forbidden:
        for i in range(n):
            if T >> i & 1:
                strips[i].append(T ^ (1 << i))
    best = 0

    def grow(S, A, value):
        nonlocal best
        if value > best:
            best = value
        while A:
            bit = A & -A
            A ^= bit
            i = bit.bit_length() - 1
            ns = S | bit
            allowed = A
            remaining = A
            while remaining:
                b = remaining & -remaining
                remaining ^= b
                if any(c & ns == c for c in strips[b.bit_length() - 1]):
                    allowed ^= b
            grow(ns, allowed, value + weights[i])

    grow(0, (1 << n) - 1, 0)
    return best


def verify(doc, case):
    radius = F(doc["radius"])
    if radius <= 0:
        raise ValueError("invalid radius")
    ctrs, es = case_geometry(case["unitary"], radius)
    words = []
    for seed in doc["orbit_seeds"]:
        if len(seed) != 6 or any(type(a) is not int or a not in (0, 1, 2) for a in seed):
            raise ValueError("invalid seed word")
        a, *tail = seed
        words.extend(tuple([a] + tail[k:] + tail[:k]) for k in range(5))
    if len(set(words)) != len(words):
        raise ValueError("overlapping word orbits")
    masks = masks_for(words, possible_triples(ctrs, es))
    pool = []
    for w, h in doc["cuts"]:
        if len(w) != 6 or any(type(x) is not int or not 0 <= x < 3 for x in w):
            raise ValueError("invalid cut word")
        if len(h) != 9 or any(type(x) is not int for x in h):
            raise ValueError("invalid integer form")
        H = kernel.unpack_herm_zi(h)
        if not all(
            kernel.verify_plane_perturbed_zi(H, ctrs[i][j], es[i][j]) for i, j in enumerate(w)
        ):
            raise ValueError("word dual fails")
        pool.append(h)
    forbidden = set()
    for T, terms in doc["obstructions"]:
        if type(T) is not int or T <= 0 or T >= 1 << len(words):
            raise ValueError("bad word subset")
        planes, lines = supports(T, masks)
        if terms is None:
            if not rank_short(planes, lines):
                raise ValueError("rank obstruction fails")
        else:
            if not terms or any(
                type(i) is not int or type(n) is not int or n <= 0 or not 0 <= i < len(pool)
                for i, n in terms
            ):
                raise ValueError("invalid dual mixture")
            h = [-sum(n * pool[i][j] for i, n in terms) for j in range(9)]
            H = kernel.unpack_herm_zi(h)
            for i in planes:
                b, j = divmod(i, 3)
                if not kernel.verify_plane_perturbed_zi(H, ctrs[b][j], es[b][j]):
                    raise ValueError("target plane fails")
            for i, j in lines:
                b, x = divmod(i, 3)
                c, y = divmod(j, 3)
                if not kernel.verify_line_perturbed_zi(
                    H, ctrs[b][x], es[b][x], ctrs[c][y], es[c][y]
                ):
                    raise ValueError("target line fails")
        for _ in range(5):
            forbidden.add(T)
            T = rotate(T)
    mult = doc["orbit_weights"]
    if len(mult) * 5 != len(words) or any(type(n) is not int or n < 0 for n in mult):
        raise ValueError("invalid orbit weights")
    weights = [v for v in mult for _ in range(5)]
    capacity = max_admissible_weight(weights, forbidden)
    if not 7 * capacity < sum(weights):
        raise ValueError("seven settings could cover the weight")
    return len(forbidden), capacity


def main():
    cases = {c["label"]: c for c in json.loads((HERE.parent / "points/inputs.json").read_text())}
    docs = json.loads(gzip.decompress((HERE / "capacity_tubes.json.gz").read_bytes()))
    if len({d["label"] for d in docs}) != len(docs):
        raise ValueError("duplicate case")
    checks = [verify(d, cases[d["label"]]) for d in docs]
    print(
        json.dumps(
            {
                "weighted_all_state_neighbourhoods": len(docs),
                "rotated_forbidden_subsets": sum(n for n, _ in checks),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
