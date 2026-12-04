#!/usr/bin/env python3
"""Offline, standard-library certificate generator for PC-322 (Cases 2 and 3).

Starts from the frozen predecessor seed soga-pc322/pair-30.json (verifying its SHA-256),
applies all 24 projective signed coordinate permutations to obtain 477 candidate omitted-ray
sets D in P, recolors each of the 10 Case-2 mixed-anchoring 52-ray hosts using an exact
bitmask DPLL KS-coloring solver, and constructs the 816-coloring shared alphabet library
for all 596 Case-3 all-weak anchor classes.

Requires Python 3.10+ standard library only (no PySAT, no network).
"""
import hashlib
import json
import time
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KIT = ROOT / "pc322-three-outsider-agent-kit"
SEED_PATH = KIT / "soga-pc322" / "pair-30.json"
SEED_SHA256 = "58db600eefbfc213c536412b8ba3fa2c289a5c431afc9df22bf931fbe69c8e70"
CERT_DIR = ROOT / "certificates"


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def ray(v):
    g = gcd(gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    require(g > 0, "Zero vector is not a ray")
    w = tuple(x // g for x in v)
    for x in w:
        if x != 0:
            if x < 0:
                w = tuple(-y for y in w)
            break
    return w


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return ray((
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ))


FRAMES = [
    (perm, (1, s1, s2))
    for perm in permutations(range(3))
    for s1, s2 in product((1, -1), repeat=2)
]


def transform(v, frame):
    perm, signs = frame
    return ray((v[perm[0]] * signs[0], v[perm[1]] * signs[1], v[perm[2]] * signs[2]))


def canonical_set(rays):
    return min(tuple(sorted(transform(v, f) for v in rays)) for f in FRAMES)


def base_rays():
    return sorted({ray(v) for v in product(range(-2, 3), repeat=3) if any(v)})


def build_bitmask_graph(host):
    n = len(host)
    adj = [0] * n
    edges = []
    for i, j in combinations(range(n), 2):
        if dot(host[i], host[j]) == 0:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
            edges.append((i, j))
    triads = []
    for i in range(n):
        for j in range(i + 1, n):
            if not ((adj[i] >> j) & 1):
                continue
            common = adj[i] & adj[j] & ~((1 << (j + 1)) - 1)
            while common:
                bit = common & -common
                common ^= bit
                k = bit.bit_length() - 1
                triads.append((1 << i) | (1 << j) | (1 << k))
    return adj, edges, triads


def solve_ks_coloring(n, adj, triads, present_mask):
    """Exact bitmask DPLL with unit propagation for KS coloring on `present_mask`.
    Returns integer bitmask `ones` if colorable, else None.
    """
    active = [t for t in triads if (t & present_mask) == t]

    def propagate(ones, zeros):
        changed = True
        while changed:
            changed = False
            for m in active:
                if m & ones:
                    continue
                avail = m & ~zeros
                if avail == 0:
                    return None
                if (avail & (avail - 1)) == 0:
                    v = avail.bit_length() - 1
                    ones |= avail
                    nb = adj[v] & present_mask
                    if nb & ones:
                        return None
                    zeros |= nb
                    changed = True
        return ones, zeros

    def dfs(ones, zeros):
        prop = propagate(ones, zeros)
        if prop is None:
            return None
        ones, zeros = prop
        # Pick smallest unsatisfied triad
        best_avail = 0
        best_sz = 10
        for m in active:
            if m & ones:
                continue
            avail = m & ~zeros
            sz = bin(avail).count("1")
            if sz < best_sz:
                best_sz = sz
                best_avail = avail
                if sz == 2:
                    break
        if best_avail == 0:
            return ones
        avail = best_avail
        while avail:
            bit = avail & -avail
            avail ^= bit
            v = bit.bit_length() - 1
            nb = adj[v] & present_mask
            if not (nb & ones):
                res = dfs(ones | bit, zeros | nb)
                if res is not None:
                    return res
            zeros |= bit
            prop2 = propagate(ones, zeros)
            if prop2 is None:
                return None
            ones, zeros = prop2
        return None

    return dfs(0, 0)


def mask_to_sorted_list(m):
    out = []
    while m:
        bit = m & -m
        out.append(bit.bit_length() - 1)
        m ^= bit
    return out


def enumerate_case2_orbits(P):
    P_set = set(P)
    C = sorted({cross(a, b) for a, b in combinations(P, 2)} - P_set)
    triples = set()
    for v in C:
        for p in P:
            if dot(v, p) == 0:
                continue
            u = cross(v, p)
            w = cross(v, u)
            if u in P_set or w in P_set:
                continue
            if sum(1 for q in P if dot(u, q) == 0) != 1:
                continue
            if sum(1 for q in P if dot(w, q) == 0) == 0:
                continue
            triples.add(tuple(sorted((u, v, w))))
    orbits = {}
    for t in sorted(triples):
        c = canonical_set(t)
        orbits.setdefault(c, []).append(t)
    require(len(triples) == 228 and len(orbits) == 10, "Unexpected Case 2 geometry")
    return [(c, len(orbits[c])) for c in sorted(orbits)]


def main():
    t0 = time.time()
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    seed_bytes = SEED_PATH.read_bytes()
    require(hashlib.sha256(seed_bytes).hexdigest() == SEED_SHA256, "Unexpected pair-30.json SHA-256")
    seed = json.loads(seed_bytes)

    P = base_rays()
    require(len(P) == 49, "Unexpected alphabet size")
    P_idx = {v: i for i, v in enumerate(P)}
    src_base = [tuple(v) for v in seed["rays"][:49]]

    # Collect 477 distinct omitted-ray masks D in P AND all 816 transported (D, ones) colorings on P
    candidate_cut_masks = set()
    case3_pair_set = set()
    for f in FRAMES:
        remap = [P_idx[transform(v, f)] for v in src_base]
        for row in seed["cuts"]:
            exc = tuple(sorted(remap[j - 1] for j in row["exclude"] if j <= 49))
            ones = tuple(sorted(remap[j - 1] for j in row["ones"] if j <= 49))
            m = 0
            for i in exc:
                m |= 1 << i
            candidate_cut_masks.add(m)
            case3_pair_set.add((exc, ones))

    ordered_cut_masks = sorted(
        candidate_cut_masks,
        key=lambda m: (bin(m).count("1"), mask_to_sorted_list(m)),
    )
    print(f"Loaded seed pair-30.json (SHA-256 verified): {len(ordered_cut_masks)} distinct alphabet cuts, "
          f"{len(case3_pair_set)} transported (D, ones) colorings on P.")

    # Generate all 10 Case-2 host certificates
    orbits = enumerate_case2_orbits(P)
    full52 = (1 << 52) - 1
    for idx, (ext, orbit_size) in enumerate(orbits, 1):
        host = P + list(ext)
        adj, edges, triads = build_bitmask_graph(host)
        anchor_counts = [sum(1 for q in P if dot(x, q) == 0) for x in ext]
        weak_count = sum(1 for a in anchor_counts if a == 1)
        cuts = []
        for dmask in ordered_cut_masks:
            ones_mask = solve_ks_coloring(52, adj, triads, full52 & ~dmask)
            if ones_mask is not None:
                cuts.append([mask_to_sorted_list(dmask), mask_to_sorted_list(ones_mask)])
        cert = {
            "case": "case2-mixed-anchoring-triad",
            "class_index": idx,
            "orbit_size": orbit_size,
            "weak_count": weak_count,
            "anchor_counts": anchor_counts,
            "host": [list(v) for v in host],
            "limit": 30,
            "forced": [49, 50, 51],
            "cuts": cuts,
        }
        out_path = CERT_DIR / f"case2-host-{idx:02d}.json"
        out_path.write_text(json.dumps(cert, separators=(",", ":")) + "\n")
        print(f"  Wrote {out_path.name}: weak={weak_count}, orbit={orbit_size}, "
              f"edges={len(edges)}, triads={len(triads)}, cuts={len(cuts)}")

    # Generate Case-3 shared alphabet certificate (816 explicit colorings of P \ D)
    case3_cuts = [
        [list(exc), list(ones)]
        for exc, ones in sorted(case3_pair_set, key=lambda p: (len(p[0]), p[0], p[1]))
    ]
    case3_cert = {
        "case": "case3-all-weak-anchor-library",
        "alphabet": [list(v) for v in P],
        "limit": 30,
        "alphabet_budget": 27,
        "forced_anchors": 3,
        "unforced_alphabet_budget": 24,
        "source_seed_sha256": SEED_SHA256,
        "cuts": case3_cuts,
    }
    c3_path = CERT_DIR / "case3-alphabet-cuts.json"
    c3_path.write_text(json.dumps(case3_cert, separators=(",", ":")) + "\n")
    print(f"  Wrote {c3_path.name}: {len(case3_cuts)} colorings covering {len(ordered_cut_masks)} distinct cuts on P.")
    print(f"Generation complete in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
