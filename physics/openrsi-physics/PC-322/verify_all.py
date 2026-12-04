#!/usr/bin/env python3
"""Independent, offline, standard-library verifier for PC-322 (three-outsider exclusion).

Proves:
  Theorem. No vertex-critical real Kochen-Specker set of at most 30 rays has
  exact count 3 of rays outside the 49-ray Conway-Kochen alphabet P.
  Corollary. Every real Kochen-Specker set (critical or not) of at most 30 rays
  has at least 4 rays outside every orthogonal image O(P) of P.

Uses only the Python standard library (Python 3.9+ supported; tested on 3.12).
Never relies on Python `assert` (safe under `python3 -O -EB verify_all.py`).
Reconstructs P, the symmetry group G, the 300-ray anchored pool C, all incidence
graphs, all four three-outsider cases (Cases 0, 1, 2, 3), Soga's <=30 predecessor
exclusion (0, 1, 2 outsiders), and the exact Q(sqrt(d)) algebraic root tests &
census independently from scratch.
"""
import hashlib
import json
import platform
import sys
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent
KIT = ROOT / "pc322-three-outsider-agent-kit"
SOGA_DIR = KIT / "soga-pc322"
PILOT_DIR = KIT / "kochen-specker-three-outsiders"
CERT_DIR = ROOT / "certificates"


def require(condition, message):
    if not condition:
        raise ValueError(f"VERIFICATION FAILED: {message}")


def ray(v):
    g = gcd(gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    require(g > 0, "Zero vector does not represent a projective ray")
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


def build_frames():
    """Return the 24 projective signed coordinate permutations (O_h / {+-I})."""
    frames = []
    for perm in permutations(range(3)):
        for s1, s2 in product((1, -1), repeat=2):
            frames.append((perm, (1, s1, s2)))
    require(len(frames) == 24, "Expected 24 projective signed coordinate permutations")
    return frames


FRAMES = build_frames()


def transform(v, frame):
    perm, signs = frame
    return ray((v[perm[0]] * signs[0], v[perm[1]] * signs[1], v[perm[2]] * signs[2]))


def canonical_set(rays):
    return min(tuple(sorted(transform(v, f) for v in rays)) for f in FRAMES)


def build_clauses(host):
    """Exact orthogonal pairs and complete orthogonal triples from integer dot products."""
    n = len(host)
    edges = {
        (i, j)
        for i, j in combinations(range(n), 2)
        if dot(host[i], host[j]) == 0
    }
    triads = [
        t
        for t in combinations(range(n), 3)
        if (t[0], t[1]) in edges and (t[0], t[2]) in edges and (t[1], t[2]) in edges
    ]
    return edges, triads


def can_hit_within(cuts, budget):
    """Exact hitting-set solver: returns (possible, visited_subproblems).

    Determines whether there exists a subset H of size <= budget intersecting every
    nonempty cut in `cuts`. Soundness:
      1. Removing supersets preserves the exact set of hitting sets.
      2. Any greedy family of pairwise disjoint cuts gives a strict lower bound on |H|.
      3. Branching on every element of the first unhit cut is complete.
    """
    ordered = sorted(set(cuts), key=lambda c: (len(c), tuple(sorted(c))))
    minimal = []
    for c in ordered:
        if not any(s <= c for s in minimal):
            minimal.append(c)
    masks = tuple(sum(1 << v for v in c) for c in minimal)

    @lru_cache(None)
    def search(family, remaining):
        if remaining < 0:
            return False
        if not family:
            return True
        used = 0
        lower_bound = 0
        for mask in family:
            if not (mask & used):
                used |= mask
                lower_bound += 1
                if lower_bound > remaining:
                    return False
        choices = family[0]
        while choices:
            bit = choices & -choices
            choices ^= bit
            residual = tuple(mask for mask in family if not (mask & bit))
            if search(residual, remaining - 1):
                return True
        return False

    possible = search(masks, budget)
    return possible, search.cache_info().currsize


def verify_alphabet_and_symmetries():
    """Construct P (49 rays), verify G (24 orthogonal symmetries), and construct C (300 rays) two ways."""
    P = sorted({ray(v) for v in product(range(-2, 3), repeat=3) if any(v)})
    P_set = set(P)
    require(len(P) == 49, f"Expected 49 alphabet rays, got {len(P)}")

    # Verify every frame in FRAMES is orthogonal and maps P bijectively onto P
    for perm, signs in FRAMES:
        mat = [[0, 0, 0] for _ in range(3)]
        for row in range(3):
            mat[row][perm[row]] = signs[row]
        for r1 in range(3):
            for r2 in range(3):
                dp = sum(mat[r1][k] * mat[r2][k] for k in range(3))
                require(dp == (1 if r1 == r2 else 0), "Non-orthogonal symmetry matrix")
        img = {transform(v, (perm, signs)) for v in P}
        require(img == P_set, "Symmetry does not preserve alphabet P")

    # Construct C via pairwise cross products
    C_cross = sorted({cross(a, b) for a, b in combinations(P, 2)} - P_set)
    require(len(C_cross) == 300, f"Expected 300 anchored exterior rays, got {len(C_cross)}")

    # Independent cross-check of C via height-bounded primitive integer scan (height 3..8)
    # Any cross product of two vectors in {-2..2}^3 has coordinate magnitudes <= 2*2 + 2*2 = 8.
    C_scan = set()
    for a in range(0, 9):
        for b in range(-8, 9):
            for c in range(-8, 9):
                if a == 0 and b == 0 and c == 0:
                    continue
                if max(abs(a), abs(b), abs(c)) <= 2:
                    continue
                # Sign-normalized: first nonzero coordinate positive
                if a == 0 and (b < 0 or (b == 0 and c < 0)):
                    continue
                if gcd(gcd(a, abs(b)), abs(c)) != 1:
                    continue
                v = (a, b, c)
                # Keep if orthogonal to >= 2 rays in P
                cnt = 0
                for p in P:
                    if dot(v, p) == 0:
                        cnt += 1
                        if cnt >= 2:
                            C_scan.add(v)
                            break
    require(sorted(C_scan) == C_cross, "Height-bounded scan of C disagreed with cross-product pool")

    # Verify no ray in C has >= 3 internal neighbors AND an internal orthogonal pair
    A_C = {x: {p for p in P if dot(x, p) == 0} for x in C_cross}
    inner_triad = {
        x: any(dot(a, b) == 0 for a, b in combinations(A_C[x], 2))
        for x in C_cross
    }
    require(
        not any(len(A_C[x]) >= 3 and inner_triad[x] for x in C_cross),
        "Found an isolated anchored exterior ray passing criticality conditions",
    )
    return P, C_cross, A_C, inner_triad


def verify_predecessor_le30(P, C, A_C, inner_triad):
    """Independently verify Soga's <=30 exclusion for 0, 1, and 2 outsiders (pair-30.json)."""
    t0 = time.time()
    # 1 outsider: already excluded above (no x in C with |A(x)|>=3 and inner triad).
    # 2 outsiders: enumerate all unordered pairs in C passing criticality necessary conditions.
    pairs = set()
    for a, b in combinations(C, 2):
        edge = int(dot(a, b) == 0)
        if all(
            len(A_C[v]) + edge >= 3 and (inner_triad[v] or (edge and bool(A_C[a] & A_C[b])))
            for v in (a, b)
        ):
            pairs.add(tuple(sorted((a, b))))
    orbits = sorted({canonical_set(pair) for pair in pairs})
    require(len(pairs) == 24 and len(orbits) == 1, "Unexpected 2-outsider geometry")

    path = SOGA_DIR / "pair-30.json"
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    require(
        sha == "58db600eefbfc213c536412b8ba3fa2c289a5c431afc9df22bf931fbe69c8e70",
        "Unexpected SHA-256 for soga-pc322/pair-30.json",
    )
    data = json.loads(raw)
    host = [tuple(v) for v in data["rays"]]
    require(len(host) == 51 and set(host[:49]) == set(P), "Unexpected 51-ray host in pair-30.json")
    rep_pair = tuple(sorted(host[49:]))
    require(canonical_set(rep_pair) == orbits[0], "pair-30.json pair does not match 2-outsider orbit")
    require(data["bound"] == 30 and data["forced"] == [], "Unexpected bound/forced in pair-30.json")

    edges, triads = build_clauses(host)
    require((len(edges), len(triads)) == (145, 27), "Unexpected edge/triad counts in 51-ray host")
    cuts = []
    for idx, row in enumerate(data["cuts"]):
        exc = frozenset(i - 1 for i in row["exclude"])
        ones = frozenset(i - 1 for i in row["ones"])
        require(exc <= set(range(51)) and ones <= set(range(51)) - exc, f"Invalid indices in pair-30 cut {idx}")
        require(all(not (set(e) <= ones) for e in edges), f"Invalid pair in pair-30 cut {idx}")
        require(
            all(len(set(t) & ones) == 1 for t in triads if not (set(t) & exc)),
            f"Invalid triad in pair-30 cut {idx}",
        )
        cuts.append(exc)
    possible, visited = can_hit_within(cuts, budget=30)
    require(not possible, "A <=30-ray subset survived pair-30.json cuts")
    return {
        "two_outsider_pairs": len(pairs),
        "two_outsider_orbits": len(orbits),
        "pair30_cuts": len(cuts),
        "pair30_states": visited,
        "elapsed": time.time() - t0,
    }


def verify_52_host_cert(host, cert, expected_forced=(49, 50, 51), budget=27):
    """Validate a 52-ray host exclusion certificate from scratch."""
    require([tuple(v) for v in cert["host"]] == host, "Certificate host coordinates mismatch")
    require(cert["limit"] == 30 and tuple(cert["forced"]) == expected_forced, "Invalid limit/forced")
    edges, triads = build_clauses(host)
    cuts = []
    for idx, (excluded, color_one) in enumerate(cert["cuts"]):
        require(
            all(type(i) is int for i in excluded) and all(type(i) is int for i in color_one),
            f"Non-integer ray index in cut {idx}",
        )
        cut = frozenset(excluded)
        ones = frozenset(color_one)
        require(cut <= set(range(49)), f"Cut {idx} excludes ray outside P")
        require(ones <= set(range(52)) - cut, f"Cut {idx} colors an absent ray")
        require(all(not (set(e) <= ones) for e in edges), f"Pair violation in cut {idx}")
        require(
            all(len(set(t) & ones) == 1 for t in triads if not (set(t) & cut)),
            f"Triad violation in cut {idx}",
        )
        cuts.append(cut)
    possible, visited = can_hit_within(cuts, budget=budget)
    require(not possible, f"Hitting set of size <= {budget} survives certificate!")
    return len(edges), len(triads), len(cuts), visited


def verify_case0(P, C, A_C):
    """Case 0: all three outsiders anchored (replays original pilot host-1.json and host-2.json)."""
    t0 = time.time()
    ext_nb = {u: {v for v in C if dot(u, v) == 0} for u in C}
    # Every 3-vertex graph with no isolated vertices contains a spanning wedge.
    wedges = {
        tuple(sorted((u, v, w)))
        for u, ns in ext_nb.items()
        for v, w in combinations(ns, 2)
    }

    def eligible(u, triple):
        nb = A_C[u] | (set(triple) & ext_nb[u])
        return len(nb) >= 3 and any(dot(a, b) == 0 for a, b in combinations(nb, 2))

    eligible_triples = {t for t in wedges if all(eligible(u, t) for u in t)}
    orbits = {}
    for t in sorted(eligible_triples):
        orbits.setdefault(canonical_set(t), []).append(t)
    reps = sorted(orbits.keys())
    require(len(wedges) == 1332 and len(eligible_triples) == 48 and len(reps) == 2, "Unexpected Case 0 geometry")
    require(sum(len(v) for v in orbits.values()) == 48, "Case 0 orbit partition incomplete")

    rows = []
    for idx, ext in enumerate(reps, 1):
        cert_path = PILOT_DIR / f"host-{idx}.json"
        cert = json.loads(cert_path.read_text())
        edges_n, triads_n, cuts_n, states_n = verify_52_host_cert(P + list(ext), cert)
        rows.append({
            "index": idx,
            "file": cert_path.name,
            "exterior": ext,
            "orbit_size": len(orbits[ext]),
            "edges": edges_n,
            "triads": triads_n,
            "cuts": cuts_n,
            "states": states_n,
        })
    return {
        "wedges": len(wedges),
        "eligible": len(eligible_triples),
        "orbits": len(reps),
        "hosts": rows,
        "elapsed": time.time() - t0,
    }


def verify_case1(P, C, A_C):
    """Case 1: exterior path v - u - w (v not perp w, u weak, v,w in C). Certifies 0 survivors."""
    t0 = time.time()
    P_set = set(P)
    total_pairs = 0
    perp_pairs = 0
    nonperp_pairs = 0
    rejects = Counter()
    survivors = []

    for v, w in combinations(C, 2):
        total_pairs += 1
        if dot(v, w) == 0:
            perp_pairs += 1
            continue
        nonperp_pairs += 1
        u = cross(v, w)
        if u in P_set:
            rejects["u_in_P"] += 1
            continue
        A_u = {p for p in P if dot(u, p) == 0}
        if len(A_u) == 0:
            rejects["|A(u)|=0 (deg(u)=2)"] += 1
            continue
        if len(A_u) >= 2:
            rejects["|A(u)|>=2 (anchored, in Case 0)"] += 1
            continue
        # Here |A(u)| == 1, so u is weak and deg(u)=3, deg(v)>=3, deg(w)>=3 in P union {u,v,w}.
        nb = {
            u: A_u | {v, w},
            v: A_C[v] | {u},
            w: A_C[w] | {u},
        }
        if not all(len(nb[x]) >= 3 for x in (u, v, w)):
            rejects["deg<3"] += 1
            continue
        has_triad = {
            x: any(dot(a, b) == 0 for a, b in combinations(nb[x], 2))
            for x in (u, v, w)
        }
        if not all(has_triad.values()):
            rejects["no_complete_triple_in_host"] += 1
            continue
        survivors.append((u, v, w))

    require(total_pairs == 44850 and perp_pairs == 468 and nonperp_pairs == 44382, "Unexpected Case 1 pair counts")
    require(sum(rejects.values()) == nonperp_pairs and len(survivors) == 0, "Unexpected Case 1 survivor!")
    return {
        "total_pairs": total_pairs,
        "perp_pairs": perp_pairs,
        "nonperp_pairs": nonperp_pairs,
        "rejects": dict(sorted(rejects.items())),
        "survivors": len(survivors),
        "elapsed": time.time() - t0,
    }


def verify_case2(P, C):
    """Case 2: mixed-anchoring orthogonal triples (1 or 2 weak outsiders)."""
    t0 = time.time()
    P_set = set(P)
    rejects = Counter()
    ordered_hits = 0
    triples = set()

    for v in C:
        for p in P:
            if dot(v, p) == 0:
                rejects["v_perp_p (forces w=p in P)"] += 1
                continue
            u = cross(v, p)
            w = cross(v, u)
            require(dot(u, v) == 0 and dot(v, w) == 0 and dot(w, u) == 0, "Non-orthogonal Case 2 triad")
            if u in P_set:
                rejects["u_in_P"] += 1
                continue
            if w in P_set:
                rejects["w_in_P"] += 1
                continue
            A_u = [q for q in P if dot(u, q) == 0]
            if len(A_u) != 1:
                rejects["|A(u)|>=2 (u anchored)"] += 1
                continue
            A_w = [q for q in P if dot(w, q) == 0]
            if len(A_w) == 0:
                rejects["|A(w)|=0 (deg(w)=2)"] += 1
                continue
            ordered_hits += 1
            triples.add(tuple(sorted((u, v, w))))

    require(sum(rejects.values()) + ordered_hits == len(C) * len(P), "Case 2 count mismatch")
    require(ordered_hits == 456 and len(triples) == 228, "Unexpected Case 2 triple count")

    orbits = {}
    for t in sorted(triples):
        orbits.setdefault(canonical_set(t), []).append(t)
    reps = sorted(orbits.keys())
    require(len(reps) == 10 and sum(len(v) for v in orbits.values()) == 228, "Unexpected Case 2 orbits")

    weak_dist = Counter()
    rows = []
    for idx, ext in enumerate(reps, 1):
        ac = tuple(sum(1 for q in P if dot(x, q) == 0) for x in ext)
        n_weak = sum(1 for a in ac if a == 1)
        weak_dist[n_weak] += 1
        cert_path = CERT_DIR / f"case2-host-{idx:02d}.json"
        cert = json.loads(cert_path.read_text())
        edges_n, triads_n, cuts_n, states_n = verify_52_host_cert(P + list(ext), cert)
        rows.append({
            "index": idx,
            "file": cert_path.name,
            "exterior": ext,
            "orbit_size": len(orbits[ext]),
            "weak_count": n_weak,
            "anchor_counts": ac,
            "edges": edges_n,
            "triads": triads_n,
            "cuts": cuts_n,
            "states": states_n,
        })
    require(dict(weak_dist) == {1: 3, 2: 7}, "Unexpected Case 2 weak-count split")
    return {
        "vp_pairs": len(C) * len(P),
        "rejects": dict(sorted(rejects.items())),
        "ordered_hits": ordered_hits,
        "distinct_triples": len(triples),
        "orbits": len(reps),
        "weak_split": dict(sorted(weak_dist.items())),
        "hosts": rows,
        "elapsed": time.time() - t0,
    }


def verify_case3_boolean(P):
    """Case 3 (Primary Proof): Boolean anchor-triple exclusion across all 596 G-orbits."""
    t0 = time.time()
    P_idx = {v: i for i, v in enumerate(P)}
    edges, triads = build_clauses(P)
    require((len(edges), len(triads)) == (138, 26), "Unexpected edge/triad count in P")

    # Enumerate all 12,596 pairwise non-orthogonal anchor triples and partition into 596 G-orbits
    orth = [[dot(a, b) == 0 for b in P] for a in P]
    nonorth = [
        (P[i], P[j], P[k])
        for i, j, k in combinations(range(49), 3)
        if not orth[i][j] and not orth[i][k] and not orth[j][k]
    ]
    orbits = {}
    for tri in nonorth:
        orbits.setdefault(canonical_set(tri), []).append(tri)
    reps = sorted(orbits.keys())
    require(len(nonorth) == 12596 and len(reps) == 596, "Unexpected Case 3 anchor triple counts")
    require(sum(len(v) for v in orbits.values()) == 12596, "Case 3 orbit partition incomplete")

    # Load and independently validate all 816 explicit colorings of P \ D
    cert_path = CERT_DIR / "case3-alphabet-cuts.json"
    cert = json.loads(cert_path.read_text())
    require([tuple(v) for v in cert["alphabet"]] == P, "Case 3 certificate alphabet mismatch")
    require(cert["limit"] == 30 and cert["unforced_alphabet_budget"] == 24, "Invalid Case 3 budget metadata")

    cut_to_ones = {}
    total_colorings = 0
    for idx, (excluded, color_one) in enumerate(cert["cuts"]):
        require(
            all(type(i) is int for i in excluded) and all(type(i) is int for i in color_one),
            f"Non-integer index in Case 3 coloring {idx}",
        )
        cut = frozenset(excluded)
        ones = frozenset(color_one)
        require(cut <= set(range(49)), f"Case 3 cut {idx} outside P")
        require(ones <= set(range(49)) - cut, f"Case 3 coloring {idx} colors an absent ray")
        require(all(not (set(e) <= ones) for e in edges), f"Pair violation in Case 3 coloring {idx}")
        require(
            all(len(set(t) & ones) == 1 for t in triads if not (set(t) & cut)),
            f"Triad violation in Case 3 coloring {idx}",
        )
        cut_to_ones.setdefault(cut, []).append(ones)
        total_colorings += 1

    cut_items = list(cut_to_ones.items())

    # Exclude every single one of the 596 anchor orbit representatives!
    max_states = 0
    total_states = 0
    min_cuts = 10**9
    max_cuts = 0
    for p, q, r in reps:
        anchors = {P_idx[p], P_idx[q], P_idx[r]}
        valid_cuts = [
            cut
            for cut, ones_list in cut_items
            if cut.isdisjoint(anchors) and any(not (anchors <= ones) for ones in ones_list)
        ]
        possible, visited = can_hit_within(valid_cuts, budget=24)
        require(not possible, f"Case 3 Boolean anchor class {(p, q, r)} survived at budget 24!")
        max_states = max(max_states, visited)
        total_states += visited
        min_cuts = min(min_cuts, len(valid_cuts))
        max_cuts = max(max_cuts, len(valid_cuts))

    return {
        "total_triples": 49 * 48 * 47 // 6,
        "nonorth_triples": len(nonorth),
        "anchor_orbits": len(reps),
        "cert_file": cert_path.name,
        "validated_colorings": total_colorings,
        "distinct_cuts": len(cut_to_ones),
        "min_applicable_cuts": min_cuts,
        "max_applicable_cuts": max_cuts,
        "max_states": max_states,
        "total_states": total_states,
        "elapsed": time.time() - t0,
        "reps": reps,
        "orbit_sizes": {k: len(v) for k, v in orbits.items()},
    }


# --- Exact Q(sqrt(d)) algebraic root solver for Case 3 tests & geometric census ---

def sqfree_decomp(n):
    k, d = 1, n
    while d % 4 == 0:
        d //= 4
        k *= 2
    f = 3
    while f * f <= d:
        while d % (f * f) == 0:
            d //= f * f
            k *= f
        f += 2
    return k, d


def q_mul(x, y, d):
    return (x[0] * y[0] + d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q_zero(x):
    return x[0] == 0 and x[1] == 0


def v_dot(u, v, d):
    s = (0, 0)
    for ui, vi in zip(u, v):
        s = q_add(s, q_mul(ui, vi, d))
    return s


def v_dot_int(u, p):
    return (
        u[0][0] * p[0] + u[1][0] * p[1] + u[2][0] * p[2],
        u[0][1] * p[0] + u[1][1] * p[1] + u[2][1] * p[2],
    )


def v_cross(u, v, d):
    return (
        q_sub(q_mul(u[1], v[2], d), q_mul(u[2], v[1], d)),
        q_sub(q_mul(u[2], v[0], d), q_mul(u[0], v[2], d)),
        q_sub(q_mul(u[0], v[1], d), q_mul(u[1], v[0], d)),
    )


def v_reduce(u):
    g = 0
    for a, b in u:
        g = gcd(g, abs(a))
        g = gcd(g, abs(b))
    return tuple((a // g, b // g) for a, b in u) if g > 1 else u


def v_canon(u, d):
    first = next((c for c in u if not q_zero(c)), None)
    require(first is not None, "Zero vector in v_canon")
    a, b = first
    norm = a * a - d * b * b
    require(norm != 0, "Zero field norm in Q(sqrt(d))")
    conj = (a, -b)
    out = []
    for c in u:
        pr = q_mul(c, conj, d)
        out.append((Fraction(pr[0], norm), Fraction(pr[1], norm)))
    return tuple(out)


def transform_canon(cvec, frame, d):
    perm, signs = frame
    w = tuple((cvec[perm[i]][0] * signs[i], cvec[perm[i]][1] * signs[i]) for i in range(3))
    first = next(c for c in w if c[0] != 0 or c[1] != 0)
    a, b = first
    norm = a * a - d * b * b
    return tuple(((x * a - d * y * b) / norm, (y * a - x * b) / norm) for x, y in w)


def perp_basis(p):
    p0, p1, p2 = p
    if p0 != 0:
        b1, b2 = ray((-p1, p0, 0)), ray((-p2, 0, p0))
    elif p1 != 0:
        b1, b2 = (1, 0, 0), ray((0, -p2, p1))
    else:
        b1, b2 = (1, 0, 0), (0, 1, 0)
    require(dot(p, b1) == 0 and dot(p, b2) == 0, "Basis not perpendicular to p")
    return b1, b2


def solve_quadratic_triad(p, q, r, P, P_canon_0):
    """Exact solver for (q.r)||u||^2 - (q.u)(r.u) = 0 with p.u = 0 over Q(sqrt(d))."""
    b1, b2 = perp_basis(p)
    n11, n12, n22 = dot(b1, b1), dot(b1, b2), dot(b2, b2)
    q1, q2 = dot(q, b1), dot(q, b2)
    r1, r2 = dot(r, b1), dot(r, b2)
    qr = dot(q, r)
    A = qr * n11 - q1 * r1
    B = 2 * qr * n12 - (q1 * r2 + q2 * r1)
    C = qr * n22 - q2 * r2
    require((A, B, C) != (0, 0, 0), f"Degenerate zero quadratic for {(p, q, r)}")

    disc = B * B - 4 * A * C
    roots = []
    if disc < 0:
        pass
    elif A == 0:
        roots.append((0, (1, 0), (0, 0)))
        if B != 0:
            g = gcd(abs(C), abs(B))
            roots.append((0, (-C // g, 0), (B // g, 0)))
    elif disc == 0:
        g = gcd(abs(B), abs(2 * A))
        roots.append((0, (-B // g, 0), (2 * A // g, 0)))
    else:
        k, d = sqfree_decomp(disc)
        if d == 1:
            for sgn in (1, -1):
                s, h = -B + sgn * k, 2 * A
                g = gcd(abs(s), abs(h))
                roots.append((0, (s // g, 0), (h // g, 0)))
        else:
            for sgn in (1, -1):
                roots.append((d, (-B, sgn * k), (2 * A, 0)))

    q_vec = tuple((x, 0) for x in q)
    raw = []
    valid = []
    for d, s, h in roots:
        u = v_reduce(tuple((s[0] * b1[i] + h[0] * b2[i], s[1] * b1[i] + h[1] * b2[i]) for i in range(3)))
        v = v_reduce(v_cross(u, q_vec, d))
        uu = v_dot(u, u, d)
        qu = v_dot_int(u, q)
        w = v_reduce(tuple(q_sub(q_mul(uu, q_vec[i], d), q_mul(qu, u[i], d)) for i in range(3)))

        require(q_zero(v_dot(u, v, d)) and q_zero(v_dot(v, w, d)) and q_zero(v_dot(w, u, d)), "Triad not orthogonal")
        require(q_zero(v_dot_int(u, p)) and q_zero(v_dot_int(v, q)) and q_zero(v_dot_int(w, r)), "Anchor dot nonzero")

        cu, cv, cw = v_canon(u, d), v_canon(v, d), v_canon(w, d)
        require(cu != cv and cv != cw and cw != cu, "Coincident triad rays")
        in_P = (cu in P_canon_0) or (cv in P_canon_0) or (cw in P_canon_0)
        Au = [x for x in P if q_zero(v_dot_int(u, x))]
        Av = [x for x in P if q_zero(v_dot_int(v, x))]
        Aw = [x for x in P if q_zero(v_dot_int(w, x))]
        if in_P:
            raw.append((d, "IN_P", cu, cv, cw))
        elif len(Au) != 1 or len(Av) != 1 or len(Aw) != 1:
            raw.append((d, "ANCHOR_MISMATCH", cu, cv, cw))
        else:
            require(Au == [p] and Av == [q] and Aw == [r], "Anchor identity mismatch")
            raw.append((d, "OK", cu, cv, cw))
            valid.append((d, cu, cv, cw))
    return (A, B, C), raw, valid


def verify_case3_algebraic(P, reps, orbit_sizes):
    """Verify the two prompt algebraic test cases AND exact geometric census of Case 3."""
    t0 = time.time()
    P_canon_0 = {v_canon(tuple((x, 0) for x in v), 0) for v in P}

    # Test 1: p=(1,0,0), q=(1,-1,0), r=(1,2,1) -> s^2 + sh - h^2 = 0, t=(1+-sqrt(5))/2
    c1, raw1, val1 = solve_quadratic_triad((1, 0, 0), (1, -1, 0), (1, 2, 1), P, P_canon_0)
    require(c1 == (1, 1, -1) and len(val1) == 2, "Algebraic Test 1 failed")
    exp1 = set()
    for sgn in (1, -1):
        u_e = ((0, 0), (2, 0), (1, sgn))
        v_e = ((1, sgn), (1, sgn), (-2, 0))
        w_e = ((-5, -sgn), (3, sgn), (-1, -sgn))
        exp1.add((5, v_canon(u_e, 5), v_canon(v_e, 5), v_canon(w_e, 5)))
    require(set(val1) == exp1, "Algebraic Test 1 coordinates mismatch")

    # Test 2: p=(1,0,0), q=(1,1,1), r=(1,-1,1) -> 2s^2 = 0, double root [0:1] -> u=(0,0,1) in P
    c2, raw2, val2 = solve_quadratic_triad((1, 0, 0), (1, 1, 1), (1, -1, 1), P, P_canon_0)
    u_001 = v_canon(((0, 0), (0, 0), (1, 0)), 0)
    require(
        c2 == (2, 0, 0) and len(raw2) == 1 and raw2[0][1] == "IN_P" and raw2[0][2] == u_001 and len(val2) == 0,
        "Algebraic Test 2 failed",
    )

    # Full geometric census over all 596 anchor orbit reps
    realizable_anchor_orbits = 0
    triad_orbits = {}
    fixed_frame_triads = 0
    rat_on_reps = 0
    irrat_on_reps = 0
    for tri in reps:
        _, _, val = solve_quadratic_triad(*tri, P, P_canon_0)
        if val:
            realizable_anchor_orbits += 1
            fixed_frame_triads += len(val) * orbit_sizes[tri]
            for d, cu, cv, cw in val:
                if d == 0:
                    rat_on_reps += 1
                else:
                    irrat_on_reps += 1
                fset = (cu, cv, cw)
                orb = {tuple(sorted(transform_canon(c, f, d) for c in fset)) for f in FRAMES}
                canon = (d, min(orb))
                triad_orbits[canon] = len(orb)

    require(
        realizable_anchor_orbits == 205
        and len(triad_orbits) == 335
        and fixed_frame_triads == 7832
        and sum(triad_orbits.values()) == 7832,
        "Unexpected Case 3 algebraic census counts",
    )
    return {
        "test1_ok": True,
        "test2_ok": True,
        "realizable_anchor_orbits": realizable_anchor_orbits,
        "triad_orbits": len(triad_orbits),
        "fixed_frame_triads": fixed_frame_triads,
        "rat_on_reps": rat_on_reps,
        "irrat_on_reps": irrat_on_reps,
        "elapsed": time.time() - t0,
    }


def main():
    t_start = time.time()
    print("=" * 76)
    print("PC-322 THREE-OUTSIDER COMPLETE OFFLINE VERIFICATION")
    print(f"Python {platform.python_version()} ({platform.machine()}, {platform.system()})")
    print("=" * 76)

    # 1. Alphabet & Symmetries
    P, C, A_C, inner_triad = verify_alphabet_and_symmetries()
    print(f"[OK] Alphabet & Symmetries: |P|={len(P)}, |G|=24 (verified orthogonal & P-preserving), "
          f"|C|={len(C)} (cross-product & height-8 scan agree; 0 isolated critical rays).")

    # 2. Predecessor <=30 exclusion (0, 1, 2 outsiders)
    pred = verify_predecessor_le30(P, C, A_C, inner_triad)
    print(f"[OK] Predecessor (<=2 outsiders, |S|<=30): 0 one-outsider, {pred['two_outsider_pairs']} two-outsider pairs "
          f"({pred['two_outsider_orbits']} orbit); pair-30.json {pred['pair30_cuts']} cuts, "
          f"{pred['pair30_states']} hitting states [{pred['elapsed']:.2f}s].")

    # 3. Case 0 (all 3 anchored)
    c0 = verify_case0(P, C, A_C)
    print(f"[OK] Case 0 (3 anchored): {c0['wedges']} wedges -> {c0['eligible']} eligible -> {c0['orbits']} orbits "
          f"[{c0['elapsed']:.2f}s]:")
    for r in c0["hosts"]:
        print(f"       {r['file']:20s} orbit={r['orbit_size']:2d} edges={r['edges']} triads={r['triads']} "
              f"cuts={r['cuts']} states={r['states']} ext={list(r['exterior'])}")

    # 4. Case 1 (exterior path, 1 weak)
    c1 = verify_case1(P, C, A_C)
    print(f"[OK] Case 1 (exterior path, 1 weak): {c1['total_pairs']} pairs in C "
          f"({c1['perp_pairs']} perp, {c1['nonperp_pairs']} non-perp) -> {c1['survivors']} survivors [{c1['elapsed']:.2f}s]:")
    for k, v in c1["rejects"].items():
        print(f"       rejected ({k}): {v}")

    # 5. Case 2 (mixed-anchoring orthogonal triad)
    c2 = verify_case2(P, C)
    print(f"[OK] Case 2 (mixed-anchoring triad): {c2['vp_pairs']} (v,p) pairs -> {c2['ordered_hits']} hits -> "
          f"{c2['distinct_triples']} triples -> {c2['orbits']} orbits (weak split {c2['weak_split']}) [{c2['elapsed']:.2f}s]:")
    for r in c2["hosts"]:
        print(f"       {r['file']:20s} orbit={r['orbit_size']:2d} weak={r['weak_count']} |A|={r['anchor_counts']} "
              f"edges={r['edges']} triads={r['triads']} cuts={r['cuts']} states={r['states']} ext={list(r['exterior'])}")

    # 6. Case 3 (all-weak orthogonal triad — Boolean shortcut + algebraic tests & census)
    c3 = verify_case3_boolean(P)
    print(f"[OK] Case 3 (all-weak triad, Boolean shortcut): {c3['total_triples']} triples in P -> "
          f"{c3['nonorth_triples']} pairwise non-orthogonal -> {c3['anchor_orbits']} orbits; "
          f"{c3['cert_file']} ({c3['validated_colorings']} colorings, {c3['distinct_cuts']} cuts) excludes ALL 596/596 "
          f"(applicable cuts {c3['min_applicable_cuts']}..{c3['max_applicable_cuts']}, "
          f"max states={c3['max_states']}, total states={c3['total_states']}) [{c3['elapsed']:.2f}s].")

    c3a = verify_case3_algebraic(P, c3["reps"], c3["orbit_sizes"])
    print(f"[OK] Case 3 (exact Q(sqrt(d)) algebraic verification): Test 1 (s^2+sh-h^2=0, Q(sqrt(5))) PASSED, "
          f"Test 2 (2s^2=0 double root in P) PASSED; exact census: {c3a['realizable_anchor_orbits']}/596 realizable "
          f"anchor orbits, {c3a['triad_orbits']} triad G-orbits, {c3a['fixed_frame_triads']} fixed-frame all-weak triads "
          f"({c3a['rat_on_reps']} rational + {c3a['irrat_on_reps']} quadratic-irrational on reps) [{c3a['elapsed']:.2f}s].")

    print("=" * 76)
    print(f"ALL CHECKS PASSED IN {time.time() - t_start:.2f}s. UNRESOLVED INSTANCES: 0.")
    print("THEOREM VERIFIED: No vertex-critical real KS set of <=30 rays has exactly 3 outsiders relative to P.")
    print("COROLLARY VERIFIED: Every real KS set of <=30 rays has >=4 outsiders relative to every orthogonal image of P.")
    print("=" * 76)


if __name__ == "__main__":
    main()
