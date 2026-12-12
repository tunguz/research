#!/usr/bin/env python3
"""Independent recomputation of the receipt values in followup/exact-results.json.

Written from scratch; imports nothing from followup/, search/ or the C1 track.
Inputs read: followup/real-analogue-game.json (part A) and, for part C, the
certificate DATA (13 seed matrices, 3 representative words, the special
word and H), which are typed in below exactly as printed in
followup/verify_real_analogue.py and are checked here rather than trusted.
All arithmetic is exact (int / Fraction).

  A  real_analogue_upper_bound      - Born-rule probabilities from the JSON
  B  maximally_entangled_22_basis_library - Z6-exponent rays, own search
  C  real_analogue_lower_bound      - orbit counts, line/plane types, box
                                      bounds and the separation cap by a DFS
                                      over word SETS (not Astra's support DP)

Usage: python -B indep_values.py OUT.json
"""
import json
import sys
import time
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb, gcd
from pathlib import Path

ROOT = Path("/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8")
GAME = ROOT / "followup" / "real-analogue-game.json"
RECEIPT = ROOT / "followup" / "exact-results.json"


# ----------------------------------------------------------------- part A
def part_a():
    g = json.loads(GAME.read_text())
    M = g["state"]                                   # psi = sum_ij M_ij |i>|j>
    nrm = sum(Fr(x) ** 2 for row in M for x in row)  # real coefficients

    def effects(setting):
        out = []
        for o in setting:
            w, v = Fr(*o["weight"]), o["vector"]
            assert w > 0 and any(v)
            out.append([[w * v[i] * v[j] for j in range(3)] for i in range(3)])
        tot = [[sum(E[i][j] for E in out) for j in range(3)] for i in range(3)]
        assert tot == [[Fr(int(i == j)) for j in range(3)] for i in range(3)], "not a POVM"
        return out

    A = [effects(s) for s in g["alice"]]
    B = [effects(s) for s in g["bob"]]
    for s in A:      # Alice: rank-one projectors (E^2 = E)
        for E in s:
            assert all(sum(E[i][k] * E[k][j] for k in range(3)) == E[i][j]
                       for i in range(3) for j in range(3))

    def prob(E, F):  # <psi| E (x) F |psi> / <psi|psi>
        return sum(M[i][j] * E[i][k] * F[j][l] * M[k][l]
                   for i, j, k, l in product(range(3), repeat=4)) / nrm

    P = [[[[prob(E, F) for F in By] for E in Ax] for By in B] for Ax in A]
    for x, y in product(range(len(A)), range(len(B))):
        assert all(p >= 0 for row in P[x][y] for p in row)
        assert sum(p for row in P[x][y] for p in row) == 1
    V = [[[[p > 0 for p in row] for row in P[x][y]] for y in range(len(B))]
         for x in range(len(A))]
    words = list(product(range(3), repeat=len(A)))
    alive = set(words)
    trail = []
    for y in range(len(B)):
        killed = {w for w in words
                  if not any(all(V[x][y][w[x]][b] for x in range(len(A)))
                             for b in range(len(B[y])))}
        alive -= killed
        trail.append(len(alive))
    # classical value under the uniform distribution on all question pairs
    best = max(sum(max(sum(V[x][y][w[x]][b] for x in range(len(A)))
                       for b in range(len(B[y]))) for y in range(len(B)))
               for w in words)
    return {"alice_settings": len(A), "bob_settings": len(B),
            "bob_outcomes": [len(s) for s in B],
            "question_product": len(A) * len(B),
            "alice_words_checked": len(words),
            "surviving_words_after_each_bob_setting": trail,
            "extra": {"quantum_value_is_1": True,  # asserted above (sum P = 1, V = [P>0])
                      "classical_value": f"{Fr(best, len(A) * len(B))}",
                      "state_matrix": M}}


# ----------------------------------------------------------------- part B
# e^{i pi k/3} in the Z-basis {1, w} of Z[w], w = e^{2 pi i/3}
UNIT = {0: (1, 0), 1: (1, 1), 2: (0, 1), 3: (-1, 0), 4: (-1, -1), 5: (0, -1)}


def herm_zero(x, y):
    """<x,y> = sum conj(x_i) y_i == 0 for vectors of Z6 exponents (None = 0)."""
    s0 = s1 = 0
    for a, b in zip(x, y):
        if a is not None and b is not None:
            u = UNIT[(b - a) % 6]
            s0 += u[0]
            s1 += u[1]
    return s0 == 0 and s1 == 0


def library():
    # Same enumeration order as the archived code (0 first, then k = 0..5),
    # classes keyed by "first nonzero exponent rotated to 0"; index = order
    # of first appearance. Independent canonical form, same equivalence.
    vals = [None, 0, 1, 2, 3, 4, 5]
    seen, rays = set(), []
    for v in product(vals, repeat=3):
        if all(c is None for c in v):
            continue
        k0 = next(c for c in v if c is not None)
        key = tuple(None if c is None else (c - k0) % 6 for c in v)
        if key not in seen:
            seen.add(key)
            rays.append(key)
    n = len(rays)
    orth = [[herm_zero(rays[i], rays[j]) for j in range(n)] for i in range(n)]
    bases = [t for t in combinations(range(n), 3)
             if orth[t[0]][t[1]] and orth[t[0]][t[2]] and orth[t[1]][t[2]]]
    return rays, orth, bases


def min_cover(clauses, limit):
    """Smallest set of Bob indices hitting every clause (bitmasks), size <= limit."""
    best = [None]

    def rec(rem, chosen):
        if best[0] is not None and len(chosen) >= len(best[0]):
            return
        if not rem:
            best[0] = list(chosen)
            return
        if len(chosen) >= limit:
            return
        c = min(rem, key=lambda m: bin(m).count("1"))
        bits = [b for b in range(c.bit_length()) if c >> b & 1]
        for b in bits:
            rec([m for m in rem if not m >> b & 1], chosen + [b])

    rec(list(set(clauses)), [])
    return best[0]


def part_b():
    rays, orth, bases = library()
    n, nb = len(rays), len(bases)
    # om66[r]: bit (pos*nb + y) set iff ray `pos` of Bob basis y is orthogonal to r.
    om66 = [sum(1 << (pos * nb + y) for y in range(nb) for pos in range(3)
                if orth[r][bases[y][pos]]) for r in range(n)]
    low = (1 << nb) - 1

    def clauses_of(alice):
        out = []
        for w in product(*[bases[x] for x in alice]):
            o = 0
            for r in w:
                o |= om66[r]
            ex = o & (o >> nb) & (o >> (2 * nb)) & low   # all 3 Bob rays killed
            if not ex:
                return None            # this word survives every library basis
            out.append(ex)
        return out

    cases, stats = [], {}
    for k, budget in [(1, 22), (2, 22), (3, 14), (4, 11), (5, 8), (6, 7), (5, 9)]:
        tried, first, unblocked, mins = 0, None, 0, Counter()
        for alice in combinations(range(nb), k):
            tried += 1
            cl = clauses_of(alice)
            if cl is None:
                continue
            unblocked += 1
            sol = min_cover(cl, 12)                     # true minimum (or > 12)
            mins[len(sol) if sol else ">12"] += 1
            if sol is not None and len(sol) <= budget:
                first = {"alice": list(alice), "bob_set": sorted(sol), "size": len(sol)}
                break
        cases.append({"shape": [k, budget], "subsets_checked": tried,
                      "first_cover": first})
        stats[f"{k}x{budget}"] = {"unblocked_before_stop": unblocked,
                                  "min_cover_sizes": dict(mins),
                                  "C(22,k)": comb(nb, k)}
    # Validate the archived witness (Bob list as printed in the receipt).
    rec = json.loads(RECEIPT.read_text())["maximally_entangled_22_basis_library"]
    fc = rec["cases"][-1]["first_cover"]
    cl = clauses_of(tuple(fc["alice"]))
    bob_mask = sum(1 << y for y in fc["bob"])
    witness_ok = cl is not None and all(c & bob_mask for c in cl)
    return {"rays": n, "bases": nb, "cases": cases, "stats": stats,
            "receipt_first_cover_is_valid_cover": witness_ok,
            "receipt_first_cover_bob_distinct": len(set(fc["bob"])) == len(fc["bob"])}


# ----------------------------------------------------------------- part C
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
ROT = ((1, 2, 2), (2, 1, -2), (2, -2, 1))
SEEDS = (  # (K00, K11, K22, K01, K02, K12), copied from verify_real_analogue.py
    (-2, 0, 1, -2, -2, 0), (-4, -1, 4, -2, 0, 0),
    (-2, 0, 1, -2, 0, 0), (-2, 0, 1, 0, 0, -1),
    (-1, 0, 0, -2, -1, -1), (-12, 0, 5, 0, -2, 0),
    (1, 501, -999, 500, 1000, -500), (1, -856, -70, -1000, 1000, 333),
    (1000, -998, -998, -749, 750, 1000), (150, -1000, 92, 223, -117, -266),
    (418, -1000, 1, -167, 417, 500), (450, -1000, 1, -199, 0, 154),
    (6671, -10000, -7488, 3927, -4706, 10000),
)
REPS = (((0, 0, 0, 0, 0), 2), ((0, 0, 1, 2, 1), 1), ((0, 1, 1, 2, 2), 1))
SPECIAL = ((1, 0, 0), (2, -1, 2), (2, -1, -2), (2, -2, -1), (2, -2, 1))
H = (-224, 0, 225, 120, 0, 0)


def prim(v):
    d = 0
    for c in v:
        d = gcd(d, abs(c))
    v = tuple(c // d for c in v)
    return v if next(c for c in v if c) > 0 else tuple(-c for c in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def crs(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def sym(k):
    k00, k11, k22, k01, k02, k12 = k
    return ((k00, k01, k02), (k01, k11, k12), (k02, k12, k22))


def qf(K, u, v):
    return sum(u[i] * K[i][j] * v[j] for i in range(3) for j in range(3))


def nonneg_on(K, span):
    if len(span) == 1:
        return qf(K, span[0], span[0]) >= 0
    u, v = span
    a, b, c = qf(K, u, u), qf(K, v, v), qf(K, u, v)
    return a >= 0 and b >= 0 and a * b - c * c >= 0


def plane_span(a):
    cands = [crs(a, e) for e in AXES]
    cands = [c for c in cands if any(c)]
    for u, v in combinations(cands, 2):
        if any(crs(u, v)):
            return (u, v)
    raise AssertionError


def part_c():
    bases = [tuple(prim(v) for v in AXES)]
    for s, t in product((-1, 1), repeat=2):   # same basis order as the certificate data
        bases.append(tuple(prim((x, s * y, t * z)) for x, y, z in ROT))
    rays = [r for b in bases for r in b]
    assert len(set(rays)) == 15
    assert all(dot(u, v) == 0 for b in bases for u, v in combinations(b, 2))
    group = []                          # all 48 signed permutations
    for p in permutations(range(3)):
        for sg in product((1, -1), repeat=3):
            group.append((p, sg))

    def act(g, v):
        p, sg = g
        return prim(tuple(sg[i] * v[p[i]] for i in range(3)))

    bset = [frozenset(b) for b in bases]
    for g in group:                     # configuration is invariant
        assert {frozenset(act(g, v) for v in b) for b in bases} == set(bset)
    words = {}
    for idx, wt in REPS:
        word = tuple(bases[x][j] for x, j in enumerate(idx))
        for g in group:
            img = [None] * 5
            for x, a in enumerate(word):
                tgt = bset.index(frozenset(act(g, v) for v in bases[x]))
                img[tgt] = act(g, a)
            img = tuple(img)
            assert words.setdefault(img, wt) == wt
    orbit_sizes = Counter(wt for wt in words.values())
    lines = sorted({prim(crs(a, b)) for a, b in combinations(rays, 2)})
    spaces = [("line", (l,)) for l in lines] + [("plane", plane_span(a)) for a in rays]
    # expanded certificate matrices: conjugates S^T K S under the 48 elements
    forms = set()
    for k in SEEDS:
        K = sym(k)
        for p, sg in group:
            KK = tuple(tuple(sg[i] * sg[j] * K[p[i]][p[j]] for j in range(3)) for i in range(3))
            forms.add(KK)
    # H nonnegative on the five planes of the special word; one ray per basis
    Hm = sym(H)
    assert [any(a == r for r in b) for a, b in zip(SPECIAL, bases)] == [True] * 5
    h_ok = all(nonneg_on(Hm, plane_span(a)) for a in SPECIAL)
    # Orbit of H under the group and the box bounds they imply (exact).
    ineqs = {tuple(tuple(sg[i] * sg[j] * Hm[p[i]][p[j]] for j in range(3)) for i in range(3))
             for p, sg in group}
    D, OFF = Fr(1, 1008), Fr(673, 241920)
    assert OFF < Fr(1, 350)
    box_ok = all(sum(K[i][i] for i in range(3)) * Fr(1, 3)
                 + sum(abs(K[i][i]) for i in range(3)) * D
                 + 2 * sum(abs(K[i][j]) for i, j in ((0, 1), (0, 2), (1, 2))) * Fr(1, 350) < 0
                 for K in forms)
    # Each K: mask of subspaces on which it is nonnegative; keep maximal masks.
    kmasks = {sum(1 << j for j, (_, sp) in enumerate(spaces) if nonneg_on(K, sp)) for K in forms}
    maximal = [m for m in kmasks if not any(m != o and m & o == m for o in kmasks)]
    nl = len(lines)
    wlist = sorted(words.items())
    tmask = []
    for w, _ in wlist:
        t = sum(1 << j for j, l in enumerate(lines) if any(dot(l, a) == 0 for a in w))
        t |= sum(1 << (nl + j) for j, a in enumerate(rays) if a in w)
        tmask.append(t)
    wts = [wt for _, wt in wlist]
    full = (1 << len(spaces)) - 1

    def separated(e):
        return any(e & m == e for m in maximal)

    best, count = [0], Counter()

    def dfs(start, elig, weight, size):
        for i in range(start, len(wlist)):
            e2 = elig & tmask[i]
            if separated(e2):
                continue
            w2 = weight + wts[i]
            count[w2] += 1
            best[0] = max(best[0], w2)
            dfs(i + 1, e2, w2, size + 1)

    empty_separated = separated(full)
    dfs(0, full, 0, 0)
    cap = best[0]
    total = sum(wts)
    return {"weight": total, "weighted_words": len(words), "line_types": len(lines),
            "plane_types": len(rays), "seed_matrices": len(SEEDS),
            "expanded_matrices": len(forms), "max_unseparated_weight": cap,
            "minimum_Bob_settings_lower_bound": -(-total // cap),
            "extra": {"orbit_weight_histogram": dict(orbit_sizes),
                      "H_nonneg_on_special_planes": h_ok,
                      "H_orbit_size": len(ineqs),
                      "all_forms_pass_box_bound": box_ok,
                      "distinct_K_masks": len(kmasks), "maximal_K_masks": len(maximal),
                      "empty_set_separated": empty_separated,
                      "unseparated_sets_by_total_weight": dict(sorted(count.items()))}}


def main(out):
    t0 = time.time()
    res = {}
    res["A"] = part_a()
    res["A_seconds"] = round(time.time() - t0, 2)
    t1 = time.time()
    res["C"] = part_c()
    res["C_seconds"] = round(time.time() - t1, 2)
    t2 = time.time()
    res["B"] = part_b()
    res["B_seconds"] = round(time.time() - t2, 2)
    # field-by-field comparison with the receipt
    rec = json.loads(RECEIPT.read_text())
    cmp = {}
    ra = rec["real_analogue_upper_bound"]
    for k in ("alice_settings", "bob_settings", "bob_outcomes", "question_product",
              "alice_words_checked", "surviving_words_after_each_bob_setting"):
        cmp[f"upper.{k}"] = res["A"][k] == ra[k]
    rl = rec["real_analogue_lower_bound"]
    for k in rl:
        cmp[f"lower.{k}"] = res["C"][k] == rl[k]
    rm = rec["maximally_entangled_22_basis_library"]
    cmp["library.rays"] = res["B"]["rays"] == rm["rays"]
    cmp["library.bases"] = res["B"]["bases"] == rm["bases"]
    for mine, theirs in zip(res["B"]["cases"], rm["cases"]):
        tag = f"library.{mine['shape'][0]}x{mine['shape'][1]}"
        cmp[tag + ".shape"] = mine["shape"] == theirs["shape"]
        cmp[tag + ".subsets_checked"] = mine["subsets_checked"] == theirs["subsets_checked"]
        if theirs["first_cover"] is None:
            cmp[tag + ".no_cover"] = mine["first_cover"] is None
        else:
            cmp[tag + ".alice"] = mine["first_cover"] is not None and \
                mine["first_cover"]["alice"] == theirs["first_cover"]["alice"]
            cmp[tag + ".bob_size"] = mine["first_cover"] is not None and \
                mine["first_cover"]["size"] == len(theirs["first_cover"]["bob"])
    cmp["library.receipt_witness_valid"] = res["B"]["receipt_first_cover_is_valid_cover"]
    smallest = min(a * b for a, b in [c["shape"] for c, m in zip(res["B"]["cases"], rm["cases"])
                                      if c["first_cover"] is not None])
    cmp["library.minimum_product_in_library"] = smallest == rm["minimum_product_in_library"]
    res["comparison_with_receipt"] = cmp
    res["all_fields_agree"] = all(cmp.values())
    Path(out).write_text(json.dumps(res, indent=2, default=str) + "\n")
    print(json.dumps(cmp, indent=1))
    print("all_fields_agree", res["all_fields_agree"])
    print("A", res["A"]["extra"]["classical_value"], res["A_seconds"], "s")
    print("C extra", res["C"]["extra"], res["C_seconds"], "s")
    print("B stats", res["B"]["stats"], res["B_seconds"], "s")


if __name__ == "__main__":
    main(sys.argv[1])
