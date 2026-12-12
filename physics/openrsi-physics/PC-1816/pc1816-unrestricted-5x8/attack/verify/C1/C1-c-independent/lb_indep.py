#!/usr/bin/env python3
"""Independent exact re-check of claim C1-c (11-setting lower bound for the real
analogue of Cabello's five Alice bases).

Written from scratch: no code is imported or copied from followup/ or from
attack/povm/verify/.  Only certificate DATA is transcribed from
followup/verify_real_analogue.py:  the 13 seed matrices, the matrix H, and the
three representative words with weights 2, 1, 1 (re-expressed below as explicit
ray sets, not as indices).

Differences in method versus the two earlier implementations
  * words are frozensets of rays (no basis/outcome ordering is used);
  * PSD-on-a-plane test: project K with P=(a.a)I-aa^T, M=PKP, and use the
    characteristic-polynomial criterion (tr M >= 0 and e2(M) >= 0, M a = 0);
  * marginal region: exact vertex enumeration (Fractions) of the polytope cut out
    by the H-orbit inequalities and tr G = 1; every certificate is checked both
    against the box bound and directly against the exact polytope maximum;
  * cap: decided by a CaDiCaL SAT model (weight >= 5 must be UNSAT, weight 4 SAT,
    all weight-4 models enumerated), by a HiGHS MILP (max weight), and by a
    numpy bitset brute force over all minimal weight >= 5 collections.
All decisive arithmetic is exact (Python ints / Fractions / uint64 bit ops).
"""
import json
import math
import sys
import time
from fractions import Fraction as Fr
from itertools import combinations, permutations, product

import numpy as np

T0 = time.time()
OUT = {}


def log(*a):
    print(f"[{time.time()-T0:7.2f}s]", *a, flush=True)


# ---------------------------------------------------------------- linear algebra
def nr(v):
    """Normalized primitive integer ray (first nonzero coordinate positive)."""
    g = 0
    for x in v:
        g = math.gcd(g, abs(int(x)))
    assert g > 0, v
    v = [int(x) // g for x in v]
    for x in v:
        if x:
            if x < 0:
                v = [-y for y in v]
            break
    return tuple(v)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def crs(u, v):
    return (u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0])


def mv(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(3)) for i in range(3))


def mm(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def tp(M):
    return tuple(tuple(M[j][i] for j in range(3)) for i in range(3))


def quad(K, v):
    return dot(v, mv(K, v))


def sym(x, y, z, a, b, c):
    return ((x, a, b), (a, y, c), (b, c, z))


def psd_on_line(K, L):
    return quad(K, L) >= 0


def psd_on_plane(K, a):
    aa = dot(a, a)
    P = tuple(tuple(aa * (i == j) - a[i] * a[j] for j in range(3)) for i in range(3))
    M = mm(mm(P, K), P)
    assert mv(M, a) == (0, 0, 0)
    e1 = M[0][0] + M[1][1] + M[2][2]
    e2 = (M[0][0]*M[1][1] - M[0][1]*M[1][0] + M[0][0]*M[2][2] - M[0][2]*M[2][0]
          + M[1][1]*M[2][2] - M[1][2]*M[2][1])
    return e1 >= 0 and e2 >= 0


# ---------------------------------------------------------------- configuration
Bmat = ((1, 2, 2), (2, 1, -2), (2, -2, 1))
cols = [tuple(Bmat[i][j] for i in range(3)) for j in range(3)]
bases = [frozenset([(1, 0, 0), (0, 1, 0), (0, 0, 1)])]
for s in (1, -1):
    for t in (1, -1):
        bases.append(frozenset(nr((c[0], s * c[1], t * c[2])) for c in cols))
assert len(set(bases)) == 5
rays = sorted(set().union(*bases))
assert len(rays) == 15
for b in bases:
    assert len(b) == 3
    for u, v in combinations(b, 2):
        assert dot(u, v) == 0
basis_of = {r: i for i, b in enumerate(bases) for r in b}
OUT["rays"] = len(rays)

# orthogonality graph among the 15 rays (to confirm the bases are forced)
orth_pairs = sum(1 for u, v in combinations(rays, 2) if dot(u, v) == 0)
OUT["orthogonal_ray_pairs"] = orth_pairs

# 48 signed permutation matrices, acting by v -> P v and K -> P K P^T
group = []
for p in permutations(range(3)):
    for sg in product((1, -1), repeat=3):
        group.append(tuple(tuple(sg[i] if j == p[i] else 0 for j in range(3)) for i in range(3)))
assert len(set(group)) == 48


def act_word(P, w):
    return frozenset(nr(mv(P, v)) for v in w)


def act_mat(P, K):
    return mm(mm(P, K), tp(P))


preserving = [P for P in group if {act_word(P, b) for b in bases} == set(bases)]
OUT["signed_permutations_preserving_bases"] = len(preserving)
assert len(preserving) == 48

all_words = [frozenset(c) for c in product(*[sorted(b) for b in bases])]
assert len(set(all_words)) == 243


def is_word(w):
    return len(w) == 5 and sorted(basis_of[r] for r in w) == [0, 1, 2, 3, 4]


# ---------------------------------------------------------------- weighted words
REPS = [
    # constant word for coordinate 1: e1 and the four rays (1,+-2,+-2)
    (frozenset([(1, 0, 0), (1, 2, 2), (1, 2, -2), (1, -2, 2), (1, -2, -2)]), 2),
    # Astra index word (0,0,1,2,1)
    (frozenset([(1, 0, 0), (1, -2, -2), (2, -1, -2), (2, -2, -1), (2, 1, -2)]), 1),
    # Astra index word (0,1,1,2,2) = the special word carrying H
    (frozenset([(1, 0, 0), (2, -1, 2), (2, -1, -2), (2, -2, -1), (2, -2, 1)]), 1),
]
SPECIAL = REPS[2][0]
weights = {}
orbit_sizes = []
for w0, wt in REPS:
    assert is_word(w0), w0
    orb = {act_word(P, w0) for P in group}
    orbit_sizes.append(len(orb))
    for w in orb:
        assert is_word(w)
        assert w not in weights, "orbits overlap"
        weights[w] = wt
OUT["orbit_sizes"] = orbit_sizes
OUT["weighted_words"] = len(weights)
OUT["total_weight"] = sum(weights.values())
assert orbit_sizes == [3, 24, 12] and len(weights) == 39 and sum(weights.values()) == 42
WORDS = sorted(weights, key=lambda w: (-weights[w], sorted(w)))
WT = [weights[w] for w in WORDS]
log("configuration ok; weighted words", len(WORDS), "total weight", sum(WT))

# ---------------------------------------------------------------- H and the marginal region
H = sym(-224, 0, 225, 120, 0, 0)
OUT["H_psd_on_special_planes"] = all(psd_on_plane(H, a) for a in SPECIAL)
assert OUT["H_psd_on_special_planes"]
# H is NOT globally PSD (otherwise the inequality would be vacuous)
OUT["H_globally_psd"] = all(quad(H, v) >= 0 for v in [(1, 0, 0)])
H_orbit = sorted({act_mat(P, H) for P in group})
OUT["H_orbit_size"] = len(H_orbit)
# each image is PSD on the planes of the corresponding image word
for P in group:
    assert all(psd_on_plane(act_mat(P, H), a) for a in act_word(P, SPECIAL))
    assert act_word(P, SPECIAL) in weights


def lin_row(K):
    """Coefficients of tr(K G) in variables (d1,d2,d3,g12,g13,g23)."""
    return [Fr(K[0][0]), Fr(K[1][1]), Fr(K[2][2]), Fr(2 * K[0][1]), Fr(2 * K[0][2]), Fr(2 * K[1][2])]


INEQ = [lin_row(K) for K in H_orbit]       # each row . x >= 0
EQ = [Fr(1), Fr(1), Fr(1), Fr(0), Fr(0), Fr(0)]  # . x == 1


def solve(A, b):
    """Exact Gaussian elimination; returns unique solution or None."""
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


vertices = set()
for idx in combinations(range(len(INEQ)), 5):
    sol = solve([INEQ[i] for i in idx] + [EQ], [Fr(0)] * 5 + [Fr(1)])
    if sol is None:
        continue
    if all(sum(r[j] * sol[j] for j in range(6)) >= 0 for r in INEQ):
        vertices.add(tuple(sol))
vertices = sorted(vertices)
OUT["polytope_vertices"] = len(vertices)
log("polytope vertices", len(vertices))
# boundedness: recession cone {A x >= 0, sum d = 0} is {0} (proved in README);
# numerically confirm with LPs in each coordinate direction
from scipy.optimize import linprog
A_ub = -np.array([[float(x) for x in r] for r in INEQ])
for j in range(6):
    for sgn in (1, -1):
        c = np.zeros(6); c[j] = -sgn
        res = linprog(c, A_ub=A_ub, b_ub=np.zeros(len(INEQ)), A_eq=np.array([[1., 1, 1, 0, 0, 0]]),
                      b_eq=np.array([0.]), bounds=[(None, None)] * 6, method="highs")
        assert res.status == 0 and abs(res.fun) < 1e-12, (j, sgn, res.status, res.fun)


def vmax(f):
    return max(sum(Fr(c) * v[j] for j, c in enumerate(f)) for v in vertices)


third = Fr(1, 3)
dev_max = max(max(v[i] - third, third - v[i]) for v in vertices for i in range(3))
g_max = max(abs(v[i]) for v in vertices for i in range(3, 6))
OUT["exact_max_|d_i-1/3|"] = str(dev_max)
OUT["exact_max_|G_ij|"] = str(g_max)
OUT["exact_max_d1"] = str(max(v[0] for v in vertices))
OUT["exact_min_d1"] = str(min(v[0] for v in vertices))
assert dev_max <= Fr(1, 1008) and g_max <= Fr(673, 241920) < Fr(1, 350)
OUT["box_claims_hold(|d-1/3|<=1/1008,|G|<=673/241920<1/350)"] = True
log("box ok: max|d-1/3| =", dev_max, " max|G_ij| =", g_max)

# ---------------------------------------------------------------- certificates
SEEDS = [
    (-2, 0, 1, -2, -2, 0), (-4, -1, 4, -2, 0, 0),
    (-2, 0, 1, -2, 0, 0), (-2, 0, 1, 0, 0, -1),
    (-1, 0, 0, -2, -1, -1), (-12, 0, 5, 0, -2, 0),
    (1, 501, -999, 500, 1000, -500), (1, -856, -70, -1000, 1000, 333),
    (1000, -998, -998, -749, 750, 1000), (150, -1000, 92, 223, -117, -266),
    (418, -1000, 1, -167, 417, 500), (450, -1000, 1, -199, 0, 154),
    (6671, -10000, -7488, 3927, -4706, 10000),
]


def expand(seeds):
    out = set()
    for s in seeds:
        K = sym(*s)
        for P in group:
            out.add(act_mat(P, K))
    return sorted(out)


def box_ub(K):
    return (third * (K[0][0] + K[1][1] + K[2][2])
            + Fr(1, 1008) * (abs(K[0][0]) + abs(K[1][1]) + abs(K[2][2]))
            + Fr(2, 350) * (abs(K[0][1]) + abs(K[0][2]) + abs(K[1][2])))


FORMS = expand(SEEDS)
OUT["expanded_certificates"] = len(FORMS)
box_margins = []
poly_max = []
for K in FORMS:
    ub = box_ub(K)
    pm = vmax(lin_row(K))
    assert pm <= ub
    box_margins.append(ub)
    poly_max.append(pm)
OUT["all_box_negative"] = all(m < 0 for m in box_margins)
OUT["all_polytope_negative"] = all(m < 0 for m in poly_max)
OUT["worst_box_ub_normalized_by_sum|K|"] = float(max(
    m / sum(abs(x) for row in K for x in row) for m, K in zip(box_margins, FORMS)))
assert OUT["all_box_negative"] and OUT["all_polytope_negative"]
log("certificates:", len(FORMS), "all box-negative and polytope-negative")

# ---------------------------------------------------------------- subspace types
lines = sorted({nr(crs(u, v)) for u, v in combinations(rays, 2)})
OUT["lines"] = len(lines)
SUBS = [("L", L) for L in lines] + [("P", a) for a in rays]
NS = len(SUBS)
I_of = {L: frozenset(r for r in rays if dot(r, L) == 0) for L in lines}
assert all(len(I_of[L]) >= 2 for L in lines)
# every pair of distinct rays has its common perpendicular among the lines
for u, v in combinations(rays, 2):
    assert nr(crs(u, v)) in I_of and {u, v} <= I_of[nr(crs(u, v))]


def kills(S, w):
    kind, x = S
    if kind == "L":
        return bool(I_of[x] & w)
    return x in w


def psd_on(K, S):
    kind, x = S
    return psd_on_line(K, x) if kind == "L" else psd_on_plane(K, x)


KILL = [sum(1 << j for j, S in enumerate(SUBS) if kills(S, w)) for w in WORDS]
FULL = (1 << NS) - 1


def masks_for(forms):
    return sorted({sum(1 << j for j, S in enumerate(SUBS) if psd_on(K, S)) for K in forms})


MASKS = masks_for(FORMS)
OUT["distinct_psd_masks"] = len(MASKS)
log("lines", len(lines), "subspaces", NS, "distinct PSD masks", len(MASKS))


def eligible(T):
    e = FULL
    for i in T:
        e &= KILL[i]
    return e


def separated(e, masks):
    return any(e & ~m == 0 for m in masks)


# ---------------------------------------------------------------- cap by SAT (CaDiCaL)
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver


def sat_model(masks, bound):
    pool = IDPool()
    x = [pool.id(("x", i)) for i in range(len(WORDS))]
    e = [pool.id(("e", j)) for j in range(NS)]
    cls = []
    for j in range(NS):
        for i in range(len(WORDS)):
            if not (KILL[i] >> j) & 1:
                cls.append([-e[j], -x[i]])      # e_j -> subspace j eligible
    for m in masks:
        out = [e[j] for j in range(NS) if not (m >> j) & 1]
        cls.append(out)                         # some eligible subspace where K is not PSD
    lits = list(x)
    for i in range(len(WORDS)):
        if WT[i] == 2:
            y = pool.id(("y", i))
            cls += [[-y, x[i]], [y, -x[i]]]
            lits.append(y)
    card = CardEnc.atleast(lits=lits, bound=bound, vpool=pool, encoding=EncType.totalizer)
    return x, cls + card.clauses


def sat_solutions(masks, bound, enumerate_all=False, cap=100000):
    x, cls = sat_model(masks, bound)
    sols = []
    with Solver(name="cadical195", bootstrap_with=cls) as s:
        while s.solve():
            model = set(l for l in s.get_model() if l > 0)
            T = tuple(i for i in range(len(WORDS)) if x[i] in model)
            sols.append(T)
            if not enumerate_all or len(sols) >= cap:
                break
            s.add_clause([-x[i] if i in T else x[i] for i in range(len(WORDS))])
    return sols


s5 = sat_solutions(MASKS, 5)
OUT["SAT_weight>=5_unseparated_exists"] = bool(s5)
assert not s5
s4 = sat_solutions(MASKS, 4, enumerate_all=True)
for T in s4:
    assert sum(WT[i] for i in T) == 4 and not separated(eligible(T), MASKS)
OUT["SAT_weight4_unseparated_collections"] = len(s4)
log("SAT: weight>=5 UNSAT; weight-4 unseparated collections:", len(s4))

# ---------------------------------------------------------------- cap by MILP (HiGHS)
from scipy.optimize import LinearConstraint, milp
nv = len(WORDS) + NS
rows, lo, hi = [], [], []
for j in range(NS):
    for i in range(len(WORDS)):
        if not (KILL[i] >> j) & 1:
            r = np.zeros(nv); r[i] = 1; r[len(WORDS) + j] = 1
            rows.append(r); lo.append(-np.inf); hi.append(1)
for m in MASKS:
    r = np.zeros(nv)
    for j in range(NS):
        if not (m >> j) & 1:
            r[len(WORDS) + j] = 1
    rows.append(r); lo.append(1); hi.append(np.inf)
c = np.zeros(nv); c[:len(WORDS)] = -np.array(WT, dtype=float)
res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi), integrality=np.ones(nv),
           bounds=(0, 1), options={"disp": False})
assert res.status == 0
Tm = tuple(i for i in range(len(WORDS)) if res.x[i] > 0.5)
OUT["MILP_max_unseparated_weight"] = int(round(-res.fun))
assert not separated(eligible(Tm), MASKS) and sum(WT[i] for i in Tm) == OUT["MILP_max_unseparated_weight"]
log("MILP max unseparated weight:", OUT["MILP_max_unseparated_weight"])

# ---------------------------------------------------------------- brute force (numpy bitsets)
LO = np.uint64((1 << 64) - 1)
KILL_lo = np.array([k & ((1 << 64) - 1) for k in KILL], dtype=np.uint64)
KILL_hi = np.array([k >> 64 for k in KILL], dtype=np.uint64)


def brute(masks, idx_lists):
    M_lo = np.array([m & ((1 << 64) - 1) for m in masks], dtype=np.uint64)
    M_hi = np.array([m >> 64 for m in masks], dtype=np.uint64)
    nM_lo, nM_hi = ~M_lo, ~M_hi
    total, bad, eset = 0, [], set()
    for idx in idx_lists:
        idx = np.array(idx, dtype=np.int64)
        if idx.size == 0:
            continue
        e_lo = np.bitwise_and.reduce(KILL_lo[idx], axis=1)
        e_hi = np.bitwise_and.reduce(KILL_hi[idx], axis=1)
        total += idx.shape[0]
        eset.update(zip(e_lo.tolist(), e_hi.tolist()))
        sep = np.zeros(idx.shape[0], dtype=bool)
        for a in range(0, len(masks), 64):
            ok = ((e_lo[:, None] & nM_lo[None, a:a + 64]) == 0) & ((e_hi[:, None] & nM_hi[None, a:a + 64]) == 0)
            sep |= ok.any(axis=1)
        bad += [tuple(r) for r in idx[~sep].tolist()]
    return total, bad, len(eset)


W1 = [i for i in range(len(WORDS)) if WT[i] == 1]
W2 = [i for i in range(len(WORDS)) if WT[i] == 2]
assert len(W1) == 36 and len(W2) == 3


def minimal_ge5():
    yield list(combinations(W1, 5))
    yield [(a,) + t for a in W2 for t in combinations(W1, 3)]
    yield [p + (b,) for p in combinations(W2, 2) for b in W1]
    yield [tuple(W2)]


def exactly4():
    yield list(combinations(W1, 4))
    yield [(a,) + t for a in W2 for t in combinations(W1, 2)]
    yield [p for p in combinations(W2, 2)]


tot5, bad5, ne5 = brute(MASKS, minimal_ge5())
OUT["brute_minimal_weight>=5_collections"] = tot5
OUT["brute_distinct_eligible_sets"] = ne5
OUT["brute_unseparated_minimal_weight>=5"] = len(bad5)
assert not bad5
tot4, bad4, _ = brute(MASKS, exactly4())
OUT["brute_weight4_collections"] = tot4
OUT["brute_unseparated_weight4"] = len(bad4)
assert sorted(map(lambda t: tuple(sorted(t)), bad4)) == sorted(map(lambda t: tuple(sorted(t)), s4))
log("brute force:", tot5, "minimal >=5 collections,", ne5, "distinct eligible sets, unseparated", len(bad5),
    "; weight-4 unseparated", len(bad4), "(matches SAT enumeration)")

# ---------------------------------------------------------------- negative controls
MASKS6 = masks_for(expand(SEEDS[:6]))
_, bad6, _ = brute(MASKS6, minimal_ge5())
OUT["negctl_first6_unseparated_minimal_weight>=5"] = len(bad6)
OUT["negctl_first6_SAT_weight>=5_exists"] = bool(sat_solutions(MASKS6, 5))
assert bad6 and OUT["negctl_first6_SAT_weight>=5_exists"]
# drop-one-seed sensitivity: which seeds are individually necessary
need = []
for k in range(len(SEEDS)):
    mk = masks_for(expand(SEEDS[:k] + SEEDS[k + 1:]))
    need.append(bool(sat_solutions(mk, 5)))
OUT["seed_individually_necessary"] = need
log("negative control (first 6 seeds):", len(bad6), "unseparated; drop-one necessity", need)

# ---------------------------------------------------------------- final
cap = 4
OUT["cap"] = cap
OUT["lower_bound"] = -(-42 // cap)
OUT["elapsed_s"] = round(time.time() - T0, 2)
assert OUT["lower_bound"] == 11
out_path = sys.argv[1] if len(sys.argv) > 1 else "logs/lb_indep.json"
with open(out_path, "w") as f:
    json.dump(OUT, f, indent=1)
print(json.dumps(OUT, indent=1))
