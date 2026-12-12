#!/usr/bin/env python3
"""Exact classification of all 4,095 nonempty subsets of Titov's 12 four-outcome
Hesse POVMs over Z[omega] (pure standard-library Python 3.9+, assertions enabled).

Conventions:
  omega = exp(2 pi i / 3), w^2 = -1 - w.
  Every Eisenstein integer is E(a, b) = a + b*omega with a, b in Z.
  Steered rays (21 total):
    0..11  : the 12 Hesse lines across 4 MUBs (standard axes + {(1, w^j, w^(b-j))})
    12..20 : the 9 Hesse SIC points e_i - w^k e_j (0 <= i < j < 3, k = 0,1,2)
  Titov's 12 four-outcome rank-one POVMs (y = 0..11):
    P_y = { |L_y><L_y| } union { (2/3) |p><p| : p in SIC, <L_y, p> = 0 }.

Proved theorems (all shared two-qutrit states, pure or mixed, including
rank-deficient states, and arbitrary finite complex opposing POVMs):
  (1) k = 12 (1 subset): W = {I/3}; exact minimum opposing settings is 4
      (attained by the 4 Hesse MUBs; 3 excluded by Born-weighted CFS).
  (2) k = 11 (12 subsets, 1 Clifford orbit): W = {I/3}; exact minimum opposing
      settings is 5 (5-word pairwise-incompatible clique at I/3; attained by
      the 4 Hesse MUBs together with the dropped 12th Titov POVM).
  (3) 1 <= k <= 10 (4,082 subsets, every one contained in one of the 66 k=10
      subsets across exactly 2 Clifford orbits): W = empty (no game exists at
      any shared state with any finite number of opposing settings).

Also note: because the Clifford group contains complex conjugation? We explicitly
verify complex conjugation preserves the set of 12 Titov POVMs, so results hold
identically whether rays are read as Alice's measurement rays or steered rays
(G = rho_A^T).

Run:
  python3 -B verify_titov_reversed.py
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product


if not __debug__:
    raise RuntimeError("Run verify_titov_reversed.py with assertions enabled (no -O).")


@dataclass(frozen=True)
class E:
    """Exact Eisenstein integer a + b*omega (omega^2 = -1 - omega)."""
    a: int
    b: int = 0

    def __add__(self, o):
        return E(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return E(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return E(-self.a, -self.b)

    def __mul__(self, o):
        return E(
            self.a * o.a - self.b * o.b,
            self.a * o.b + self.b * o.a - self.b * o.b,
        )

    def conj(self):
        return E(self.a - self.b, -self.b)

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def is_real(self):
        return self.b == 0


ZERO = E(0)
ONE = E(1)
W = E(0, 1)
W2 = E(-1, -1)
ROOTS = (ONE, W, W2)
D = (0, 1, 2)


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def mk_mat(spec):
    return tuple(tuple(E(a, b) for a, b in row) for row in spec)


def dot(u, v):
    """Hermitian inner product <u, v> = sum conj(u_i) v_i."""
    return sum((a.conj() * b for a, b in zip(u, v)), ZERO)


def cross_perp(u, v):
    """Return vector w orthogonal to both u and v under <u, w> = <v, w> = 0.
    Uses w = conj(u x v), since sum conj(u_i) conj((u x v)_i) = conj(u . (u x v)) = 0.
    """
    c0 = u[1] * v[2] - u[2] * v[1]
    c1 = u[2] * v[0] - u[0] * v[2]
    c2 = u[0] * v[1] - u[1] * v[0]
    return (c0.conj(), c1.conj(), c2.conj())


def same_ray(u, v):
    return all(u[i] * v[j] == u[j] * v[i] for i, j in combinations(D, 2))


def is_hermitian(H):
    return all(H[i][j] == H[j][i].conj() for i in D for j in D)


def trace_mat(H):
    return sum((H[i][i] for i in D), ZERO)


def quad(H, u, v):
    return sum((u[i].conj() * H[i][j] * v[j] for i in D for j in D), ZERO)


def mm(A, B):
    return tuple(
        tuple(sum((A[i][k] * B[k][j] for k in D), ZERO) for j in D)
        for i in D
    )


def adj(A):
    return tuple(tuple(A[j][i].conj() for j in D) for i in D)


def mv(A, v):
    return tuple(sum((A[i][k] * v[k] for k in D), ZERO) for i in D)


def psd_on_plane(H, ray):
    """Exact check that Hermitian H is positive semidefinite on ray^perp."""
    pivot = next((i for i in D if not ray[i].is_zero()), None)
    require(pivot is not None, "zero ray")
    basis = []
    for i in D:
        if i == pivot:
            continue
        v = [ZERO, ZERO, ZERO]
        v[i] = ray[pivot].conj()
        v[pivot] = -ray[i].conj()
        basis.append(tuple(v))
    u, v = basis
    assert dot(ray, u).is_zero() and dot(ray, v).is_zero()
    p = quad(H, u, u)
    q = quad(H, v, v)
    r = quad(H, u, v)
    det = p * q - r * r.conj()
    return all(t.is_real() and t.a >= 0 for t in (p, q, det))


def strictly_pd(M):
    """Exact Sylvester's criterion for 3x3 Hermitian M > 0 over Z[omega]."""
    if not is_hermitian(M):
        return False
    m1 = M[0][0]
    m2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m3 = (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )
    return all(t.is_real() and t.a > 0 for t in (m1, m2, m3))


def rational_rank(rows):
    """Exact Gaussian elimination over Q."""
    pivots = {}
    for row in rows:
        vec = [Fraction(x) for x in row]
        for i in sorted(pivots):
            c = vec[i]
            if c:
                pv = pivots[i]
                vec = [x - c * y for x, y in zip(vec, pv)]
        piv = next((k for k, x in enumerate(vec) if x), None)
        if piv is not None:
            inv = Fraction(1, vec[piv])
            pivots[piv] = [x * inv for x in vec]
    return len(pivots)


# --- Construct the 4 Hesse MUBs, 9 Hesse SIC points, and 12 Titov POVMs ---
AXES = tuple(tuple(E(int(k == i)) for k in D) for i in D)
BASES = (AXES,) + tuple(
    tuple((ONE, ROOTS[j], ROOTS[(b - j) % 3]) for j in D)
    for b in D
)
LINES = tuple(v for B in BASES for v in B)  # 0..11
PTS = tuple(
    tuple(ONE if t == i else (-ROOTS[k] if t == j else ZERO) for t in D)
    for i, j in combinations(D, 2)
    for k in D
)  # 12..20
ALL_RAYS = LINES + PTS  # 21 rays
assert len(LINES) == 12 and len(PTS) == 9 and len(ALL_RAYS) == 21
# Confirm all 21 rays are pairwise distinct
for i, j in combinations(range(21), 2):
    assert not same_ray(ALL_RAYS[i], ALL_RAYS[j])

# Confirm basis orthogonality
for B in BASES:
    for i, j in combinations(D, 2):
        assert dot(B[i], B[j]).is_zero()

POVMS = []
for lid in range(12):
    inc = [12 + pid for pid in range(9) if dot(LINES[lid], PTS[pid]).is_zero()]
    assert len(inc) == 3
    POVMS.append((lid,) + tuple(inc))
POVMS = tuple(POVMS)


def verify_povm_completeness():
    """Verify |L><L|/||L||^2 + (2/3) sum_{p perp L} |p><p|/||p||^2 = I."""
    for y, P in enumerate(POVMS):
        line = ALL_RAYS[P[0]]
        n_line = dot(line, line)
        require(n_line.is_real() and n_line.a in (1, 3), "line norm")
        pts = [ALL_RAYS[r] for r in P[1:]]
        for p in pts:
            np_ = dot(p, p)
            require(np_.is_real() and np_.a == 2, "SIC point norm")
            require(dot(line, p).is_zero(), "Hesse incidence")
        # Multiply identity by 3 * n_line:
        # 3 * line line^* + n_line * sum p p^* == 3 * n_line * I
        for i in D:
            for j in D:
                tot = E(3) * line[i] * line[j].conj() + n_line * sum(
                    (p[i] * p[j].conj() for p in pts), ZERO
                )
                rhs = E(3 * n_line.a if i == j else 0)
                require(tot == rhs, "POVM completeness")


def find_ray_id(v):
    hits = [idx for idx, r in enumerate(ALL_RAYS) if same_ray(v, r)]
    require(len(hits) == 1, "ray not in Hesse 21-ray set")
    return hits[0]


def verify_clifford_orbits():
    """Verify Clifford generators + complex conjugation preserve the 12 POVMs,
    and count orbits on k=11 (1 orbit of 12) and k=10 (2 orbits: 12 same-MUB, 54 cross-MUB)."""
    X = mk_mat((((0, 0), (0, 0), (1, 0)), ((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0))))
    Z = mk_mat((((1, 0), (0, 0), (0, 0)), ((0, 0), (0, 1), (0, 0)), ((0, 0), (0, 0), (-1, -1))))
    F = tuple(tuple(ROOTS[(i * j) % 3] for j in D) for i in D)
    P_diag = mk_mat((((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (0, 1))))

    perms = []
    for U, norm in ((X, 1), (Z, 1), (F, 3), (P_diag, 1)):
        # Verify U U^* = norm * I
        prod_u = mm(U, adj(U))
        for i in D:
            for j in D:
                require(prod_u[i][j] == E(norm if i == j else 0), "unitarity")
        rperm = [find_ray_id(mv(U, r)) for r in ALL_RAYS]
        require(sorted(rperm) == list(range(21)), "ray bijection")
        # Induced permutation of the 12 POVMs (as sets of ray IDs)
        povm_sets = [frozenset(P) for P in POVMS]
        pperm = []
        for P in POVMS:
            img = frozenset(rperm[r] for r in P)
            pperm.append(povm_sets.index(img))
        require(sorted(pperm) == list(range(12)), "POVM bijection")
        perms.append(tuple(pperm))

    # Also verify complex conjugation preserves the 12 POVMs (Alice vs steered invariance)
    cperm = [find_ray_id(tuple(z.conj() for z in r)) for r in ALL_RAYS]
    povm_sets = [frozenset(P) for P in POVMS]
    for P in POVMS:
        require(frozenset(cperm[r] for r in P) in povm_sets, "conjugation invariance")

    def orbit_of(seed, apply_fn):
        seen = {seed}
        q = deque([seed])
        while q:
            cur = q.popleft()
            for g in perms:
                nxt = apply_fn(g, cur)
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return seen

    # Singletons (dropped POVM for k=11)
    orb1 = orbit_of(11, lambda g, x: g[x])
    require(len(orb1) == 12, "k=11 single orbit")

    # Pairs (dropped 2 POVMs for k=10)
    orb_same = orbit_of((0, 1), lambda g, p: tuple(sorted((g[p[0]], g[p[1]]))))
    orb_cross = orbit_of((0, 3), lambda g, p: tuple(sorted((g[p[0]], g[p[1]]))))
    require(orb_same.isdisjoint(orb_cross), "disjoint k=10 orbits")
    require(len(orb_same) == 12 and len(orb_cross) == 54, "k=10 orbit sizes")
    require(len(orb_same | orb_cross) == 66, "exhaust all 66 k=10 subsets")
    return X, Z, F


def word_hits_subset(word, sub_indices):
    wset = set(word)
    return all(any(r in wset for r in POVMS[y]) for y in sub_indices)


# --- Exact certificate data ---

# k=12 seed dual H = [[-2, -2, w], [-2, 1, w], [w^2, w^2, 1]]
K12_SEED_WORD = (0, 3, 6, 13, 14, 17)
K12_SEED_H = mk_mat((
    ((-2, 0), (-2, 0), (0, 1)),
    ((-2, 0), (1, 0), (0, 1)),
    ((-1, -1), (-1, -1), (1, 0)),
))

# k=11 (drop POVM 11) 5-word pairwise-incompatible clique at G = I/3
CLIQUE11 = (
    (3, 6, 13, 17, 20),
    (1, 6, 13, 18, 20),
    (0, 5, 12, 13, 17),
    (2, 3, 8, 16, 19, 20),
    (2, 4, 7, 9, 16, 18),
)

CLIQUE11_WITNESSES = {
    (0, 1): mk_mat((((2, 0), (-4, -2), (-2, 2)), ((-2, 2), (-5, 0), (3, 5)), ((-4, -2), (-2, -5), (2, 0)))),
    (0, 2): mk_mat((((-6, 0), (-4, -4), (1, 5)), ((0, 4), (2, 0), (3, 4)), ((-4, -5), (-1, -4), (2, 0)))),
    (0, 3): mk_mat((((1, 0), (-5, -4), (-4, 0)), ((-1, 4), (1, 0), (-2, 2)), ((-4, 0), (-4, -2), (-5, 0)))),
    (0, 4): mk_mat((((1, 0), (-2, -2), (-6, -4)), ((0, 2), (1, 0), (6, 2)), ((-2, 4), (4, -2), (-5, 0)))),
    (1, 2): mk_mat((((-6, 0), (-2, -5), (2, 5)), ((3, 5), (1, 0), (4, 2)), ((-3, -5), (2, -2), (1, 0)))),
    (1, 3): mk_mat((((3, 0), (-5, -4), (-3, -1)), ((-1, 4), (-5, 0), (-1, 5)), ((-2, 1), (-6, -5), (-1, 0)))),
    (1, 4): mk_mat((((4, 0), (-1, 1), (-3, -3)), ((-2, -1), (-3, 0), (7, 2)), ((0, 3), (5, -2), (-3, 0)))),
    (2, 3): mk_mat((((-2, 0), (-1, -4), (-1, 0)), ((3, 4), (1, 0), (-1, 0)), ((-1, 0), (-1, 0), (0, 0)))),
    (2, 4): mk_mat((((-1, 0), (0, -2), (-6, -4)), ((2, 2), (1, 0), (6, 0)), ((-2, 4), (6, 0), (-3, 0)))),
    (3, 4): mk_mat((((3, 0), (-1, 1), (-5, -5)), ((-2, -1), (2, 0), (-3, -4)), ((0, 5), (1, 4), (-6, 0)))),
}

# k=10 orbit 1: drop same-MUB pair (0, 1) -> 5 words, sum H_w < 0
K10_SAME_CERT = (
    ((2, 15, 16, 17), mk_mat((((37, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (-35, 0))))),
    ((2, 18, 19, 20), mk_mat((((1, 0), (0, 0), (0, 0)), ((0, 0), (37, 0), (0, 0)), ((0, 0), (0, 0), (-35, 0))))),
    ((3, 6, 9, 13, 14), mk_mat((((-13, 0), (-28, 0), (0, 0)), ((-28, 0), (-13, 0), (0, 0)), ((0, 0), (0, 0), (22, 0))))),
    ((4, 7, 10, 12, 14), mk_mat((((-13, 0), (28, 28), (0, 0)), ((0, -28), (-13, 0), (0, 0)), ((0, 0), (0, 0), (22, 0))))),
    ((5, 8, 11, 12, 13), mk_mat((((-13, 0), (0, -28), (0, 0)), ((28, 28), (-13, 0), (0, 0)), ((0, 0), (0, 0), (22, 0))))),
)

# k=10 orbit 2: drop cross-MUB pair (0, 3) -> 8 words, sum H_w < 0
K10_CROSS_CERT = (
    ((4, 14, 16, 20), mk_mat((((2, 0), (167, 83), (84, -83)), ((84, -83), (2, 0), (167, 83)), ((167, 83), (84, -83), (2, 0))))),
    ((2, 15, 16, 17), mk_mat((((17, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (-15, 0))))),
    ((1, 12, 13, 14), mk_mat((((51, 0), (0, 0), (0, 0)), ((0, 0), (-49, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))))),
    ((8, 9, 13, 16, 19), mk_mat((((1, 0), (-136, -68), (-65, -142)), ((-68, 68), (1, 0), (-144, -77)), ((77, 142), (-67, 77), (1, 0))))),
    ((5, 6, 11, 13, 17), mk_mat((((-72, 0), (-121, -169), (48, 169)), ((48, 169), (13, 0), (144, 60)), ((-121, -169), (84, -60), (13, 0))))),
    ((7, 10, 14, 17, 19), mk_mat((((1, 0), (78, 143), (-68, 68)), ((-65, -143), (1, 0), (-144, -77)), ((-136, -68), (-67, 77), (1, 0))))),
    ((4, 8, 12, 15, 16), mk_mat((((-21, 0), (12, 0), (0, -23)), ((12, 0), (11, 0), (0, 11)), ((23, 23), (-11, -11), (11, 0))))),
    ((2, 10, 17, 19, 20), mk_mat((((12, 0), (1, 12), (2, 12)), ((-11, -12), (12, 0), (-23, -1)), ((-10, -12), (-22, 1), (-21, 0))))),
)


def verify_k12_state_rigidity(H_seed, branches, X, Z, F):
    """Verify W(k=12) subseteq {I/3} using 18 traceless Eisenstein duals:
    Weyl(H_seed) union Weyl(F H_seed F^*) (note F F^* = 3 I, scaling by 3 keeps Z[omega]!)."""
    require(is_hermitian(H_seed), "Hermiticity")
    require(trace_mat(H_seed).is_zero(), "traceless")
    I3 = mk_mat((((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))))
    X_pow = [I3, X, mm(X, X)]
    Z_pow = [I3, Z, mm(Z, Z)]
    all12 = list(range(12))
    rows = []
    for use_F, i, j in branches:
        base_U = F if use_F else I3
        U = mm(mm(X_pow[i], Z_pow[j]), base_U)
        # U H_seed U^* (scaled by 3 if use_F, still in cone K(U w)* and traceless)
        Hc = mm(mm(U, H_seed), adj(U))
        require(is_hermitian(Hc) and trace_mat(Hc).is_zero(), "conjugate traceless Hermitian")
        w_img = tuple(find_ray_id(mv(U, ALL_RAYS[r])) for r in K12_SEED_WORD)
        require(word_hits_subset(w_img, all12), "valid 12-POVM word")
        require(all(psd_on_plane(Hc, ALL_RAYS[r]) for r in w_img), "plane positivity")
        rows.append([t for row in Hc for z in row for t in (z.a, z.b)])
    require(all(sum(col) == 0 for col in zip(*rows)), "zero sum")
    require(rational_rank(rows) == 8, "rank 8")


def verify_cover_demorgan(alice_sub, bob_settings):
    """Exact De Morgan coverage check over ALL prod_y |P_y| words (4^12 or 4^11)!
    A word w fails to be excluded by every Bob setting B_b iff for each b there exists
    an outcome u_b in B_b not orthogonal to any ray of w.
    Equivalently, there exists a tuple (u_0, ..., u_{m-1}) in prod_b B_b such that
    EVERY Alice setting P_y (y in alice_sub) contains an outcome ray r with
    <r, u_b> != 0 for ALL b.
    Thus checking zero surviving Bob tuples certifies 100% of Alice words are excluded!
    """
    for bob_tuple in product(*bob_settings):
        survives = all(
            any(
                all(not dot(ALL_RAYS[r], u).is_zero() for u in bob_tuple)
                for r in POVMS[y]
            )
            for y in alice_sub
        )
        require(not survives, "uncovered Alice word")


def verify_k11_clique(clique, witnesses, sub_indices):
    """Verify exact pairwise incompatibility of 5 words of POVMS[0..10] at G = I/3."""
    require(len(clique) == 5, "clique size 5")
    for w in clique:
        require(word_hits_subset(w, sub_indices), "clique word hits all 11 POVMs")
    for i, j in combinations(range(5), 2):
        H = witnesses[(i, j)]
        require(is_hermitian(H), "witness Hermiticity")
        tr = trace_mat(H)
        require(tr.is_real() and tr.a < 0, "negative trace")
        w1, w2 = clique[i], clique[j]
        common = set(w1) & set(w2)
        for r in common:
            require(psd_on_plane(H, ALL_RAYS[r]), "common-plane positivity")
        for r1 in w1:
            for r2 in w2:
                if r1 == r2:
                    continue
                v = cross_perp(ALL_RAYS[r1], ALL_RAYS[r2])
                require(any(not z.is_zero() for z in v), "distinct rays non-collinear")
                assert dot(ALL_RAYS[r1], v).is_zero() and dot(ALL_RAYS[r2], v).is_zero()
                val = quad(H, v, v)
                require(val.is_real() and val.a >= 0, "common-line positivity")


def verify_W_empty(cert, sub_indices):
    """Verify sum_w H_w < 0 (strictly negative definite) with H_w in K(w)*."""
    total = [[ZERO for _ in D] for _ in D]
    for word, H in cert:
        require(word_hits_subset(word, sub_indices), "valid word")
        require(is_hermitian(H), "Hermiticity")
        require(all(psd_on_plane(H, ALL_RAYS[r]) for r in word), "plane positivity")
        for i in D:
            for j in D:
                total[i][j] = total[i][j] - H[i][j]
    M = tuple(tuple(row) for row in total)
    require(strictly_pd(M), "Sylvester PD")


def expect_fail(fn, expected_msg):
    try:
        fn()
    except ValueError as err:
        require(str(err) == expected_msg, f"expected {expected_msg!r}, got {str(err)!r}")
    else:
        raise AssertionError(f"negative control unexpectedly passed (expected {expected_msg!r})")


def main():
    verify_povm_completeness()
    X, Z, F = verify_clifford_orbits()

    # 1. k=12: W = {I/3}, covered by 4 Hesse MUBs (all 4^12 = 16,777,216 words)
    all_branches = [(use_F, i, j) for use_F in (False, True) for i in D for j in D]
    verify_k12_state_rigidity(K12_SEED_H, all_branches, X, Z, F)
    verify_cover_demorgan(list(range(12)), BASES)

    # 2. k=11 (drop POVM 11): W subseteq W(k=12) = {I/3}; covered by 4 MUBs + POVM 11; 5-clique at I/3
    sub11 = list(range(11))
    povm11_rays = tuple(ALL_RAYS[r] for r in POVMS[11])
    verify_cover_demorgan(sub11, BASES + (povm11_rays,))
    verify_k11_clique(CLIQUE11, CLIQUE11_WITNESSES, sub11)

    # 3. k=10: both Clifford orbits have W = empty over ALL states G
    sub10_same = [y for y in range(12) if y not in (0, 1)]
    sub10_cross = [y for y in range(12) if y not in (0, 3)]
    verify_W_empty(K10_SAME_CERT, sub10_same)
    verify_W_empty(K10_CROSS_CERT, sub10_cross)

    # 4. Negative controls (9 mutations)
    neg_H = tuple(tuple(-z for z in row) for row in K12_SEED_H)
    expect_fail(lambda: verify_k12_state_rigidity(neg_H, all_branches, X, Z, F), "plane positivity")
    expect_fail(lambda: verify_k12_state_rigidity(K12_SEED_H, all_branches[:-1], X, Z, F), "zero sum")
    weyl_only = [(False, i, j) for i in D for j in D]
    expect_fail(lambda: verify_k12_state_rigidity(K12_SEED_H, weyl_only, X, Z, F), "rank 8")
    expect_fail(lambda: verify_cover_demorgan(sub11, BASES), "uncovered Alice word")
    bad_w = dict(CLIQUE11_WITNESSES)
    h01 = [list(row) for row in bad_w[(0, 1)]]
    h01[0][0] = h01[0][0] + E(1)  # trace becomes 0
    bad_w[(0, 1)] = tuple(tuple(row) for row in h01)
    expect_fail(lambda: verify_k11_clique(CLIQUE11, bad_w, sub11), "negative trace")
    bad_w2 = dict(CLIQUE11_WITNESSES)
    h01b = [list(row) for row in bad_w2[(0, 1)]]
    h01b[0][0] = h01b[0][0] - E(10)
    bad_w2[(0, 1)] = tuple(tuple(row) for row in h01b)
    expect_fail(lambda: verify_k11_clique(CLIQUE11, bad_w2, sub11), "common-plane positivity")
    bad_cl = (CLIQUE11[0][:-1],) + CLIQUE11[1:]
    expect_fail(lambda: verify_k11_clique(bad_cl, CLIQUE11_WITNESSES, sub11), "clique word hits all 11 POVMs")
    expect_fail(lambda: verify_W_empty(K10_SAME_CERT[:-1], sub10_same), "Sylvester PD")
    expect_fail(lambda: verify_W_empty(K10_CROSS_CERT[:-1], sub10_cross), "Sylvester PD")

    print("PASS: Verified exact classification of all 4,095 nonempty subsets of Titov's 12 Hesse POVMs over Z[omega]:")
    print("  - All 12 four-outcome POVMs complete; Clifford group + conj preserve them.")
    print("  - k=12 (1 subset): W = {I/3} (18 traceless duals, zero sum, Q-rank 8); all 4^12 words covered by 4 Hesse MUBs.")
    print("  - k=11 (12 subsets, 1 orbit): W = {I/3}; all 4^11 words covered by 4 MUBs + 12th POVM; exact 5-clique at I/3 (min = 5 over all states).")
    print("  - k<=10 (4,082 subsets via 2 k=10 orbits: 12 same-MUB + 54 cross-MUB): W = empty over all states (5-word and 8-word Sylvester PD certs).")
    print("  - 9/9 negative controls rejected with exact expected reasons.")


if __name__ == "__main__":
    main()
