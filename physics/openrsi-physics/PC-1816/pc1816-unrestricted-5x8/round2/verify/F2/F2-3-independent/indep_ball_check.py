#!/usr/bin/env python3
"""Independent exact re-check of the ball-only certificates of claim F2-3.

Written from scratch (does not import or copy the track's checker).  Only the
certificate JSON is read as input data.

Claim: for the seven Alice bases {standard} u {diag(1,1,zeta^b) F : b=0..5}
(zeta = exp(i pi/3), F_jk = w^{jk}/sqrt3, w = exp(2 pi i/3)), any shared state
with a pure component whose Alice marginal G (trace 1) has ||3G - I||_F <= r,
and any finite Bob POVMs: with <= 6 Bob inputs no game is won with prob. 1
quantumly while having no perfect classical strategy.

Independent design choices (deliberately different from the track):
  * field Q(s), s = sqrt(-3), elements x + y s with Fraction x, y (track: Z[w]
    pairs a + b w);
  * common perpendicular lines from an exact Gaussian-elimination null space
    (track: cross products);
  * plane positivity: K restricted to a^perp is PSD iff
        |a|^2 Tr K - a^+ K a >= 0   and   a^+ adj(K) a >= 0
    (trace and determinant of the compression; adjugate identity), the
    track uses an explicit 2x2 Gram matrix;
  * exact cap by a memoised backward recursion over (word index, generator
    set) (track: forward dictionary DP) plus an independent MILP (HiGHS)
    cross-check and a witness check;
  * the configuration is built from the definition in the claim and compared
    with the round-one reference entry numerically.
"""
import json
import sys
import itertools
from fractions import Fraction as Fr

sys.setrecursionlimit(100000)

# ----------------------------------------------------------- field Q(sqrt(-3))
ZERO = (Fr(0), Fr(0))
ONE = (Fr(1), Fr(0))


def fadd(u, v):
    return (u[0] + v[0], u[1] + v[1])


def fsub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def fmul(u, v):
    return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def fconj(u):
    return (u[0], -u[1])


def fnorm(u):  # |u|^2
    return u[0] * u[0] + 3 * u[1] * u[1]


def finv(u):
    n = fnorm(u)
    assert n != 0
    return (u[0] / n, -u[1] / n)


def fpow(u, k):
    r = ONE
    for _ in range(k):
        r = fmul(r, u)
    return r


ZETA = (Fr(1, 2), Fr(1, 2))     # exp(i pi/3) = 1/2 + (1/2) sqrt(-3)
OMEGA = (Fr(-1, 2), Fr(1, 2))   # exp(2 pi i/3)
assert fmul(ZETA, ZETA) == OMEGA
assert fpow(ZETA, 6) == ONE and fpow(OMEGA, 3) == ONE and fpow(ZETA, 3) == (Fr(-1), Fr(0))


def herm(u, v):  # <u, v> = sum conj(u_i) v_i
    s = ZERO
    for a, b in zip(u, v):
        s = fadd(s, fmul(fconj(a), b))
    return s


def canon(v):
    k = next(i for i, x in enumerate(v) if x != ZERO)
    inv = finv(v[k])
    return tuple(fmul(x, inv) for x in v)


def null_vector(rows):
    """exact null vector of a 2x3 matrix of rank 2 over Q(s) (Gaussian elimination)."""
    M = [list(r) for r in rows]
    piv_cols = []
    r = 0
    for c in range(3):
        p = next((i for i in range(r, len(M)) if M[i][c] != ZERO), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = finv(M[r][c])
        M[r] = [fmul(x, inv) for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != ZERO:
                f = M[i][c]
                M[i] = [fsub(x, fmul(f, y)) for x, y in zip(M[i], M[r])]
        piv_cols.append(c)
        r += 1
    assert len(piv_cols) == 2, 'rank deficient'
    free = [c for c in range(3) if c not in piv_cols][0]
    v = [ZERO, ZERO, ZERO]
    v[free] = ONE
    for i, c in enumerate(piv_cols):
        v[c] = fsub(ZERO, M[i][free])
    return tuple(v)


def to_int_vec(v):
    """scale a Q(s) vector by a positive integer so that all coordinates are integers;
    returns list of integer pairs (x, y) meaning x + y s."""
    L = 1
    for x in v:
        for t in x:
            L = L * t.denominator // __import__('math').gcd(L, t.denominator)
    out = []
    for x in v:
        a, b = x[0] * L, x[1] * L
        assert a.denominator == 1 and b.denominator == 1
        out.append((int(a), int(b)))
    return out


# ----------------------------------------------------------- configuration
def build_configuration():
    E = [(ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)]
    bases = [E]
    for b in range(6):
        B = []
        for k in range(3):
            u = (ONE, fpow(OMEGA, k), fmul(fpow(ZETA, b), fpow(OMEGA, 2 * k)))  # column k of diag(1,1,zeta^b) F (times sqrt3)
            B.append(tuple(fconj(x) for x in u))                                 # steered ray a = conj(u)
        bases.append(B)
    return bases


# ----------------------------------------------------------- integer fast path
# Separator entries are converted to the representation (p, q) meaning (p + q s)/2.
def track_pair_to_pq(z):
    a, b = int(z[0]), int(z[1])      # a + b w,  w = (-1 + s)/2
    return (2 * a - b, b)


def outer_int(v):
    """V[j][i] = v_j conj(v_i) as integer pairs (x, y) meaning x + y s."""
    V = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            a = v[j]
            c = (v[i][0], -v[i][1])
            V[j][i] = (a[0] * c[0] - 3 * a[1] * c[1], a[0] * c[1] + a[1] * c[0])
    return V


def tr_KV2(K, V):
    """2 * Tr(K V) for K in (p,q)/2 representation and V in integer (x,y) representation.
    returns (real, imag) integer pair of 2*Tr(KV) in basis (1, s)."""
    re = 0
    im = 0
    for i in range(3):
        for j in range(3):
            p, q = K[i][j]
            x, y = V[j][i]
            re += p * x - 3 * q * y
            im += p * y + q * x
    return re, im


def adj4(K):
    """4 * adj(K) in integer (X, Y) representation (X + Y s), K in (p,q)/2 representation."""
    def m(u, v):  # (u/2)(v/2)*4 = u v in (1, s) basis
        return (u[0] * v[0] - 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def det2(a, b, c, d):  # a d - b c
        x = m(a, d)
        y = m(b, c)
        return (x[0] - y[0], x[1] - y[1])
    A = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            # adj_ij = (-1)^{i+j} * minor(K) deleting row j, column i
            rows = [r for r in range(3) if r != j]
            cols = [c for c in range(3) if c != i]
            d = det2(K[rows[0]][cols[0]], K[rows[0]][cols[1]], K[rows[1]][cols[0]], K[rows[1]][cols[1]])
            if (i + j) % 2:
                d = (-d[0], -d[1])
            A[i][j] = d
    return A


def tr_AV(A, V):
    """Tr(A V) with A, V both integer (x, y) representation -> integer pair."""
    re = 0
    im = 0
    for i in range(3):
        for j in range(3):
            X, Y = A[i][j]
            x, y = V[j][i]
            re += X * x - 3 * Y * y
            im += X * y + Y * x
    return re, im


def ball_margin(K, rnum, rden):
    """Tr(K G) < 0 for every trace-one Hermitian G with ||3G - I||_F <= r ?
    3 Tr(KG) = Tr K + <K0, 3G - I>_F,  max over the ball of the second term = r ||K0||_F.
    returns (ok, trK, ||K0||^2) exactly."""
    trK = sum(Fr(K[i][i][0], 2) for i in range(3))
    fro2 = Fr(0)
    for i in range(3):
        for j in range(3):
            p, q = K[i][j]
            fro2 += Fr(p * p + 3 * q * q, 4)
    k0sq = fro2 - trK * trK / 3
    r2 = Fr(rnum * rnum, rden * rden)
    ok = (trK < 0) and (trK * trK > r2 * k0sq)
    return ok, trK, k0sq


def main(cert_path, out_json, bob=6, extra_controls=True):
    log = {}
    cert = json.load(open(cert_path))
    bases = build_configuration()
    rays = [a for B in bases for a in B]
    basis_of = [x for x, B in enumerate(bases) for _ in B]
    # orthonormality (unnormalised: <a,a> = const, <a,b> = 0 within a basis)
    for B in bases:
        for a, b in itertools.combinations(B, 2):
            assert herm(a, b) == ZERO
    keys = [canon(a) for a in rays]
    assert len(set(keys)) == 21
    ray_index = {k: i for i, k in enumerate(keys)}
    # closure under complex conjugation (steered convention immaterial)
    bset = {frozenset(canon(a) for a in B) for B in bases}
    conj_closed = all(frozenset(canon(tuple(fconj(x) for x in a)) for a in B) in bset for B in bases)
    log['configuration_conjugation_closed'] = conj_closed

    # common perpendicular lines of every pair of distinct rays (any two settings, incl. the same one)
    lines = {}
    for i, j in itertools.combinations(range(21), 2):
        v = null_vector([[fconj(x) for x in rays[i]], [fconj(x) for x in rays[j]]])
        assert herm(rays[i], v) == ZERO and herm(rays[j], v) == ZERO
        lines.setdefault(canon(v), v)
    line_list = list(lines.values())
    nl = len(line_list)
    inc = []
    for v in line_list:
        inc.append(frozenset(s for s in range(21) if herm(rays[s], v) == ZERO))
    assert all(len(I) >= 2 for I in inc)
    ng = nl + 21
    log['special_lines'] = nl
    log['lines_by_incidence_size'] = {str(k): sum(1 for I in inc if len(I) == k) for k in sorted({len(I) for I in inc})}
    log['lines_meeting_two_settings'] = sum(1 for I in inc if len({basis_of[s] for s in I}) >= 2)

    # integer data for the fast loop
    line_V = [outer_int(to_int_vec(v)) for v in line_list]
    ray_int = [to_int_vec(a) for a in rays]
    ray_V = [outer_int(a) for a in ray_int]
    ray_n = [sum(x * x + 3 * y * y for x, y in a) for a in ray_int]

    # ---------------- certificate data
    rn2, rd2 = cert['radius_squared']
    import math
    rnum, rden = math.isqrt(rn2), math.isqrt(rd2)
    assert rnum * rnum == rn2 and rden * rden == rd2
    log['radius'] = '%d/%d' % (rnum, rden)
    # ray table -> my ray indices (Z[w] pairs a + b w -> Q(s))
    def track_elem(z):
        a, b = Fr(int(z[0])), Fr(int(z[1]))
        return fadd((a, Fr(0)), fmul((b, Fr(0)), OMEGA))
    tab = [[tuple(track_elem(z) for z in a) for a in B] for B in cert['ray_table']]
    tab_idx = [[ray_index[canon(a)] for a in B] for B in tab]   # KeyError if a ray is foreign
    for B in tab_idx:
        assert len({basis_of[s] for s in B}) == 1, 'table basis mixes settings'
    assert sorted(basis_of[B[0]] for B in tab_idx) == list(range(7)), 'table does not list each setting once'
    words = []
    for spec, wt in cert['weighted_words']:
        assert len(spec) == 7
        assert isinstance(wt, int) and wt > 0
        S = frozenset(tab_idx[x][o] for x, o in enumerate(spec))
        assert len({basis_of[s] for s in S}) == 7, 'not a word'
        words.append((S, wt))
    assert len({S for S, _ in words}) == len(words), 'duplicate words'
    total = sum(wt for _, wt in words)
    log['weighted_words'] = len(words)
    log['total_weight'] = total
    log['claimed_total_weight'] = cert.get('total_weight')
    log['claimed_cap'] = cert.get('cap')

    def elig_mask(S):
        m = 0
        for l in range(nl):
            if inc[l] & S:
                m |= 1 << l
        for s in S:
            m |= 1 << (nl + s)
        return m
    elig = [elig_mask(S) for S, _ in words]
    wts = [wt for _, wt in words]

    # ---------------- separators
    seps = []
    for M in cert['separators']:
        K = [[track_pair_to_pq(M[i][j]) for j in range(3)] for i in range(3)]
        for i in range(3):
            assert K[i][i][1] == 0, 'diagonal not real'
            for j in range(3):
                assert K[j][i] == (K[i][j][0], -K[i][j][1]), 'not Hermitian'
        seps.append(K)
    log['separators'] = len(seps)

    margins = [ball_margin(K, rnum, rden) for K in seps]
    nfail = sum(1 for ok, _, _ in margins if not ok)
    log['ball_margin_failures'] = nfail
    # largest radius supported by every separator: min (TrK)^2 / ||K0||^2 (squared)
    rstar2 = min(t * t / k for ok, t, k in margins if t < 0 and k > 0) if all(t < 0 for _, t, _ in margins) else None
    log['max_radius_supported_by_all_separators'] = float(rstar2) ** 0.5 if rstar2 is not None else None

    masks = []
    zero_ties = 0
    for K in seps:
        m = 0
        for l, V in enumerate(line_V):
            re, im = tr_KV2(K, V)
            assert im == 0
            if re >= 0:
                m |= 1 << l
            if re == 0:
                zero_ties += 1
        A4 = adj4(K)
        trK2 = sum(K[i][i][0] for i in range(3))     # 2 Tr K
        for s in range(21):
            re, im = tr_KV2(K, ray_V[s])              # 2 a^+ K a
            assert im == 0
            t1 = ray_n[s] * trK2 - re                 # 2 (|a|^2 Tr K - a^+ K a)
            d4, dim = tr_AV(A4, ray_V[s])             # 4 a^+ adj(K) a
            assert dim == 0
            if t1 >= 0 and d4 >= 0:
                m |= 1 << (nl + s)
        masks.append(m)
    log['exact_zero_line_values'] = zero_ties

    # ---------------- exact cap: memoised backward recursion
    sep_cache = {}

    def separated(E):
        r = sep_cache.get(E)
        if r is None:
            r = False
            for mk in masks:
                if E & ~mk == 0:
                    r = True
                    break
            sep_cache[E] = r
        return r
    n = len(words)
    memo = {}

    def best(i, E):
        if i == n:
            return 0
        key = (i, E)
        v = memo.get(key)
        if v is not None:
            return v
        r = best(i + 1, E)
        E2 = E & elig[i]
        if not separated(E2):
            r = max(r, wts[i] + best(i + 1, E2))
        memo[key] = r
        return r
    full = (1 << ng) - 1
    cap = best(0, full)
    # witness
    T = []
    E = full
    i = 0
    while i < n:
        E2 = E & elig[i]
        if not separated(E2) and wts[i] + best(i + 1, E2) == best(i, E):
            T.append(i)
            E = E2
        i += 1
    wsum = sum(wts[i] for i in T)
    assert wsum == cap
    Ew = full
    for i in T:
        Ew &= elig[i]
    assert not separated(Ew)
    log['cap_exact'] = cap
    log['cap_witness_words'] = T
    log['memo_states'] = len(memo)
    log['separation_tests'] = len(sep_cache)
    log['bob_settings'] = bob
    log['bob_times_cap'] = bob * cap
    log['verdict'] = 'OK' if bob * cap < total and nfail == 0 else 'FAIL'
    log['seven_settings_control'] = 'would pass' if 7 * cap < total else 'fails (7*cap >= total), as expected'

    # ---------------- MILP cross-check (numerical, independent formulation)
    try:
        import numpy as np
        from scipy.optimize import milp, LinearConstraint, Bounds
        from scipy.sparse import lil_matrix
        nv = n + ng
        rows = []
        for w in range(n):
            for g in range(ng):
                if not (elig[w] >> g) & 1:
                    rows.append(('xy', w, g))
        A = lil_matrix((len(rows) + len(masks), nv))
        lb = []
        ub = []
        for r, (_, w, g) in enumerate(rows):
            A[r, w] = 1
            A[r, n + g] = 1
            lb.append(-np.inf)
            ub.append(1)
        for k, mk in enumerate(masks):
            r = len(rows) + k
            for g in range(ng):
                if not (mk >> g) & 1:
                    A[r, n + g] = 1
            lb.append(1)
            ub.append(np.inf)
        c = np.zeros(nv)
        c[:n] = -np.array(wts, dtype=float)
        res = milp(c, constraints=LinearConstraint(A.tocsr(), lb, ub), integrality=np.ones(nv),
                   bounds=Bounds(0, 1), options={'disp': False, 'time_limit': 300})
        log['milp_status'] = int(res.status)
        log['milp_cap'] = float(-res.fun) if res.x is not None else None
    except Exception as ex:  # pragma: no cover
        log['milp_error'] = repr(ex)

    # ---------------- negative controls (own)
    if extra_controls:
        # (a) every other separator dropped
        sub = masks[::2]
        sc = {}
        def sep2(E):
            r = sc.get(E)
            if r is None:
                r = any(E & ~mk == 0 for mk in sub)
                sc[E] = r
            return r
        memo2 = {}
        def best2(i, E):
            if i == n:
                return 0
            key = (i, E)
            v = memo2.get(key)
            if v is not None:
                return v
            r = best2(i + 1, E)
            E2 = E & elig[i]
            if not sep2(E2):
                r = max(r, wts[i] + best2(i + 1, E2))
            memo2[key] = r
            return r
        cap2 = best2(0, full)
        log['control_half_separators_cap'] = cap2
        log['control_half_separators_verdict'] = 'OK' if bob * cap2 < total else 'FAIL'
        # (b) sign-flipped separators fail the ball margin
        flipped = [[[(-z[0], -z[1]) for z in row] for row in K] for K in seps]
        log['control_flipped_margin_failures'] = sum(1 for K in flipped if not ball_margin(K, rnum, rden)[0])
        # (c) doubled radius
        log['control_double_radius_margin_failures'] = sum(1 for K in seps if not ball_margin(K, 2 * rnum, rden)[0])
    if out_json:
        json.dump(log, open(out_json, 'w'), indent=1)
        print(json.dumps(log))
    main.data = (elig, wts, masks, ng)
    return log


if __name__ == '__main__':
    bob = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    main(sys.argv[1], sys.argv[2], bob=bob)
