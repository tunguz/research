#!/usr/bin/env python3
"""Independent re-implementation (auditor's own code, standard library only) of the
exact check behind claim F2-1.  It does NOT import any of the track's code.

Differences from the track's checker (verify_bp.py / verify_ball.py), on purpose:
  * arithmetic in Q(sqrt(-3)) in the basis {1, s}, s = sqrt(-3) (track: Z[w] basis {1, w});
    all inputs are doubled so that everything is an integer pair (P, Q) = P + Q s;
  * configuration rebuilt from the definition with exact 6th roots of unity;
  * special lines computed by exact Gaussian elimination (track: cross products);
  * the plane a^perp of a ray a in basis x is spanned by the OTHER TWO RAYS of basis x
    (track: perp(a, e_i) and perp(a, u1));
  * CAP recomputed by (i) a DP in reversed and in random word orders, (ii) an exact
    exhaustive check of the optimum produced by an ILP (separate script ilp_cap.py).
Output: JSON on stdout.
"""
import itertools
import json
import random
import sys
from fractions import Fraction as Fr


# ---------------- Q(s), s^2 = -3, integer pairs (P, Q) = P + Q s (no denominators here)
def m(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def a_(x, y):
    return (x[0] + y[0], x[1] + y[1])


def cj(x):
    return (x[0], -x[1])


def n2(x):
    return x[0] * x[0] + 3 * x[1] * x[1]


Z = (0, 0)


def zw_to_s2(e):
    """Z[w] pair (a, b) = a + b w, w = (-1 + s)/2 ; returns 2*(a + b w) = (2a - b) + b s."""
    a, b = int(e[0]), int(e[1])
    return (2 * a - b, b)


# exact 6th roots of unity zeta^j, doubled: 2*zeta^j
ROOT2 = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]


def root_frac(j):
    P, Q = ROOT2[j % 6]
    return (Fr(P, 2), Fr(Q, 2))


# Fraction versions for line computations
def fm(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def fs(x, y):
    return (x[0] - y[0], x[1] - y[1])


def finv(x):
    d = x[0] * x[0] + 3 * x[1] * x[1]
    return (x[0] / d, -x[1] / d)


def fcj(x):
    return (x[0], -x[1])


FZ = (Fr(0), Fr(0))
FO = (Fr(1), Fr(0))


def key(v):
    """canonical key of the complex line through v (Fraction pairs)."""
    k = next(i for i, x in enumerate(v) if x != FZ)
    iv = finv(v[k])
    return tuple(fm(x, iv) for x in v)


def to_int_vec(v):
    """scale a Fraction vector to an integer pair vector (positive real scale)."""
    import math
    den = 1
    for x in v:
        for t in x:
            den = den * t.denominator // math.gcd(den, t.denominator)
    return tuple((int(x[0] * den), int(x[1] * den)) for x in v)


def build_configuration():
    """bases as lists of steered rays a = conj(u), u = column k of diag(1,1,zeta^b) F
    (F_jk = w^(jk), w = zeta^2; the 1/sqrt3 is dropped).  Fraction pairs."""
    E = [(FO, FZ, FZ), (FZ, FO, FZ), (FZ, FZ, FO)]
    bases = [E]
    for b in range(6):
        B = []
        for k in range(3):
            u = (root_frac(0), root_frac(2 * k), root_frac(b + 4 * k))   # zeta^b * w^(2k) = zeta^(b + 4k)
            B.append(tuple(fcj(x) for x in u))
        bases.append(B)
    return bases


def finner(u, v):
    s = FZ
    for x, y in zip(u, v):
        p = fm(fcj(x), y)
        s = (s[0] + p[0], s[1] + p[1])
    return s


def nullvec(r1, r2):
    """nonzero v with r1.v = 0 and r2.v = 0 (rows are already conjugated), exact elimination."""
    M = [list(r1), list(r2)]
    piv = []
    row = 0
    for col in range(3):
        pr = next((i for i in range(row, 2) if M[i][col] != FZ), None)
        if pr is None:
            continue
        M[row], M[pr] = M[pr], M[row]
        iv = finv(M[row][col])
        M[row] = [fm(x, iv) for x in M[row]]
        for i in range(2):
            if i != row and M[i][col] != FZ:
                f = M[i][col]
                M[i] = [fs(M[i][j], fm(f, M[row][j])) for j in range(3)]
        piv.append(col)
        row += 1
        if row == 2:
            break
    assert len(piv) == 2, 'rays parallel'
    free = next(c for c in range(3) if c not in piv)
    v = [FZ, FZ, FZ]
    v[free] = FO
    for r, c in enumerate(piv):
        v[c] = (-M[r][free][0], -M[r][free][1])
    return tuple(v)


def qf(K, u, v):
    """u^dagger K v with integer pairs."""
    s = Z
    for i in range(3):
        if u[i] == Z:
            continue
        cu = cj(u[i])
        for j in range(3):
            if v[j] == Z or K[i][j] == Z:
                continue
            s = a_(s, m(m(cu, K[i][j]), v[j]))
    return s


def main():
    cert = json.load(open(sys.argv[1]))
    rnum, rden = 1, 5
    if len(sys.argv) > 3:
        rnum, rden = int(sys.argv[2]), int(sys.argv[3])
    out = {}
    bases = build_configuration()
    rays = [r for B in bases for r in B]
    basis_of = [x for x, B in enumerate(bases) for _ in B]
    # orthogonality inside bases, distinct lines
    for B in bases:
        for p, q in itertools.combinations(B, 2):
            assert finner(p, q) == FZ
    keys = [key(r) for r in rays]
    assert len(set(keys)) == 21
    # unitarity check of the definition (columns of diag(1,1,zeta^b) F are orthogonal with norm 3)
    for B in bases[1:]:
        for r in B:
            assert finner(r, r) == (Fr(3), Fr(0))
    # special lines: common perpendicular of every pair of distinct rays
    lines = {}
    for i, j in itertools.combinations(range(21), 2):
        v = nullvec(tuple(fcj(x) for x in rays[i]), tuple(fcj(x) for x in rays[j]))
        assert finner(rays[i], v) == FZ and finner(rays[j], v) == FZ
        lines.setdefault(key(v), v)
    lines = list(lines.values())
    inc = [frozenset(s for s in range(21) if finner(rays[s], v) == FZ) for v in lines]
    out['n_lines'] = len(lines)
    out['line_incidence_hist'] = {str(k): sum(1 for I in inc if len(I) == k) for k in sorted({len(I) for I in inc})}
    # completeness: any v orthogonal to >= 2 rays is one of the lines (by construction); sanity: every
    # pair of rays has its common perpendicular in the list
    lkeys = {key(v): idx for idx, v in enumerate(lines)}
    for i, j in itertools.combinations(range(21), 2):
        v = nullvec(tuple(fcj(x) for x in rays[i]), tuple(fcj(x) for x in rays[j]))
        assert i in inc[lkeys[key(v)]] and j in inc[lkeys[key(v)]]
    L = [to_int_vec(v) for v in lines]
    R = [to_int_vec(r) for r in rays]
    # planes: other two rays of the same basis
    planes = []
    for s in range(21):
        x = basis_of[s]
        others = [t for t in range(21) if basis_of[t] == x and t != s]
        p, q = R[others[0]], R[others[1]]
        planes.append((p, q))
        # p, q orthogonal to ray s and to each other, nonzero
        assert qf([[(1, 0), Z, Z], [Z, (1, 0), Z], [Z, Z, (1, 0)]], R[s], p) == Z
        assert qf([[(1, 0), Z, Z], [Z, (1, 0), Z], [Z, Z, (1, 0)]], R[s], q) == Z
        assert qf([[(1, 0), Z, Z], [Z, (1, 0), Z], [Z, Z, (1, 0)]], p, q) == Z
    # ray table of the certificate -> my ray indices
    tab = []
    for B in cert['ray_table']:
        row = []
        for r in B:
            v = tuple((Fr(zw_to_s2(e)[0], 2), Fr(zw_to_s2(e)[1], 2)) for e in r)
            row.append(keys.index(key(v)))
        tab.append(row)
    # the table must be a partition into my bases
    assert sorted(sorted(row) for row in tab) == sorted(sorted(range(3 * x, 3 * x + 3)) for x in range(7))
    out['ray_table_matches_configuration'] = True
    # the table's basis order relative to the steered configuration (informative only)
    out['table_basis_to_config_basis'] = [basis_of[row[0]] for row in tab]

    def word(spec):
        assert len(spec) == 7
        S = [tab[x][o] for x, o in enumerate(spec)]
        assert sorted(basis_of[s] for s in S) == list(range(7))
        return S

    def herm(Mz):
        K = [[zw_to_s2(Mz[i][j]) for j in range(3)] for i in range(3)]
        for i in range(3):
            assert K[i][i][1] == 0
            for j in range(3):
                assert K[j][i] == cj(K[i][j])
        return K

    def psd_on_plane(K, pl):
        p, q = pl
        x11, x22, x12 = qf(K, p, p), qf(K, q, q), qf(K, p, q)
        assert x11[1] == 0 and x22[1] == 0
        return x11[0] >= 0 and x22[0] >= 0 and x11[0] * x22[0] - n2(x12) >= 0

    # 1. cuts
    cuts = []
    bad_cuts = 0
    for c in cert['cuts']:
        H = herm(c['H'])
        S = word(c['word'])
        for s in S:
            if not psd_on_plane(H, planes[s]):
                bad_cuts += 1
        cuts.append(H)
    out['cuts'] = len(cuts)
    out['invalid_cut_planes'] = bad_cuts
    assert bad_cuts == 0

    # 2./3. separators
    masks = []
    margin_fail = 0
    neg_c = 0
    for sp in cert['separators']:
        Kp = herm(sp['Kp'])
        Q, S = int(sp['Q']), int(sp['S'])
        assert Q > 0 and S > 0
        tr = sum(Kp[i][i][0] for i in range(3))                      # doubled
        fro = sum(n2(Kp[i][j]) for i in range(3) for j in range(3))  # 4x
        # need tr < 0 and r^2 (fro - tr^2/3) < tr^2  <=>  rnum^2 (3 fro - tr^2) < 3 rden^2 tr^2
        if not (tr < 0 and rnum * rnum * (3 * fro - tr * tr) < 3 * rden * rden * tr * tr):
            margin_fail += 1
        K = [[(Q * Kp[i][j][0], Q * Kp[i][j][1]) for j in range(3)] for i in range(3)]
        for idx, cc in sp['c']:
            cc = int(cc)
            if cc < 0:
                neg_c += 1
            H = cuts[idx]
            for i in range(3):
                for j in range(3):
                    K[i][j] = (K[i][j][0] - S * cc * H[i][j][0], K[i][j][1] - S * cc * H[i][j][1])
        msk = 0
        for l, v in enumerate(L):
            q = qf(K, v, v)
            assert q[1] == 0
            if q[0] >= 0:
                msk |= 1 << l
        for s in range(21):
            if psd_on_plane(K, planes[s]):
                msk |= 1 << (len(L) + s)
        masks.append(msk)
    out['separators'] = len(masks)
    out['margin_failures'] = margin_fail
    out['negative_c'] = neg_c
    assert margin_fail == 0 and neg_c == 0
    nl = len(L)
    ng = nl + 21

    def elig(S):
        e = 0
        for l in range(nl):
            if inc[l] & set(S):
                e |= 1 << l
        for s in S:
            e |= 1 << (nl + s)
        return e

    words = [(elig(word(w)), int(wt)) for w, wt in cert['weighted_words']]
    assert all(wt > 0 for _, wt in words)
    assert len({tuple(w) for w, _ in cert['weighted_words']}) == len(words)
    total = sum(wt for _, wt in words)
    out['weighted_words'] = len(words)
    out['total_weight'] = total
    # drop dominated masks (subset of another) to speed up; separation is 'E subset of some mask'
    um = sorted(set(masks), key=lambda x: -bin(x).count('1'))
    keep = []
    for x in um:
        if not any(x & ~y == 0 for y in keep):
            keep.append(x)
    out['distinct_maximal_masks'] = len(keep)

    def separated(E):
        for y in keep:
            if E & ~y == 0:
                return True
        return False

    def cap_dp(order):
        best = {(1 << ng) - 1: 0}
        for idx in order:
            e, wt = words[idx]
            add = {}
            for E, val in best.items():
                E2 = E & e
                v2 = val + wt
                if v2 > best.get(E2, -1) and v2 > add.get(E2, -1):
                    add[E2] = v2
            for E2, v2 in add.items():
                if not separated(E2):
                    best[E2] = v2
        return max(best.values()), len(best)

    caps = {}
    c1, n1 = cap_dp(list(reversed(range(len(words)))))
    caps['reversed'] = [c1, n1]
    rng = random.Random(12345)
    for t in range(2):
        order = list(range(len(words)))
        rng.shuffle(order)
        caps['random%d' % t] = list(cap_dp(order))
    out['cap_runs'] = caps
    cap = max(v[0] for v in caps.values())
    assert all(v[0] == cap for v in caps.values())
    out['cap'] = cap
    out['bob6_ok'] = 6 * cap < total
    out['bob7_ok'] = 7 * cap < total
    # dump masks and eligibility for the ILP cross-check
    json.dump({'masks': [str(x) for x in keep], 'elig': [str(e) for e, _ in words], 'wt': [w for _, w in words],
               'ng': ng}, open(sys.argv[1].rsplit('/', 1)[-1].replace('.json', '') + '_indep_masks.json', 'w'))
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
