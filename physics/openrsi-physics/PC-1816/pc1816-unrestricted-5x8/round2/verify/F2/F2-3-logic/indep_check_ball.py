#!/usr/bin/env python3
"""Independent re-implementation (adversarial verification of claim F2-3) of the
ball certificate check for the seven-basis configuration
   {standard basis} u {diag(1,1,zeta^b) F : b = 0..5},  zeta = exp(i pi/3).

Written from scratch; it shares no code with verify_ball.py.  Differences:
  * arithmetic in Z[s], s = sqrt(-3) (pairs (p, q) = p + q s), all vectors
    scaled by 2 so that everything is integral; Hermitian forms only need
    signs, so positive scalings are harmless;
  * lines deduplicated by an exact parallel test (cross product = 0), not by a
    canonical form;
  * plane positivity tested as "Q K Q is PSD" with Q = |a|^2 I - a a^+, via all
    seven principal minors (instead of a 2x2 compression on a basis of a^perp);
  * ball margin tested with r^2 = rn2/rd2 directly (no square roots);
  * the cap is recomputed by plain depth-first enumeration of ALL word subsets
    T whose eligible-generator set E(T) is not contained in any positivity mask
    (no merging of states), and the number of distinct E(T) is reported for
    comparison with verify_ball.py's 'unseparated_states'.
Both steering conventions (rays a = conj(u) and rays u) are run.
Usage: python3 indep_check_ball.py CERT.json [--bob 6] [--convention steered|plain]
"""
import argparse
import itertools
import json
import sys
import time


# ---------------------------------------------------------------- Z[s], s^2 = -3
def ad(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sb(x, y):
    return (x[0] - y[0], x[1] - y[1])


def ml(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cj(x):
    return (x[0], -x[1])


def ab2(x):                       # |x|^2
    return x[0] * x[0] + 3 * x[1] * x[1]


Z0 = (0, 0)
# twice the sixth roots of unity zeta^k, zeta = (1 + s)/2:  2 zeta^k
TWO_ZETA = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]


def two_zeta(k):
    return TWO_ZETA[k % 6]


def two_omega(k):                 # omega = zeta^2
    return TWO_ZETA[(2 * k) % 6]


def half_product(x2, y2):
    """(2x)(2y)/2 = 2xy for x, y sixth roots given as 2x, 2y (result integral)."""
    p = ml(x2, y2)
    assert p[0] % 2 == 0 and p[1] % 2 == 0
    return (p[0] // 2, p[1] // 2)


def herm_inner(u, v):             # u^+ v
    s = Z0
    for a, b in zip(u, v):
        s = ad(s, ml(cj(a), b))
    return s


def bil_cross(a, b):              # bilinear cross product
    return (sb(ml(a[1], b[2]), ml(a[2], b[1])),
            sb(ml(a[2], b[0]), ml(a[0], b[2])),
            sb(ml(a[0], b[1]), ml(a[1], b[0])))


def is_zero(v):
    return all(x == Z0 for x in v)


def parallel(u, v):
    return is_zero(bil_cross(u, v))


# ---------------------------------------------------------------- configuration from the definition
def outcome_vectors():
    """2 x outcome vectors u.  Basis 0: standard.  Basis 1+b: columns of diag(1,1,zeta^b) F times sqrt3,
    F_jk = omega^(jk)/sqrt3: column k = (1, omega^k, omega^(2k)), third entry times zeta^b."""
    bases = [[((2, 0), Z0, Z0), (Z0, (2, 0), Z0), (Z0, Z0, (2, 0))]]
    for b in range(6):
        B = []
        for k in range(3):
            B.append(((2, 0), two_omega(k), half_product(two_zeta(b), two_omega(2 * k))))
        bases.append(B)
    return bases


def from_omega_pair(z):
    """cert entry (a, b) = a + b omega, omega = (-1 + s)/2  ->  2(a + b omega) = (2a - b) + b s"""
    a, b = int(z[0]), int(z[1])
    return (2 * a - b, b)


def find_ray(rays, v):
    hits = [i for i, a in enumerate(rays) if parallel(a, v)]
    assert len(hits) == 1, hits
    return hits[0]


# ---------------------------------------------------------------- Hermitian matrices
def matmul(A, B):
    return [[ad(ad(ml(A[i][0], B[0][j]), ml(A[i][1], B[1][j])), ml(A[i][2], B[2][j])) for j in range(3)] for i in range(3)]


def psd_minors(M):
    """all principal minors of a 3x3 Hermitian matrix with entries in Z[s] >= 0"""
    for i in range(3):
        assert M[i][i][1] == 0
        if M[i][i][0] < 0:
            return False
    for i, j in ((0, 1), (0, 2), (1, 2)):
        d = M[i][i][0] * M[j][j][0] - ab2(M[i][j])
        if d < 0:
            return False
    # 3x3 determinant (real)
    det = Z0
    for p in itertools.permutations(range(3)):
        sgn = 1
        for x in range(3):
            for y in range(x + 1, 3):
                if p[x] > p[y]:
                    sgn = -sgn
        t = (sgn, 0)
        for r in range(3):
            t = ml(t, M[r][p[r]])
        det = ad(det, t)
    assert det[1] == 0
    return det[0] >= 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cert')
    ap.add_argument('--bob', type=int, default=6)
    ap.add_argument('--convention', choices=['steered', 'plain'], default='steered')
    ap.add_argument('--max-subsets', type=int, default=20_000_000)
    args = ap.parse_args()
    t0 = time.time()
    cert = json.load(open(args.cert))
    U = outcome_vectors()
    if args.convention == 'steered':
        bases = [[tuple(cj(x) for x in u) for u in B] for B in U]
    else:
        bases = [[tuple(u) for u in B] for B in U]
    rays = [a for B in bases for a in B]
    basis_of = [x for x, B in enumerate(bases) for _ in B]
    nr = len(rays)
    assert nr == 21
    # orthonormality structure
    for x, B in enumerate(bases):
        for a, b in itertools.combinations(B, 2):
            assert herm_inner(a, b) == Z0
        for a in B:
            # |2u|^2 = 4 (standard basis) or 4 * 3 (Fourier columns times sqrt3)
            assert herm_inner(a, a) == ((4, 0) if x == 0 else (12, 0))
    for i, j in itertools.combinations(range(nr), 2):
        assert not parallel(rays[i], rays[j]), 'rays not distinct'
    cross_orth = [(i, j) for i, j in itertools.combinations(range(nr), 2)
                  if basis_of[i] != basis_of[j] and herm_inner(rays[i], rays[j]) == Z0]
    # lines: common perpendiculars of all pairs of distinct rays
    lines = []
    for i, j in itertools.combinations(range(nr), 2):
        v = tuple(cj(x) for x in bil_cross(rays[i], rays[j]))     # conj(a_i x a_j): a_i^+ v = a_j^+ v = 0
        assert not is_zero(v)
        assert herm_inner(rays[i], v) == Z0 and herm_inner(rays[j], v) == Z0
        if not any(parallel(v, w) for w in lines):
            lines.append(v)
    nl = len(lines)
    inc = [frozenset(s for s in range(nr) if herm_inner(rays[s], v) == Z0) for v in lines]
    assert all(len(I) >= 2 for I in inc)
    ng = nl + nr
    # completeness: any vector orthogonal to >= 2 rays is one of the lines (checked by construction);
    # the plane projectors
    Qs = []
    for a in rays:
        n = herm_inner(a, a)
        assert n[1] == 0
        Q = [[sb((n[0], 0) if i == j else Z0, ml(a[i], cj(a[j]))) for j in range(3)] for i in range(3)]
        # Q a = |a|^2 a - a |a|^2 = 0
        for i in range(3):
            s_ = Z0
            for j in range(3):
                s_ = ad(s_, ml(Q[i][j], a[j]))
            assert s_ == Z0
        Qs.append(Q)

    # ------------------------------------------------ certificate: ray table, words
    tab = [[tuple(from_omega_pair(z) for z in a) for a in B] for B in cert['ray_table']]
    tab_idx = [[find_ray(rays, a) for a in B] for B in tab]
    tab_bases = sorted(sorted(basis_of[i] for i in B) for B in tab_idx)
    assert all(len(set(B)) == 1 for B in tab_bases), 'a table basis mixes configuration bases'
    assert sorted(B[0] for B in tab_bases) == list(range(7)), 'table bases are not the 7 configuration bases'
    assert all(len(set(B)) == 3 for B in tab_idx)
    words, weights = [], []
    for spec, wt in cert['weighted_words']:
        assert len(spec) == 7 and int(wt) == wt and wt > 0
        idx = [tab_idx[x][o] for x, o in enumerate(spec)]
        assert sorted(basis_of[i] for i in idx) == list(range(7)), 'not one ray per basis'
        words.append(frozenset(idx))
        weights.append(int(wt))
    assert len(set(words)) == len(words), 'duplicate words'
    total = sum(weights)
    elig = []
    for w in words:
        e = 0
        for l in range(nl):
            if inc[l] & w:
                e |= 1 << l
        for s in w:
            e |= 1 << (nl + s)
        elig.append(e)

    # ------------------------------------------------ separators
    rn2, rd2 = int(cert['radius_squared'][0]), int(cert['radius_squared'][1])
    masks = []
    margins = []
    for M in cert['separators']:
        K = [[from_omega_pair(M[i][j]) for j in range(3)] for i in range(3)]     # this is 2K
        for i in range(3):
            assert K[i][i][1] == 0
            for j in range(3):
                assert K[j][i] == cj(K[i][j]), 'not Hermitian'
        tr = K[0][0][0] + K[1][1][0] + K[2][2][0]
        fro2 = sum(ab2(K[i][j]) for i in range(3) for j in range(3))
        # need tr < 0 and tr^2 > r^2 (fro2 - tr^2/3)  <=>  3 rd2 tr^2 > rn2 (3 fro2 - tr^2)
        ok = tr < 0 and 3 * rd2 * tr * tr > rn2 * (3 * fro2 - tr * tr)
        if not ok:
            print(json.dumps({'verdict': 'FAIL', 'reason': 'ball margin fails'}))
            sys.exit(1)
        margins.append((3 * rd2 * tr * tr - rn2 * (3 * fro2 - tr * tr)) / (3 * rd2 * tr * tr))
        m = 0
        for l, v in enumerate(lines):
            q = herm_inner(v, [ad(ad(ml(K[i][0], v[0]), ml(K[i][1], v[1])), ml(K[i][2], v[2])) for i in range(3)])
            assert q[1] == 0
            if q[0] >= 0:
                m |= 1 << l
        for p, Q in enumerate(Qs):
            if psd_minors(matmul(matmul(Q, K), Q)):
                m |= 1 << (nl + p)
        masks.append(m)

    # remove dominated masks (pure speed-up; separated() is unchanged)
    ms = sorted(set(masks), key=lambda x: -bin(x).count('1'))
    keep = []
    for m in ms:
        if not any(m & ~k == 0 for k in keep):
            keep.append(m)

    def separated(E):
        for k in keep:
            if E & ~k == 0:
                return True
        return False

    # ------------------------------------------------ exhaustive DFS over unseparated word subsets
    ALL = (1 << ng) - 1
    n = len(words)
    order = sorted(range(n), key=lambda i: (weights[i], i))          # a different order from the certificate
    best = [0, ()]
    count = [0]
    Es = {ALL}
    size_hist = {}

    def dfs(start, E, wt, chosen):
        for t in range(start, n):
            i = order[t]
            E2 = E & elig[i]
            if separated(E2):
                continue
            count[0] += 1
            if count[0] > args.max_subsets:
                raise RuntimeError('subset cap exceeded')
            Es.add(E2)
            w2 = wt + weights[i]
            c2 = chosen + (i,)
            size_hist[len(c2)] = size_hist.get(len(c2), 0) + 1
            if w2 > best[0]:
                best[0], best[1] = w2, c2
            dfs(t + 1, E2, w2, c2)

    all_sep = separated(ALL)
    if not all_sep:
        dfs(0, ALL, 0, ())
    cap = best[0]
    ok = args.bob * cap < total
    out = {
        'verdict': 'OK' if ok else 'FAIL',
        'cert': args.cert,
        'convention': args.convention,
        'radius_squared': [rn2, rd2],
        'rays': nr, 'cross_basis_orthogonal_pairs': len(cross_orth),
        'lines': nl, 'generators': ng,
        'line_incidence_sizes': sorted({len(I) for I in inc}),
        'weighted_words': n, 'total_weight': total,
        'separators': len(masks), 'distinct_nondominated_masks': len(keep),
        'min_relative_ball_margin': min(margins) if margins else None,
        'ALL_separated': all_sep,
        'unseparated_nonempty_subsets': count[0],
        'distinct_E_of_unseparated_subsets_incl_empty': len(Es),
        'subset_size_histogram': dict(sorted(size_hist.items())),
        'cap': cap, 'argmax_words_cert_indices': list(best[1]),
        'bob': args.bob, 'bob_times_cap': args.bob * cap,
        'time_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
