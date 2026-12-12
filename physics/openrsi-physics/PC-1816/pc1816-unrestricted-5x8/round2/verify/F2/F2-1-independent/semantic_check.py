#!/usr/bin/env python3
"""Cross-checks of claim F2-1 by different methods (own code; imports only my
indep_check.py helpers and reads the certificate JSON).

 S1  ILP (HiGHS via scipy.milp): max weight of a weighted-word set T with
     E(T) not inside any separator mask -- different algorithm from the DFS
     (numerical solver, integer data).
 S2  genuine quantum strategies: at fixed states G (I/3 and points of the
     ball that satisfy the certificate's cuts) find word sets T that ONE Bob
     setting really excludes (G = sum c_l v_l v_l^+ over lines hitting every
     word of T, plus sampled rank-one terms inside planes a^perp of rays common
     to T; LP feasibility, an inner approximation of C(T)), maximising the
     weighted-word weight by branch and bound.  Every such T must have weight
     <= the certificate cap (212) for G in ball n W'.
 S3  exact: every orthonormal triple of special lines is a projective Bob
     measurement at G = I/3; its excluded set must have weight <= cap.
Usage: semantic_check.py CERT.json OUT.json
"""
import itertools
import json
import sys
import time

import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from indep_check import (build_configuration, special_lines, projector, psd_on_plane, read_matrix,  # noqa: E402
                         hform, from_ab, e_check, e_int, e_mul, e_sub, herm_inner, parallel, is_hermitian, Z0)


def to_c(x):
    return complex(x[0] / 2.0, x[1] * np.sqrt(3) / 2.0)


def main():
    cert_path, out_path = sys.argv[1], sys.argv[2]
    t0 = time.time()
    cert = json.load(open(cert_path))
    bases, rays, basis_of = build_configuration()
    lines, inc = special_lines(rays)
    planes = [projector(a) for a in rays]
    nl, nr = len(lines), len(rays)
    ng = nl + nr

    def ray_id(v):
        ids = [s for s, a in enumerate(rays) if parallel(a, v)]
        assert len(ids) == 1
        return ids[0]

    tab = [[ray_id(tuple(e_check(from_ab(z)) for z in r)) for r in B] for B in cert['ray_table']]
    cuts = [read_matrix(c['H']) for c in cert['cuts']]
    masks = []
    for s in cert['separators']:
        Kp = read_matrix(s['Kp'])
        Q, S = int(s['Q']), int(s['S'])
        K = [[e_mul(e_int(Q), Kp[i][j]) for j in range(3)] for i in range(3)]
        for idx, cc in s['c']:
            f = e_int(S * int(cc))
            K = [[e_sub(K[i][j], e_mul(f, cuts[int(idx)][i][j])) for j in range(3)] for i in range(3)]
        m = 0
        for l, v in enumerate(lines):
            if hform(K, v)[0] >= 0:
                m |= 1 << l
        for p in range(nr):
            if psd_on_plane(K, planes[p]):
                m |= 1 << (nl + p)
        masks.append(m)
    words = [[tab[x][int(o)] for x, o in enumerate(w)] for w, _ in cert['weighted_words']]
    wts = [int(wt) for _, wt in cert['weighted_words']]
    total = sum(wts)
    elig = []
    for w in words:
        S_ = set(w)
        e = 0
        for l in range(nl):
            if inc[l] & S_:
                e |= 1 << l
        for s_ in S_:
            e |= 1 << (nl + s_)
        elig.append(e)
    rep = {'total_weight': total, 'cert_cap': cert['cap']}

    # ---------------- S1 ILP
    import os
    nw = len(words)
    skip = os.environ.get('SKIP_S1') == '1'
    nv = nw + ng
    rows, lo, hi = [], [], []
    for g in range(ng):
        for i in range(nw):
            if not (elig[i] >> g) & 1:
                r = np.zeros(nv)
                r[i] = 1
                r[nw + g] = 1
                rows.append(r); lo.append(-np.inf); hi.append(1)
    for m in masks:
        r = np.zeros(nv)
        for g in range(ng):
            if not (m >> g) & 1:
                r[nw + g] = 1
        rows.append(r); lo.append(1); hi.append(np.inf)
    A = np.array(rows)
    c = np.zeros(nv)
    c[:nw] = -np.array(wts, dtype=float)
    res = None if skip else milp(c, constraints=LinearConstraint(A, lo, hi), integrality=np.ones(nv), bounds=Bounds(0, 1),
               options={'disp': False, 'time_limit': 600})
    ilp_val = (-res.fun if res.x is not None else None) if res is not None else None
    sel = [i for i in range(nw) if res is not None and res.x is not None and res.x[i] > 0.5]
    # exact recheck of the ILP argmax: E(T) not inside any mask
    E = (1 << ng) - 1
    for i in sel:
        E &= elig[i]
    unsep = all(E & ~m != 0 for m in masks)
    rep['S1_ilp'] = {'status': (res.message if res is not None else 'skipped (see semantic.log of first run)'), 'opt_value': ilp_val, 'mip_gap': (getattr(res, 'mip_gap', None) if res is not None else None),
                     'argmax_weight': sum(wts[i] for i in sel), 'argmax_unseparated_exact': unsep,
                     'constraints': len(rows)}
    print('S1', rep['S1_ilp'], round(time.time() - t0, 1), flush=True)

    # ---------------- S3 exact orthonormal triples at I/3
    orth = {}
    for i, j in itertools.combinations(range(nl), 2):
        if herm_inner(lines[i], lines[j]) == Z0:
            orth.setdefault(i, set()).add(j)
            orth.setdefault(j, set()).add(i)
    triples = [(i, j, k) for i in range(nl) for j in orth.get(i, ()) if j > i for k in orth.get(j, ()) if k > j and k in orth[i]]
    best3 = 0
    best3_t = None
    allwords = list(itertools.product(*[range(3)] * 7))
    for t in triples:
        wsum = 0
        for wi, w in enumerate(words):
            if all(inc[l] & set(w) for l in t):
                wsum += wts[wi]
        if wsum > best3:
            best3, best3_t = wsum, t
    # size of excluded sets among all 2187 words for the best triple
    rep['S3_orthonormal_triples'] = {'triples': len(triples), 'max_weight': best3,
                                     'best_triple_incidences': [sorted(inc[l]) for l in best3_t] if best3_t else None}
    print('S3', rep['S3_orthonormal_triples'], round(time.time() - t0, 1), flush=True)

    # ---------------- S2 genuine excludable sets, LP inner approximation
    Lc = [np.array([to_c(x) for x in v]) for v in lines]
    Lc = [v / np.linalg.norm(v) for v in Lc]
    Rc = [np.array([to_c(x) for x in a]) for a in rays]
    Rc = [a / np.linalg.norm(a) for a in Rc]
    rng = np.random.default_rng(12345)
    plane_samples = []
    for a in Rc:
        # orthonormal basis of a^perp
        M = np.eye(3) - np.outer(a, a.conj())
        U, sv, _ = np.linalg.svd(M)
        b1, b2 = U[:, 0], U[:, 1]
        smp = []
        for _ in range(40):
            z = rng.normal(size=2) + 1j * rng.normal(size=2)
            v = z[0] * b1 + z[1] * b2
            smp.append(v / np.linalg.norm(v))
        smp += [b1, b2, (b1 + b2) / np.sqrt(2), (b1 + 1j * b2) / np.sqrt(2), (b1 - b2) / np.sqrt(2), (b1 - 1j * b2) / np.sqrt(2)]
        plane_samples.append(smp)

    def hvec(X):
        return np.array([X[0, 0].real, X[1, 1].real, X[2, 2].real, X[0, 1].real, X[0, 2].real, X[1, 2].real,
                         X[0, 1].imag, X[0, 2].imag, X[1, 2].imag])

    Lvec = [hvec(np.outer(v, v.conj())) for v in Lc]
    Pvec = [[hvec(np.outer(v, v.conj())) for v in smp] for smp in plane_samples]

    def feasible(G, T):
        """is G in cone(lines hitting all words of T) + sampled PSD(a^perp), a common to T?"""
        if not T:
            return True
        common = set(words[T[0]])
        for i in T[1:]:
            common &= set(words[i])
        cols = [Lvec[l] for l in range(nl) if all(inc[l] & set(words[i]) for i in T)]
        for a in common:
            cols += Pvec[a]
        if not cols:
            return False
        Aeq = np.array(cols).T
        r = linprog(np.zeros(Aeq.shape[1]), A_eq=Aeq, b_eq=hvec(G), bounds=(0, None), method='highs')
        if r.status != 0:
            return False
        return np.abs(Aeq @ r.x - hvec(G)).max() < 1e-9

    def bnb(G, limit_nodes=200000):
        order = sorted(range(nw), key=lambda i: -wts[i])
        suffix = [0] * (nw + 1)
        for k in range(nw - 1, -1, -1):
            suffix[k] = suffix[k + 1] + wts[order[k]]
        best = [0, []]
        cnt = [0]

        def rec(start, T, val):
            cnt[0] += 1
            if val > best[0]:
                best[0], best[1] = val, list(T)
            if cnt[0] > limit_nodes:
                return
            for k in range(start, nw):
                if val + suffix[k] <= best[0]:
                    return
                T2 = T + [order[k]]
                if feasible(G, T2):
                    rec(k + 1, T2, val + wts[order[k]])
        rec(0, [], 0)
        return best[0], sorted(best[1]), cnt[0]

    def cuts_ok(G):
        vals = []
        for H in cuts:
            Hc = np.array([[to_c(H[i][j]) for j in range(3)] for i in range(3)])
            vals.append(np.trace(Hc @ G).real / np.abs(Hc).max())
        return min(vals)

    tests = []
    Gs = {'I/3': np.eye(3) / 3}
    # points of the ball r = 1/5 along a few directions, kept only if every certificate cut holds
    t = 0.2 / (3 * np.sqrt(6))
    Gs['diag_r0.2_up3'] = np.diag([1 / 3 - t, 1 / 3 - t, 1 / 3 + 2 * t])
    t2 = 0.1 / (3 * np.sqrt(6))
    Gs['diag_r0.1_up3'] = np.diag([1 / 3 - t2, 1 / 3 - t2, 1 / 3 + 2 * t2])
    t3 = 0.05 / (3 * np.sqrt(6))
    Gs['diag_r0.05_up3'] = np.diag([1 / 3 - t3, 1 / 3 - t3, 1 / 3 + 2 * t3])
    X = np.zeros((3, 3), complex); X[0, 2] = X[2, 0] = 1
    for eps in (0.02, 0.05):
        G = np.eye(3) / 3 + eps / 3 * X / np.linalg.norm(X) + 0.01 * np.diag([-1, -1, 2]) / 3
        Gs['offdiag13_%g' % eps] = G
    rs = np.random.default_rng(777)
    acc = 0
    tries = 0
    while acc < 8 and tries < 20000:
        tries += 1
        A_ = rs.normal(size=(3, 3)) + 1j * rs.normal(size=(3, 3))
        D = (A_ + A_.conj().T) / 2
        D = D - np.trace(D).real / 3 * np.eye(3)
        D[2, 2] += abs(rs.normal()) * 2.0
        D[0, 0] -= D[2, 2].real / 2 + 0; D[1, 1] -= 0
        D = D - np.trace(D).real / 3 * np.eye(3)
        D = D / np.linalg.norm(D)
        rr = [0.06, 0.12, 0.2][acc % 3]
        G = np.eye(3) / 3 + rr / 3 * D
        if np.linalg.eigvalsh(G).min() > 0 and cuts_ok(G) >= 0:
            Gs['rand%d_r%g' % (acc, rr)] = G
            acc += 1
    print('random directions tried', tries, 'accepted', acc, flush=True)
    for name, G in Gs.items():
        r = np.linalg.norm(3 * G - np.eye(3))
        cm = cuts_ok(G)
        t1 = time.time()
        val, T, nodes = bnb(G)
        tests.append({'G': name, 'G_matrix_re': np.real(G).round(6).tolist(), 'G_matrix_im': np.imag(G).round(6).tolist(), 'radius': float(r), 'min_normalised_cut_value': float(cm), 'in_ball': bool(r <= 0.2 + 1e-12),
                      'satisfies_cert_cuts': bool(cm >= -1e-12), 'max_excludable_weight_lp_inner': val,
                      'witness_words': [cert['weighted_words'][i][0] for i in T], 'nodes': nodes,
                      'secs': round(time.time() - t1, 1)})
        print('S2', tests[-1]['G'], r, cm, val, nodes, round(time.time() - t1, 1), flush=True)
        rep['S2_genuine'] = tests
        json.dump(rep, open(out_path, 'w'), indent=1)
    rep['t_total'] = round(time.time() - t0, 1)
    json.dump(rep, open(out_path, 'w'), indent=1)


if __name__ == '__main__':
    main()
