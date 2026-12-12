#!/usr/bin/env python3
"""Independent check (N5 audit) of the final robust duals mu of track N's robust
column generation, written from scratch: rays rebuilt from the library definition,
special lines / masks / generator sets recomputed here, exact W (ALL words, no
Gell-Mann box, no word subset), own SOCP formulation with Clarabel:
  exists G (Hermitian, tr G = 1) with  G = sum_x U_{w,x} Z_{w,x} U_{w,x}^dag, Z >= 0 (every word w)
  and  G = sum_l c_l v_l v_l^dag + sum_p U_p Y_p U_p^dag,  c >= 0, Y >= 0  (generators eligible for T).
A 2x2 Hermitian [[p, q+ir], [q-ir, s]] >= 0  <=>  (p+s, p-s, 2q, 2r) in SOC(4).
Because one-setting excludability is monotone (subsets of excludable sets are
excludable), max mu(T) <= 1 iff every MINIMAL heavy set (mu > 1) is infeasible; with
weights in {0.5, 1} these are: 2 words of weight 1, 1 + 0.5, 3 words of weight 0.5.
NUMERICAL.  Usage: reprice_indep_soc.py TAG  (reads results/check_TAG.json)"""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
import numpy as np  # noqa: E402
import scipy.sparse as sp  # noqa: E402
import clarabel  # noqa: E402

OUT = os.path.dirname(os.path.abspath(__file__))
TOL = 1e-9


def lib_rays(name):
    if name == 'e57':
        vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    elif name == 'real2':
        vals = [0, 1, -1, 2, -2]
    elif name == 'gauss2':
        vals = [0, 1, -1, 1j, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
    elif name == 'u12':
        vals = [0] + [np.exp(2j * np.pi * k / 12) for k in range(12)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=complex)
        if np.linalg.norm(v) < 1e-9:
            continue
        v = v / np.linalg.norm(v)
        if not any(abs(abs(np.vdot(v, r)) - 1) < TOL for r in rays):
            rays.append(v)
    return rays


def lib_bases(rays):
    n = len(rays)
    O = np.abs(np.array(rays).conj() @ np.array(rays).T) < TOL
    return [(i, j, k) for i in range(n) for j in range(i + 1, n) if O[i, j] for k in range(j + 1, n) if O[i, k] and O[j, k]]


def same(a, b):
    return abs(abs(np.vdot(a, b)) - 1) < TOL


def hv(M):
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real, M[0, 1].real, M[0, 1].imag,
                     M[0, 2].real, M[0, 2].imag, M[1, 2].real, M[1, 2].imag])


def perp_basis(a):
    # orthonormal basis of a^perp via QR of [a, e1, e2, e3]
    M = np.column_stack([a, np.eye(3)])
    Q, _ = np.linalg.qr(M)
    U = Q[:, 1:3]
    assert np.allclose(a.conj() @ U, 0, atol=1e-12)
    return U


def block_cols(U):
    """4 real columns (9-vectors) of U Y U^dag in terms of (p, s, q, r)."""
    u1, u2 = U[:, 0], U[:, 1]
    o11 = np.outer(u1, u1.conj()); o22 = np.outer(u2, u2.conj()); o12 = np.outer(u1, u2.conj()); o21 = np.outer(u2, u1.conj())
    return np.column_stack([hv(o11), hv(o22), hv(o12 + o21), hv(1j * o12 - 1j * o21)])


class Setup:
    def __init__(self, lib, idx):
        rays = lib_rays(lib)
        bases = lib_bases(rays)
        self.alice = [[rays[i] for i in bases[b]] for b in idx]
        m = len(idx)
        self.m = m
        self.words = list(itertools.product(range(3), repeat=m))
        self.nw = len(self.words)
        allr = [a for B in self.alice for a in B]
        distinct = []
        for a in allr:
            if not any(same(a, d) for d in distinct):
                distinct.append(a)
        lines = []
        for a, b in itertools.combinations(allr, 2):
            if same(a, b):
                continue
            c = np.conj(np.cross(a, b)); c = c / np.linalg.norm(c)
            if not any(same(c, l) for l in lines):
                lines.append(c)
        self.lines, self.distinct = lines, distinct
        # word incidence
        def hits_line(w, v):
            return any(abs(np.vdot(self.alice[x][w[x]], v)) < TOL for x in range(m))
        def contains(w, a):
            return any(same(self.alice[x][w[x]], a) for x in range(m))
        self.line_hit = [[hits_line(w, v) for w in self.words] for v in lines]
        self.plane_hit = [[contains(w, a) for w in self.words] for a in distinct]
        self.Lv = [hv(np.outer(v, v.conj())) for v in lines]
        self.PB = [block_cols(perp_basis(a)) for a in distinct]
        self.slotB = [[block_cols(perp_basis(self.alice[x][o])) for o in range(3)] for x in range(m)]

    def feasible(self, T):
        Ls = [l for l in range(len(self.lines)) if all(self.line_hit[l][w] for w in T)]
        Ps = [p for p in range(len(self.distinct)) if all(self.plane_hit[p][w] for w in T)]
        if not Ls and not Ps:
            return False, 'no generators'
        nL, nP, m, nw = len(Ls), len(Ps), self.m, self.nw
        gi = nL + 4 * nP
        zi = gi + 9
        nvar = zi + 4 * m * nw
        rows, cols, vals, b = [], [], [], []
        r = 0
        # generator equation
        for q, l in enumerate(Ls):
            for i in range(9):
                if self.Lv[l][i] != 0:
                    rows.append(r + i); cols.append(q); vals.append(self.Lv[l][i])
        for q, p in enumerate(Ps):
            B = self.PB[p]
            for i in range(9):
                for j in range(4):
                    if B[i, j] != 0:
                        rows.append(r + i); cols.append(nL + 4 * q + j); vals.append(B[i, j])
        for i in range(9):
            rows.append(r + i); cols.append(gi + i); vals.append(-1.0)
        b += [0.0] * 9; r += 9
        rows += [r, r, r]; cols += [gi, gi + 1, gi + 2]; vals += [1.0, 1.0, 1.0]; b.append(1.0); r += 1
        for wi, w in enumerate(self.words):
            for x in range(m):
                B = self.slotB[x][w[x]]
                c0 = zi + 4 * (wi * m + x)
                for i in range(9):
                    for j in range(4):
                        if B[i, j] != 0:
                            rows.append(r + i); cols.append(c0 + j); vals.append(B[i, j])
            for i in range(9):
                rows.append(r + i); cols.append(gi + i); vals.append(-1.0)
            b += [0.0] * 9; r += 9
        nzero = r
        cones = [clarabel.ZeroConeT(nzero)]
        if nL:
            for q in range(nL):
                rows.append(r + q); cols.append(q); vals.append(-1.0); b.append(0.0)
            r += nL
            cones.append(clarabel.NonnegativeConeT(nL))
        blocks = [nL + 4 * q for q in range(nP)] + [zi + 4 * k for k in range(m * nw)]
        for c0 in blocks:
            # s = (p+s, p-s, 2q, 2r) ; A x + s = b with b = 0 -> A = -map
            p_, s_, q_, r_ = c0, c0 + 1, c0 + 2, c0 + 3
            rows += [r, r, r + 1, r + 1, r + 2, r + 3]
            cols += [p_, s_, p_, s_, q_, r_]
            vals += [-1.0, -1.0, -1.0, 1.0, -2.0, -2.0]
            b += [0.0] * 4
            r += 4
            cones.append(clarabel.SecondOrderConeT(4))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.max_iter = 500
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st).solve()
        status = str(sol.status).split('.')[-1]
        return status in ('Solved', 'AlmostSolved'), status


def main():
    tag = sys.argv[1]
    o = json.load(open(os.path.join(OUT, 'results', 'check_%s.json' % tag)))
    t0 = time.time()
    S = Setup(o['lib'], o['idx'])
    mu = np.array(o['final_mu'])
    sup = [i for i in range(len(mu)) if mu[i] > 1e-9]
    wts = sorted(set(round(float(mu[i]), 9) for i in sup))
    out = {'lib': o['lib'], 'idx': o['idx'], 'tag': tag, 'sum_mu': float(mu.sum()), 'support': sup, 'weights_present': wts,
           'n_lines': len(S.lines), 'n_distinct_rays': len(S.distinct), 'n_words': S.nw}
    assert all(w in (0.5, 1.0) for w in wts), wts
    single = {i: S.feasible([i]) for i in sup}
    out['singletons_feasible'] = sum(1 for v in single.values() if v[0])
    out['singleton_status'] = sorted(set(v[1] for v in single.values()))
    heavy = []
    for k in (2, 3):
        for T in itertools.combinations(sup, k):
            wt = float(mu[list(T)].sum())
            if wt <= 1 + 1e-9:
                continue
            if any(float(mu[list(T2)].sum()) > 1 + 1e-9 for T2 in itertools.combinations(T, k - 1)):
                continue      # not minimal: contains a smaller heavy set (tested separately)
            heavy.append(list(T))
    res = []
    for T in heavy:
        f, stt = S.feasible(T)
        res.append({'T': T, 'weight': float(mu[T].sum()), 'feasible': f, 'status': stt})
    out['minimal_heavy_sets_tested'] = len(res)
    out['statuses'] = sorted(set(x['status'] for x in res))
    out['feasible_heavy_sets'] = [x for x in res if x['feasible']]
    out['max_weight_le_1_confirmed'] = len(out['feasible_heavy_sets']) == 0
    out['farley_bound_if_confirmed'] = float(mu.sum()) if out['max_weight_le_1_confirmed'] else None
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(OUT, 'results', 'reprice_soc_%s.json' % tag), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('support',)}), flush=True)


if __name__ == '__main__':
    main()
