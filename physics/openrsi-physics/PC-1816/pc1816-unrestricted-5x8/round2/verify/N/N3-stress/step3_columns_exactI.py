"""(a) Upper-bound side: every one of the 495 final master columns is feasible
at I (verifier's distance SOCP), and the master LP over them (HiGHS simplex,
scipy) has value 43.5.  (b) EXACT: every one of the 729 words is excludable at
G = I, i.e. I = sum_g c_g v_g v_g^dag with c_g >= 0 rational and v_g exact
Eisenstein special lines each orthogonal to some ray of the word (vertex of an
LP found by HiGHS, then solved and checked in exact rational arithmetic over
Z[w] coordinates).  So I/3 lies in W exactly."""
import os, sys, json, time
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np
from scipy.optimize import linprog
import n3lib as L

def gram_coords(v):
    """9 integer coordinates of v v^dag: |v0|^2,|v1|^2,|v2|^2, then (a,b) of v_i conj(v_j) for i<j."""
    out = []
    for i in range(3):
        z = L.emul(v[i], L.econj(v[i])); assert z[1] == 0; out.append(z[0])
    for i, j in ((0,1),(0,2),(1,2)):
        z = L.emul(v[i], L.econj(v[j])); out.extend([z[0], z[1]])
    return out
TARGET = [1, 1, 1, 0, 0, 0, 0, 0, 0]

def exact_solve(Acols, target):
    """Solve sum_k x_k Acols[k] = target exactly (Fractions) for the given columns
    (Gauss-Jordan on the 9 x n system, n <= 9, free variables set to 0)."""
    n = len(Acols)
    M = [[Fr(Acols[k][i]) for k in range(n)] + [Fr(target[i])] for i in range(9)]
    piv_cols = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, 9) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(9):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f*b for a, b in zip(M[i], M[r])]
        piv_cols.append(c); r += 1
        if r == 9: break
    for i in range(r, 9):
        if M[i][n] != 0: return None
    x = [Fr(0)] * n
    for i, c in enumerate(piv_cols): x[c] = M[i][n]
    return x

if __name__ == '__main__':
    t0 = time.time()
    af, ae = L.config_exact()
    gen = L.Gen(ae)
    d = json.load(open(os.path.join(ROOT, 'round2/anystate/results/unresolved_cg2.json')))
    cols = [int(c, 16) for c in d['final_columns_hex']]
    D = L.Dist(gen)
    out = {}
    # (a) column feasibility
    dists = []
    for c in cols:
        E = 0
        for g, mk in enumerate(gen.masks):
            if (c & mk) == c: E |= 1 << g
        dists.append(D.d(E)[0] if E else float('inf'))
    dists = np.array(dists)
    out['n_cols'] = len(cols); out['col_max_dist'] = float(dists.max())
    out['col_dist_gt_1e-7'] = int((dists > 1e-7).sum())
    # master LP (simplex)
    A = np.zeros((gen.nw, len(cols)))
    for j, c in enumerate(cols):
        for i in range(gen.nw):
            if (c >> i) & 1: A[i, j] = 1
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(gen.nw), bounds=(0, None), method='highs-ds')
    out['master_lp_simplex'] = float(res.fun)
    mu = -res.ineqlin.marginals
    out['simplex_dual_sum'] = float(mu.sum())
    # (b) exact excludability of every word at I via special lines only
    gc = [gram_coords(v) for v in gen.lines_e]
    Gf = np.array(gc, dtype=float).T            # 9 x nl
    nfail_lp, nfail_exact, maxsupp = 0, 0, 0
    bad = []
    for w in range(gen.nw):
        ls = [g for g in range(gen.nl) if (gen.masks[g] >> w) & 1]
        r = linprog(np.zeros(len(ls)), A_eq=Gf[:, ls], b_eq=np.array(TARGET, float), bounds=(0, None), method='highs-ds')
        if r.status != 0:
            nfail_lp += 1; bad.append((w, 'lp_infeasible')); continue
        supp = [ls[k] for k in range(len(ls)) if r.x[k] > 1e-12]
        maxsupp = max(maxsupp, len(supp))
        x = exact_solve([gc[g] for g in supp], TARGET) if len(supp) <= 9 else None
        ok = x is not None and all(t >= 0 for t in x)
        if ok:
            # exact re-check of the identity
            for i in range(9):
                assert sum(x[k] * gc[g][i] for k, g in enumerate(supp)) == TARGET[i]
            # each used line hits the word (exact masks) -- by construction ls
        else:
            nfail_exact += 1; bad.append((w, 'exact_fail', len(supp)))
    out['words_lp_infeasible_lines_only'] = nfail_lp
    out['words_exact_fail'] = nfail_exact
    out['max_support'] = maxsupp
    out['bad'] = bad[:30]
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(HERE, 'step3_columns_exactI.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))
