#!/usr/bin/env python3
"""C5 stress: (1) positive controls of the track's converged column generation
(lb7.subset_cg + fastcone.FastCone, exactly as reexam.py calls it) on
Cabello's 5 bases (expected 9) and the seven-basis Fourier configuration
std + diag(1,1,zeta^b)F, b=0..5, zeta=e^{i pi/3} (expected 7);
(2) upper-bound side of the converged values: a copy of subset_cg's loop
that keeps the final columns; the final master LP primal is re-solved and
EVERY column with positive weight is re-checked with an independent primal
SDP over generators built from scratch (indep_lb.Inst): explicit POVM
(c >= 0 on lines, X >= 0 on planes, sum = I), residual and PSD-ness
re-evaluated with numpy after clipping, and every word of the column checked
to be annihilated (some ray) by every nonzero effect.  Then the independent
dual check of indep_lb is applied to the final dual of this run.
Numerical.  Usage: ub_check.py OUT.json [cabello] [fourier7] [e57:i,j,...] ..."""
import itertools
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
sys.dont_write_bytecode = True
import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2', 'e57', 'seven')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, TRACK)
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))
sys.path.insert(0, os.path.join(ROOT, 'search'))


def cabello():
    w = np.exp(2j * np.pi / 3)
    F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]

    def flip(v, k):
        v = v.copy(); v[k] = -v[k]; return v
    return [list(np.eye(3, dtype=complex)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F],
            [flip(c, 0) for c in F]]


def fourier7():
    z = np.exp(1j * np.pi / 3)
    w = np.exp(2j * np.pi / 3)
    F = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w]], dtype=complex) / np.sqrt(3)
    al = [[np.eye(3, dtype=complex)[k] for k in range(3)]]
    for b in range(6):
        M = np.diag([1, 1, z ** b]) @ F
        al.append([M[:, j] for j in range(3)])
    return al


def run_cg(alice, tl=500, budget=200000, max_iter=5000):
    """Copy of lb7.subset_cg (U = all words, thr = inf) keeping the columns."""
    import lb7
    from common import Config, PC, maximal_masks
    import fastcone as FCn
    C = Config(alice)
    C.proj_masks = list(C.candidate_masks(include_free=False))
    nb = len(C.words)
    base = PC.Cone(C, None)
    cone = FCn.FastCone(base)
    elig = [0] * nb
    for g, m in enumerate(cone.masks):
        x = m
        while x:
            low = x & -x
            elig[low.bit_length() - 1] |= 1 << g
            x ^= low
    cols = maximal_masks(list(C.proj_masks) + [1 << w for w in range(nb)])
    t0 = time.time()
    status = 'iter-cap'
    best_lb = 0.0
    best_mu = None
    hist = []
    for it in range(max_iter):
        tstar, mu = PC.lp_dual(cols, nb)
        order = [int(i) for i in np.argsort(-mu)]
        best, bestT, Uup, nodes, exact = lb7.price_best_first(mu, elig, cone, budget, order)
        lb = float(mu.sum() / max(1.0, Uup))
        if lb > best_lb:
            best_lb = lb
            best_mu = [[int(w), float(mu[w])] for w in np.nonzero(mu > 1e-12)[0]]
        hist.append([it, float(tstar), float(best), float(Uup), bool(exact), int(nodes)])
        if exact and best <= 1 + 1e-7:
            status = 'converged'
            best_lb = max(best_lb, float(tstar))
            break
        if bestT is None or best <= 1 + 1e-7:
            status = 'no-column'
            break
        clo = (1 << nb) - 1
        E = bestT[1]
        for g in range(len(cone.masks)):
            if (E >> g) & 1:
                clo &= cone.masks[g]
        cols = maximal_masks(cols + [clo])
        if time.time() - t0 > tl:
            status = 'time-limit'
            break
    return C, cols, status, best_lb, tstar, best_mu, hist, time.time() - t0


def primal_lp(cols, nb):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    A = lil_matrix((nb, len(cols)))
    for j, m in enumerate(cols):
        x = m
        while x:
            low = x & -x
            A[low.bit_length() - 1, j] = 1
            x ^= low
    res = linprog(np.ones(len(cols)), A_ub=-A.tocsr(), b_ub=-np.ones(nb), bounds=(0, None), method='highs')
    return res.fun, res.x


def verify_column(I, words, mask):
    """Independent primal check that one POVM excludes every word in mask."""
    import cvxpy as cp
    ws = []
    x = mask
    while x:
        low = x & -x
        ws.append(words[low.bit_length() - 1])
        x ^= low
    lm = (1 << len(I.lines)) - 1
    pm = (1 << len(I.dr)) - 1
    for w in ws:
        a, b = I.word_gens(w)
        lm &= a
        pm &= b
    Ls = [i for i in range(len(I.lines)) if (lm >> i) & 1]
    Ps = [i for i in range(len(I.dr)) if (pm >> i) & 1]
    if not Ls and not Ps:
        return {'ok': False, 'why': 'no generators', 'size': len(ws)}
    expr = 0
    cons = []
    c = None
    if Ls:
        c = cp.Variable(len(Ls), nonneg=True)
        expr = expr + sum(c[q] * np.outer(I.lines[i], I.lines[i].conj()) for q, i in enumerate(Ls))
    Xs = []
    for i in Ps:
        X = cp.Variable((2, 2), hermitian=True)
        Xs.append(X)
        expr = expr + I.planes[i] @ X @ I.planes[i].conj().T
        cons.append(X >> 0)
    prob = cp.Problem(cp.Minimize(0), [expr == np.eye(3)] + cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception as e:
        return {'ok': False, 'why': 'solver error %s' % e, 'size': len(ws)}
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return {'ok': False, 'why': prob.status, 'size': len(ws)}
    # rebuild effects with clipping, recompute residual with numpy
    effects = []
    if Ls:
        cv = np.maximum(np.asarray(c.value).ravel(), 0)
        for q, i in enumerate(Ls):
            if cv[q] > 1e-10:
                effects.append(('line', i, cv[q] * np.outer(I.lines[i], I.lines[i].conj())))
    for X, i in zip(Xs, Ps):
        Xv = (X.value + X.value.conj().T) / 2
        ev, V = np.linalg.eigh(Xv)
        Xc = (V * np.maximum(ev, 0)) @ V.conj().T
        if np.abs(Xc).max() > 1e-10:
            effects.append(('plane', i, I.planes[i] @ Xc @ I.planes[i].conj().T))
    S = sum(F for _, _, F in effects)
    resid = float(np.linalg.norm(S - np.eye(3)))
    # exclusion check: every effect annihilates some ray of every word
    worst = 0.0
    for w in ws:
        rays = [I.alice[x][w[x]] for x in range(I.m)]
        for _, _, F in effects:
            worst = max(worst, min(float(np.real(a.conj() @ F @ a)) for a in rays))
    return {'ok': resid < 1e-6 and worst < 1e-9, 'resid': resid, 'worst_overlap': worst,
            'n_effects': len(effects), 'size': len(ws)}


def main():
    import indep_lb as IL
    outp = sys.argv[1]
    targets = sys.argv[2:]
    res = json.load(open(outp)) if os.path.exists(outp) else []
    done = {r['target'] for r in res}
    for tg in targets:
        if tg in done:
            continue
        if tg == 'cabello':
            alice = cabello()
        elif tg == 'fourier7':
            alice = fourier7()
        else:
            lib, idx = tg.split(':')
            from common import alice_from
            alice = alice_from(lib, [int(t) for t in idx.split(',')])
        C, cols, status, lb, tstar, best_mu, hist, tcg = run_cg(alice)
        nb = len(C.words)
        val, x = primal_lp(cols, nb)
        I = IL.Inst(alice)
        words = list(itertools.product(*[range(3) for _ in range(I.m)]))
        assert [tuple(w) for w in C.words] == words
        used = [j for j in range(len(cols)) if x[j] > 1e-9]
        checks = [verify_column(I, words, cols[j]) for j in used]
        n_ok = sum(1 for ch in checks if ch['ok'])
        # cover check of the primal solution
        cov = np.zeros(nb)
        for j in used:
            m = cols[j]
            while m:
                low = m & -m
                cov[low.bit_length() - 1] += x[j]
                m ^= low
        # independent dual check on the best dual of this run
        rec = {'idx': tg, 'best_mu_clarabel': {'mu': best_mu}, 'converged_run': {'lb': lb},
               'scs_check': {'lb_scs': None}}
        d = None
        try:
            I2 = IL.Inst(alice)
            mu = {int(w): float(v) for w, v in best_mu if v > 1e-12}
            # reuse indep_lb.check_record logic with a custom instance
            d = indep_dual(I2, words, mu)
        except Exception as e:
            d = {'err': repr(e)}
        r = {'target': tg, 'cg_status': status, 'cg_lb': lb, 'cg_lp': tstar, 'cg_iters': len(hist),
             'cg_time': tcg, 'n_cols': len(cols), 'primal_value': float(val), 'n_used_cols': len(used),
             'used_cols_verified': n_ok, 'min_coverage': float(cov.min()),
             'max_resid': max((ch.get('resid', 1.0) for ch in checks), default=None),
             'max_overlap': max((ch.get('worst_overlap', 1.0) for ch in checks), default=None),
             'failed_checks': [ch for ch in checks if not ch['ok']][:5],
             'indep_dual': d}
        res.append(r)
        json.dump(res, open(outp, 'w'), indent=1)
        print(json.dumps({k: r[k] for k in r if k not in ('failed_checks',)}), flush=True)


def indep_dual(I, words, mu):
    supp = sorted(mu, key=lambda w: -mu[w])
    gens = {w: I.word_gens(words[w]) for w in supp}
    tol = 1e-7
    found = [None]

    def dfs(pos, T, wT, lm, pm):
        for q in range(pos, len(supp)):
            w = supp[q]
            lm2 = lm & gens[w][0]
            pm2 = pm & gens[w][1]
            wT2 = wT + mu[w]
            rest = sum(mu[u] for u in supp[q + 1:] if (lm2 & gens[u][0]) or (pm2 & gens[u][1]))
            if I.certify_infeasible(lm2, pm2):
                continue
            if wT2 > 1 + tol:
                found[0] = (T + [w], wT2)
                return True
            if wT2 + rest > 1 + tol and dfs(q + 1, T + [w], wT2, lm2, pm2):
                return True
        return False
    viol = dfs(0, [], 0.0, (1 << len(I.lines)) - 1, (1 << len(I.dr)) - 1)
    return {'k': len(supp), 'sum_mu': sum(mu.values()), 'U_le_1_certified': not viol,
            'heavy_uncertified_set': found[0], 'sdp_calls': I.ncalls, 'certified': I.ncert}


if __name__ == '__main__':
    main()
