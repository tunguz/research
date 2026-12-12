"""Primal decomposition check (cvxpy + SCS, a different solver) of single-word
excludability: find c>=0, X_p PSD with sum c_l l l^dag + sum U_p X_p U_p^dag = G,
then measure the residual after projecting X_p onto PSD and clipping c."""
import sys, json, numpy as np, cvxpy as cp, warnings
warnings.filterwarnings('ignore')
sys.path.insert(0, '.')
import c8lib as L
F='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data'

def primal(M, E, G):
    Ls = [g for g in range(M.nl) if (E >> g) & 1]
    Ps = [g - M.nl for g in range(M.nl, M.ng) if (E >> g) & 1]
    c = cp.Variable(len(Ls), nonneg=True) if Ls else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
    expr = 0
    if Ls:
        expr = expr + sum(c[q] * np.outer(M.lines[g], M.lines[g].conj()) for q, g in enumerate(Ls))
    for X, p in zip(Xs, Ps):
        U = M.planes[p]; expr = expr + U @ X @ U.conj().T
    prob = cp.Problem(cp.Minimize(cp.norm(expr - G, 'fro')), [X >> 0 for X in Xs])
    prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
    # repair: clip / project and recompute residual exactly
    S = np.zeros((3, 3), complex)
    if Ls:
        cv = np.maximum(np.asarray(c.value).ravel(), 0)
        for q, g in enumerate(Ls):
            S += cv[q] * np.outer(M.lines[g], M.lines[g].conj())
    for X, p in zip(Xs, Ps):
        Xv = (X.value + X.value.conj().T) / 2
        w, V = np.linalg.eigh(Xv); Xv = (V * np.maximum(w, 0)) @ V.conj().T
        U = M.planes[p]; S += U @ Xv @ U.conj().T
    return float(np.linalg.norm(S - G))

out = {}
for nm, state in [('gauss13_18:S5', 'I'), ('eis21_23:S5', 'W')]:
    M = L.Model(L.load_config(F + '/cfg_queue1.json', nm))
    if state == 'I':
        G = np.eye(3, dtype=complex)
    else:
        R = [json.loads(l) for l in open(F + '/res_queue1.jsonl')]
        r = [x for x in R if x['name'] == nm][0]
        G = np.array([[complex(*z) for z in row] for row in r['W_G']]); G = 3 * G / np.trace(G).real
    res = [primal(M, M.E[w], G) for w in range(M.nw)]
    out[nm] = {'state': state, 'max_residual_after_PSD_projection': max(res), 'n_words': M.nw,
               'worst_words': [int(i) for i in np.argsort(res)[-8:]], 'worst_res': sorted(res)[-8:]}
    print(nm, state, 'max residual', max(res), flush=True)
json.dump(out, open('out/primal_check_SCS.json', 'w'), indent=1)
