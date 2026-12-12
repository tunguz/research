import sys, json, numpy as np, cvxpy as cp, warnings
warnings.filterwarnings('ignore')
sys.path.insert(0, '.')
import c8lib as L
F='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data'
nm='eis21_23:S5'
M = L.Model(L.load_config(F + '/cfg_queue1.json', nm))
R = [json.loads(l) for l in open(F + '/res_queue1.jsonl')]
r = [x for x in R if x['name'] == nm][0]
G = np.array([[complex(*z) for z in row] for row in r['W_G']]); G = 3 * G / np.trace(G).real
def primal(E, G, solver):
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
    prob.solve(solver=solver)
    S = np.zeros((3, 3), complex)
    if Ls:
        cv = np.maximum(np.asarray(c.value).ravel(), 0)
        for q, g in enumerate(Ls): S += cv[q] * np.outer(M.lines[g], M.lines[g].conj())
    for X, p in zip(Xs, Ps):
        Xv = (X.value + X.value.conj().T) / 2; w, V = np.linalg.eigh(Xv); Xv = (V * np.maximum(w, 0)) @ V.conj().T
        U = M.planes[p]; S += U @ Xv @ U.conj().T
    return float(np.linalg.norm(S - G))
d = json.load(open('out/primal_check_SCS.json'))[nm]
print('SCS worst words', d['worst_words'], np.round(d['worst_res'], 6).tolist())
crit = [96, 98, 102, 110, 116, 136, 154, 156]
M.set_G(G)
for w in d['worst_words'][-4:] + crit[:3]:
    print('word', w, M.words[w], 'crit' if w in crit else '', 'clarabel-primal residual %.2e' % primal(M.E[w], G, cp.CLARABEL),
          'sep value (=-dist) %.2e' % M.sep_value(M.E[w]))
