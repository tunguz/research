"""Which words are 'tight' at G = I/3 (I/3 on the boundary of W_w)?
For each word-orbit representative w and each of 16 directions +-E_k
(orthonormal basis of traceless Hermitian 3x3), compute
  eps(w, D) = max eps s.t. I/3 + eps D in W_w  (capped at 1).
Also the tight dual: min Tr(H D) over H PSD on the 6 planes of w with Tr H = 0, |H| <= 1."""
import numpy as np, cvxpy as cp, warnings, json, time
warnings.filterwarnings('ignore')
import core, wset
eng = core.Engine()
C = eng.C
planes = {C.slot[s]: wset.plane_basis(a) for s, a in enumerate(C.rays)}
# basis of traceless Hermitian
B = []
for i in range(3):
    for j in range(i + 1, 3):
        M = np.zeros((3, 3), complex); M[i, j] = M[j, i] = 1 / np.sqrt(2); B.append(M)
        M = np.zeros((3, 3), complex); M[i, j] = -1j / np.sqrt(2); M[j, i] = 1j / np.sqrt(2); B.append(M)
B.append(np.diag([1, -1, 0]) / np.sqrt(2))
B.append(np.diag([1, 1, -2]) / np.sqrt(6))
dirs = [s * M for M in B for s in (1, -1)]

def eps_max(w, D):
    e = cp.Variable()
    G = np.eye(3) / 3 + e * D
    Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(C.m)]
    acc = 0
    for x, Y in enumerate(Ys):
        U = planes[(x, w[x])]
        acc = acc + U @ Y @ U.conj().T
    p = cp.Problem(cp.Maximize(e), [acc == G, e <= 1] + [Y >> 0 for Y in Ys])
    p.solve(solver=cp.CLARABEL)
    return e.value if p.status in ('optimal', 'optimal_inaccurate') else None

res = []
t = time.time()
for oi, o in enumerate(eng.orbits):
    w = C.words[o[0]]
    es = [eps_max(w, D) for D in dirs]
    ntight = sum(1 for e in es if e is not None and e < 1e-6)
    res.append({'orbit': oi, 'size': len(o), 'word': list(w), 'eps': [None if e is None else float(e) for e in es], 'ntight_dirs': ntight})
    print(oi, len(o), w, 'tight dirs', ntight, 'min eps %.2e' % min(e for e in es if e is not None), '%.0fs' % (time.time() - t), flush=True)
json.dump(res, open('w_tight.json', 'w'), indent=1)
