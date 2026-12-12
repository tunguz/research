import json, time, numpy as np
from fl_common import *
from milp_price import *
from cg_point import *
S = Setup()
pts = {p['label']: p for p in json.load(open('pts_landscape.json'))}
G = np.array([[complex(*z) for z in row] for row in pts['seg0.3083']['G']])
# restricted LP from saved columns? quick: run a few greedy CG iterations then MILP price
fc = FastCone(S, 3 * G)
cols = {}; colbool = []
def add_col(E):
    T = S.closure(E)
    if T not in cols:
        cols[T] = E; colbool.append(bits_to_bool(T))
for w in range(NW): add_col(S.elig_word[w])
stab = S.stabilizer(G)
rng = np.random.default_rng(0)
t0 = time.time()
for it in range(60):
    A = sparse.csr_matrix(np.array(colbool, dtype=float).T)
    r = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method='highs')
    mu = np.maximum(-r.ineqlin.marginals, 0)
    hb, found = greedy_dives(S, mu, fc, ndives=16, rng=rng)
    if not found:
        t1 = time.time()
        U, bw, bE, pr = exact_price(S, mu, G, fc, time_limit=120, verbose=True)
        print(it, 'LP %.4f' % r.fun, 'MILP U %.5f' % U, 'best %.5f' % bw, 'Farley %.4f' % (mu.sum() / max(1, U)), '%.1fs' % (time.time() - t1), 'supp', int((mu > 1e-9).sum()), flush=True)
        if bw > 1 + 1e-7:
            found = {bE: bw}
        else:
            break
    for E in found:
        for s in stab: add_col(S.perm_gens(E, s['gen_perm']))
print('total %.1fs' % (time.time() - t0), 'LP', r.fun)
