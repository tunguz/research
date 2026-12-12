import json, time, sys, numpy as np
from fl_common import *
from milp_price import *
from cg_point import *
S = Setup()
lab = sys.argv[1]
pts = {p['label']: p for p in json.load(open('pts_landscape.json'))}
pts['I3'] = {'G': [[[1/3,0],[0,0],[0,0]],[[0,0],[1/3,0],[0,0]],[[0,0],[0,0],[1/3,0]]]}
G = np.array([[complex(*z) for z in row] for row in pts[lab]['G']])
fc = FastCone(S, 3 * G)
d = np.load('cols/cols_%s.npz' % lab)
colbool = [np.unpackbits(r)[:NW].astype(bool) for r in d['packed']]
for w in range(NW):
    b = np.zeros(NW, bool); b[w] = True; colbool.append(b)
A = sparse.csr_matrix(np.array(colbool, dtype=float).T)
r = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-np.ones(NW), bounds=(0, None), method='highs')
mu = np.maximum(-r.ineqlin.marginals, 0)
print('LP', r.fun, 'support', int((mu > 1e-9).sum()), flush=True)
t = time.time()
U, bw, bE, pr = exact_price(S, mu, G, fc, time_limit=300, verbose=True)
print('U %.6f best %.6f Farley %.4f time %.1fs' % (U, bw, mu.sum() / max(1, U), time.time() - t), flush=True)
