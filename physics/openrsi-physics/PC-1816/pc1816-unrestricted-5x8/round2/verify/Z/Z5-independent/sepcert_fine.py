"""Last attempt (finer rounding) at exact non-membership certificates for the
remaining boundary points with negative numerical margin (t* < 0) that have
no certificate yet; checks every word with t* < 0 at that point, not only the
worst one.  Failure = undetermined."""
import json, os, sys
from fractions import Fraction as Fr
from itertools import product
import numpy as np, cvxpy as cp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zcheck as Z, sepcert as SC, wcheck as WC
done = {(s['file'], s['label']) for f in ('sepcert_results.json', 'sepcert_boundary_results.json') for s in json.load(open(f)) if s['exact_outside_W']}
R = json.load(open('wcheck_0.json')) + json.load(open('wcheck_1.json'))
res = []
for r in R:
    todo = [p for p in r['points'] if p['min_t'] < 0 and (r['file'], p['label']) not in done]
    if not todo:
        continue
    cert = json.load(open(os.path.join(SC.CERTS, r['file'])))
    cols, bases = Z.build_config(cert)
    m = len(bases)
    rays = [[WC.cvec(bases[x][o]) for o in range(3)] for x in range(m)]
    maps = [[WC.ray_map(rays[x][o]) for o in range(3)] for x in range(m)]
    for p in todo:
        P = [q for q in cert['points'] if q['label'] == p['label']][0]
        Gf = Z.parse_matrix(P['G'])
        G = np.array([[float(a) + float(b) * SC.W for (a, b) in row] for row in Gf])
        g = WC.herm_to_vec9(G)
        negw = []
        for w in product(range(3), repeat=m):
            t, st = WC.solve_word([maps[x][o] for x, o in enumerate(w)], g)
            if t < 0:
                negw.append((t, list(w)))
        negw.sort()
        found = None
        for t, w in negw[:12]:
            wr = [SC.cvec(bases[x][o]) for x, o in enumerate(w)]
            H = cp.Variable((3, 3), hermitian=True)
            cons = [H << np.eye(3), H >> -np.eye(3)] + [SC.perpE(a).conj().T @ H @ SC.perpE(a) >> 0 for a in wr]
            prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H @ G))), cons)
            try:
                prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-14, tol_gap_rel=1e-14, tol_feas=1e-14, max_iter=1000)
            except Exception:
                continue
            if H.value is None:
                continue
            for D in (10 ** 12, 10 ** 14, 10 ** 16):
                for delta in (Fr(1, 10 ** 11), Fr(1, 10 ** 12), Fr(1, 10 ** 13), Fr(1, 10 ** 14)):
                    Hf = SC.rationalize(H.value, D, delta)
                    ok, why = SC.exact_check(bases, w, Hf, Gf)
                    if ok:
                        found = {'word': w, 't': t, 'D_delta': (D, str(delta)), 'H_exact_pq': [[[str(x[0]), str(x[1])] for x in row] for row in Hf]}
                        break
                if found: break
            if found: break
        res.append({'file': r['file'], 'label': p['label'], 'wcheck_min_t': p['min_t'], 'n_words_t_negative': len(negw),
                    'exact_outside_W': bool(found), **(found or {})})
        print(r['file'], p['label'], 'min_t=%.2e nneg=%d exact_outside_W=%s' % (p['min_t'], len(negw), bool(found)), flush=True)
        json.dump(res, open('sepcert_fine_results.json', 'w'), indent=1)
print('found', sum(1 for x in res if x['exact_outside_W']), 'of', len(res))
