"""Try exact non-membership certificates for points that wcheck put on the
numerical boundary of W with slightly negative margin (-1e-7 <= t* < -1e-9).
Same method as sepcert.py with finer rounding.  A failure here means only
that no certificate was found (membership stays undetermined)."""
import json, os, sys, math
from fractions import Fraction as Fr
import numpy as np, cvxpy as cp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zcheck as Z, sepcert as SC
res = []
R = json.load(open('wcheck_0.json')) + json.load(open('wcheck_1.json'))
for r in R:
    for p in r['points']:
        if -1e-7 <= p['min_t'] < -1e-9:
            cert = json.load(open(os.path.join(SC.CERTS, r['file'])))
            cols, bases = Z.build_config(cert)
            P = [q for q in cert['points'] if q['label'] == p['label']][0]
            Gf = Z.parse_matrix(P['G'])
            G = np.array([[float(a) + float(b) * SC.W for (a, b) in row] for row in Gf])
            word = p['worst_word']
            rays = [SC.cvec(bases[x][o]) for x, o in enumerate(word)]
            H = cp.Variable((3, 3), hermitian=True)
            cons = [H << np.eye(3), H >> -np.eye(3)] + [SC.perpE(a).conj().T @ H @ SC.perpE(a) >> 0 for a in rays]
            prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H @ G))), cons)
            try:
                prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-13, tol_gap_rel=1e-13, tol_feas=1e-13, max_iter=500)
            except Exception:
                prob.solve(solver=cp.CLARABEL)
            ok, used = False, None
            if H.value is not None:
                for D in (10 ** 10, 10 ** 12, 10 ** 14):
                    for delta in (Fr(1, 10 ** 9), Fr(1, 10 ** 10), Fr(1, 10 ** 11), Fr(1, 10 ** 12)):
                        Hf = SC.rationalize(H.value, D, delta)
                        ok, why = SC.exact_check(bases, word, Hf, Gf)
                        if ok:
                            used = (D, str(delta)); break
                    if ok: break
            res.append({'file': r['file'], 'label': p['label'], 'word': word, 'wcheck_min_t': p['min_t'],
                        'dual_value': prob.value, 'exact_outside_W': ok, 'D_delta': used,
                        'H_exact_pq': [[[str(x[0]), str(x[1])] for x in row] for row in Hf] if ok else None})
            print(r['file'], p['label'], 'min_t=%.2e dual=%.2e exact_outside_W=%s %s' % (p['min_t'], prob.value, ok, used), flush=True)
json.dump(res, open('sepcert_boundary_results.json', 'w'), indent=1)
print('found', sum(1 for x in res if x['exact_outside_W']), 'of', len(res))
