"""Re-certify the 2 sampled min6 sets whose dual SDP (Clarabel, box-normalised)
raised SolverError in xaudit.py, using (a) SCS with the same model and
(b) Clarabel with a Frobenius-ball normalisation; the returned H is checked in
numpy exactly as in xaudit.dual_cert.  Also report each set's orbit
representative (certified in the reps audit)."""
import json, sys, warnings
warnings.filterwarnings('ignore')
import numpy as np, cvxpy as cp
sys.argv = ['xaudit.py', 'none']
import xaudit as X

def check(E, solver, ball):
    idx = [g for g in range(X.NG) if (E >> g) & 1]
    H = cp.Variable((3, 3), hermitian=True)
    I3 = np.eye(3)
    cons = [cp.norm(cp.hstack([cp.real(cp.vec(H)), cp.imag(cp.vec(H))]), 2) <= 1] if ball else [H + I3 >> 0, I3 - H >> 0]
    for g in idx:
        if g < X.NL:
            v = X.cone.lines[g]
            cons.append(cp.real(cp.sum(cp.multiply(np.outer(v.conj(), v), H))) >= 0)
        else:
            U = X.cone.planes[g - X.NL]
            cons.append(U.conj().T @ H @ U >> 0)
    prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    try:
        prob.solve(solver=solver)
    except Exception as e:
        return {'status': 'EXC:' + type(e).__name__}
    Hv = np.asarray(H.value); Hv = (Hv + Hv.conj().T) / 2
    tr = float(np.trace(Hv).real)
    vals = []
    for g in idx:
        if g < X.NL:
            v = X.cone.lines[g]; vals.append(float(np.vdot(v, Hv @ v).real))
        else:
            U = X.cone.planes[g - X.NL]; K = U.conj().T @ Hv @ U
            vals.append(float(np.linalg.eigvalsh((K + K.conj().T) / 2)[0]))
    delta = max(0.0, -min(vals))
    return {'status': prob.status, 'tr': tr, 'delta': delta, 'margin': -(tr + 3 * delta), 'certified': -(tr + 3 * delta) > 1e-6,
            'n_lines': sum(1 for g in idx if g < X.NL), 'n_planes': sum(1 for g in idx if g >= X.NL)}

d = json.load(open('xaudit_min6_part0.json'))
out = []
for p in d['audit_sample_nonreps']['problems']:
    T = int(p['T'], 16)
    E = X.E_of(T)
    key = min(X.eng.apply_wperm(T, wp) for wp in X.eng.wperms)
    r = {'T': p['T'], 'words': [list(X.eng.C.words[w]) for w in range(X.eng.nb) if (T >> w) & 1],
         'orbit_key': hex(key),
         'scs_box': check(E, cp.SCS, False), 'clarabel_ball': check(E, cp.CLARABEL, True), 'scs_ball': check(E, cp.SCS, True),
         'replica_again': X.cone_replica(E)[1]}
    print(json.dumps(r), flush=True)
    out.append(r)
json.dump(out, open('recheck_two.json', 'w'), indent=1)
