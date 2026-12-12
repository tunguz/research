"""Explicit primal decompositions I = sum c_l v_l v_l^dag + sum U_a X_a U_a^dag for the 81 columns used by
the full 729-word LP (ub_verify.json): HiGHS LP for line-only supports, Clarabel (cvxpy) SDP otherwise;
report residuals and minimal eigenvalues.  Also re-check cert_P435 test set / weights against my orbits."""
import json, numpy as np, cvxpy as cp
import e1lib as L
d = json.load(open('ub_verify.json'))
worst_res = 0.0; worst_neg = 0.0; nplane = 0
for j, hx in d['cols_used_hex'].items():
    T = int(hx, 16)
    E = L.gens_of(T)
    gl = [g for g in L.bits(E) if g < L.NL]
    gp = [g - L.NL for g in L.bits(E) if g >= L.NL]
    if not gp:
        ok, res, c = L.lp_primal(E)
        assert ok
        M = sum(c[i] * np.outer(L.LINES[g], L.LINES[g].conj()) for i, g in enumerate(gl))
        worst_res = max(worst_res, float(np.abs(M - np.eye(3)).max())); worst_neg = min(worst_neg, float(c.min()))
        continue
    nplane += 1
    c = cp.Variable(len(gl), nonneg=True)
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in gp]
    expr = 0
    for i, g in enumerate(gl):
        expr = expr + c[i] * np.outer(L.LINES[g], L.LINES[g].conj())
    for X, a in zip(Xs, gp):
        U = L.PLANES[a]
        expr = expr + U @ X @ U.conj().T
    prob = cp.Problem(cp.Minimize(0), [expr == np.eye(3)] + [X >> 0 for X in Xs])
    prob.solve(solver='CLARABEL')
    M = sum(c.value[i] * np.outer(L.LINES[g], L.LINES[g].conj()) for i, g in enumerate(gl)) if gl else 0
    for X, a in zip(Xs, gp):
        U = L.PLANES[a]
        M = M + U @ X.value @ U.conj().T
        worst_neg = min(worst_neg, float(np.linalg.eigvalsh(X.value).min()))
    if gl:
        worst_neg = min(worst_neg, float(c.value.min()))
    worst_res = max(worst_res, float(np.abs(M - np.eye(3)).max()))
print('used columns', len(d['cols_used_hex']), 'with planes', nplane, 'max |residual| %.2e' % worst_res, 'most negative weight/eigenvalue %.2e' % worst_neg)
# cert_P435 header vs my orbits
cert = json.load(open('../../../e57/unresolved/cert_P435.json'))
perms = json.load(open('sym_perms.json'))['perms']
orb, orbits = L.word_orbits(perms)
WT = {0: 4, 2: 20, 4: 24, 5: 4, 6: 1}
ts = [L.word_index(w) for w in cert['test_set']]
okw = all(WT.get(orb[w]) == wt for w, wt in zip(ts, cert['weights']))
W0 = sorted(w for k in WT for w in orbits[k])
print('cert_P435 test set = my orbits 0,2,4,5,6:', sorted(ts) == W0, '; weights match 4/20/24/4/1 by orbit:', okw, '; total', sum(cert['weights']), '; U =', cert.get('U'))
json.dump({'used_columns': len(d['cols_used_hex']), 'with_planes': nplane, 'max_residual': worst_res, 'most_negative': worst_neg,
           'cert_P435_testset_matches': sorted(ts) == W0, 'cert_P435_weights_match': okw, 'cert_total_weight': sum(cert['weights'])},
          open('primal_used.json', 'w'), indent=1)
