#!/usr/bin/env python3
"""Verifier C3: conditioning of the prov68 witness.  Singular values of the Jacobian of the (non-trivial) residual
rows at the saved witness: if the rows have full rank with smallest singular value sigma >> residual, a
Newton-Kantorovich argument puts an exact solution within ~ residual/sigma of the witness, far closer than the
witness's distance to ray coincidence (1 - max overlap ~ 2.5e-4)."""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import num_recheck as N
w = json.load(open(os.path.join(HERE, 'prov68_realization_r400.json')))
core = [tuple(map(tuple, e)) for e in w['edges']]
ce, P = N.compress(core)
pb = N.Prob(ce, P, np.log(400.0) / 2)
V = np.array(w['alice_vectors_re']) + 1j * np.array(w['alice_vectors_im'])
s = np.log(np.array(w['G_diag']))
z = np.concatenate([V.real.ravel(), V.imag.ravel(), s])
f = pb.fun(z)
J = pb.jac(z)
npair = pb.npair
# drop identically-zero rows (imaginary parts of the diagonal norm residuals)
diag = np.array([a == b for a, b in zip(pb.ia, pb.ib)])
keep = np.concatenate([np.ones(npair, bool), ~diag])
Jk, fk = J[keep], f[keep]
sv = np.linalg.svd(Jk, compute_uv=False)
out = {'rows': int(Jk.shape[0]), 'cols': int(Jk.shape[1]), 'rank_1e-10': int((sv > 1e-10 * sv[0]).sum()),
       'sigma_max': float(sv[0]), 'sigma_min': float(sv[-1]), 'residual_norm': float(np.linalg.norm(fk)),
       'kantorovich_scale_residual_over_sigma_min': float(np.linalg.norm(fk) / sv[-1]),
       'one_minus_max_overlap': 1 - w['largest_cross_setting_overlaps'][0][0]}
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(HERE, 'prov68_jacobian.json'), 'w'), indent=1)
