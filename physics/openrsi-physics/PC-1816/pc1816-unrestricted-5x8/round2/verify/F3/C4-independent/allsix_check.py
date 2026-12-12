#!/usr/bin/env python3
"""Reproduce round one's three W supports for mubF6_s6:000|001|002|003|004|005 (0.0928 in +lambda1,
0.0909 in +lambda3, 0.1155 in -lambda8) with the own primal + certified dual (validation of c4lib)."""
import json, os, sys
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import c4lib as L
nm = 'mubF6_s6:000|001|002|003|004|005'
n, spec = L.load_specs()[nm]
C = L.Conf(nm, n, spec)
P = L.Primal(C); D = L.Dual(C)
gm = dict(L.gellmann())
out = {'name': nm, 'm': C.m}
for lab, sg in (('sym01', 1), ('l3', 1), ('l8', -1)):
    M = sg * gm[lab]
    P.solve(L.vec_from_herm(M) * L.WT); G, res, miny, ming, tr = P.check()
    D.solve(M); cert = D.certify()
    out['%s%+d' % (lab, sg)] = {'primal': float(np.trace(M @ G).real), 'cert_upper': cert['bound'], 'res': res,
                                 'eig': sorted(np.linalg.eigvalsh(G).tolist())}
    print(nm, lab, sg, 'primal %.6f cert ub %.6f res %.1e eig %s' % (np.trace(M @ G).real, cert['bound'], res,
          np.round(sorted(np.linalg.eigvalsh(G)), 5)), flush=True)
json.dump(out, open(os.path.join(HERE, 'data', 'allsix_check.json'), 'w'), indent=1)
