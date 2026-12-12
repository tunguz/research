#!/usr/bin/env python3
"""Second-solver cross-check (SCS, first-order splitting) of the 16 Gell-Mann supports with the
own primal formulation, for the six claimed W = {I/3} orbits and three larger-W orbits.
Usage: scs_check.py WORKER NWORKERS  -> data/scs_<orbit>.json
"""
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import c4lib as L  # noqa: E402

NAMES = ['mubF6_s3:000|002|004', 'mubF12_s3:000|004|008', 'mubF6_s4:000|001|002|003', 'mubF6_s4:000|001|002|004',
         'mubF6_s5:000|001|002|004|011', 'mubF6_s6:000|001|002|004|011|012',
         'mubF6_s4:000|003|012|015', 'mubF6_s5:000|001|002|004|010', 'mubF6_s6:000|001|003|004|010|015']


def main():
    wk, nwk = int(sys.argv[1]), int(sys.argv[2])
    specs = L.load_specs()
    for i, nm in enumerate(NAMES):
        if i % nwk != wk:
            continue
        f = os.path.join(HERE, 'data', 'scs_%s.json' % nm.replace(':', '_').replace('|', '-'))
        if os.path.exists(f):
            continue
        t0 = time.time()
        n, spec = specs[nm]
        C = L.Conf(nm, n, spec)
        P = L.Primal(C)
        out = {'name': nm, 'm': C.m, 'support': {}}
        for lab, M in L.gellmann():
            for sg in (1, -1):
                st = P.solve(L.vec_from_herm(sg * M) * L.WT, solver='SCS', eps_abs=1e-8, eps_rel=1e-8, max_iters=200000)
                ent = {'status': st}
                if P.g.value is not None:
                    G, res, miny, ming, tr = P.check()
                    ent.update({'value': float(np.trace(sg * M @ G).real), 'res': res, 'minY': miny, 'minG': ming})
                out['support']['%s%+d' % (lab, sg)] = ent
        vals = [e.get('value', np.nan) for e in out['support'].values()]
        out['max_value'] = float(np.nanmax(vals))
        out['max_abs_value'] = float(np.nanmax(np.abs(vals)))
        out['time'] = round(time.time() - t0, 1)
        json.dump(out, open(f, 'w'), indent=1)
        print(nm, 'SCS max support %.3e  max|support| %.3e' % (out['max_value'], out['max_abs_value']),
              'statuses', sorted(set(e['status'] for e in out['support'].values())), '%.1fs' % out['time'], flush=True)


if __name__ == '__main__':
    main()
