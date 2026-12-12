#!/usr/bin/env python3
"""C7 audit, part 9: repro_cert.run + independent oracle/B&B (re_oracle) for
further near-threshold orbits, one after another."""
import json, sys, pickle, time
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/C2/C7-coverage')
import numpy as np
import repro_cert as RC
import re_oracle as RO

if __name__ == '__main__':
    idxs = json.loads(sys.argv[1]); outp = sys.argv[2]
    out = []
    for idx in idxs:
        r = RC.run(tuple(idx))
        geo = RO.Geo(r['idx'])
        dis = 0; bl = 0
        for E, ok in r['cache'].items():
            d = geo.dist_to_cone(E); geo.cache[E] = d
            if (d < 1e-6) != ok: dis += 1
            if 1e-7 < d < 1e-3: bl += 1
        mu = np.asarray(r['cert']['mu'])
        W2, T2, nodes = RO.bb_max(geo, mu)
        rec = {'idx': r['idx'], 'lb_repro': float(r['lb']), 'tries': [(u, float(v)) for u, v in r['subset_tries']],
               'n_decisions': len(r['cache']), 'disagree': dis, 'borderline': bl,
               'sum_mu': float(mu.sum()), 'tstar': float(r['cert']['tstar']), 'W_archived_oracle': float(r['cert']['W']),
               'W_independent': float(W2), 'extra_sdps': len(geo.cache) - len(r['cache']),
               'bound_independent': float(mu.sum() / max(1.0, W2))}
        print(json.dumps(rec), flush=True)
        out.append(rec)
        json.dump(out, open(outp, 'w'), indent=1)
    print('DONE', flush=True)
