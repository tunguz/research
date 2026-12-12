#!/usr/bin/env python3
"""Negative control for dead_cert.py / dead_cert_qw.py: on words that Cone
declares POVM-excludable, the certificate checks must FAIL."""
import os, sys, json, warnings
warnings.filterwarnings('ignore')
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dead_cert as DC
import dead_cert_qw as DQ
from common import *   # noqa (path set by dead_cert)

if __name__ == '__main__':
    out = {}
    for lib, idx, mod in (('real2', [0, 2, 8, 11, 18, 20], 'real'), ('e57', [1, 4, 11, 12, 16, 17], 'qw')):
        C = Config(alice_from(lib, idx))
        cone = PC.Cone(C, None)
        rng = np.random.default_rng(1)
        res = []
        for w in rng.choice(len(C.words), 40, replace=False):
            e = 0
            for g, m in enumerate(cone.masks):
                if (m >> int(w)) & 1:
                    e |= 1 << g
            if not cone.feasible(e):
                continue
            rays = []
            for x, o in enumerate(C.words[int(w)]):
                a = C.alice[x][o]
                if not any(same_ray(a, r) for r in rays):
                    rays.append(a)
            r = DC.certify(rays, True) if mod == 'real' else DQ.certify(rays)
            res.append((int(w), r.get('t'), r.get('exact_rational_check', r.get('exact_qw_check'))))
            if len(res) >= 6:
                break
        out['%s %s' % (lib, idx)] = res
        print(lib, idx, res, flush=True)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out', 'neg_control.json'), 'w'))
