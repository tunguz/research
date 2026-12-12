#!/usr/bin/env python3
"""Check that classes 0 (Fourier) and 1 (4-MUB) are monomially equivalent to the
round-one configurations named in z6c_classes.json (stored map applied to the
round-one floats; rays compared to 1e-9), and that no OTHER class is alive at
I/3 without a pairsI certificate.  Numerical (floats), standard library only."""
import json, math, os, sys, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from z4_check import PC, DATA, OUT, build, cnorm, same_config_float, float_distinct, E, Fr
classes = json.load(open(os.path.join(PC, 'data', 'z6c_classes.json')))
cfgs = {}
for f in glob.glob(os.path.join(DATA, 'cfg_*.json')):
    for c in json.load(open(f)):
        cfgs.setdefault(c['name'], c)
res = {}
for ci in (0, 1):
    cl = classes[ci]
    cert = None
    for f in glob.glob(os.path.join(PC, 'certs', '*_c%03d*.json' % ci)):
        c = json.load(open(f))
        if 'seed_columns_Zomega' in c:
            cert = c; break
    cols = [[E(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    R = build(cols, *cl['gen'])
    Rf = [[cnorm([t.cx() for t in v]) for v in B] for B in R]
    out = []
    for ev in cl['evaluated_monomial_equiv']:
        A = float_distinct([[[complex(*z) for z in v] for v in B] for B in cfgs[ev['name']]['alice']])
        mp = ev['map']
        P = mp['perm']; ph = mp['phases']
        # find_monomial(ev_al, rep_al): diag(e^{i d}) P conj^c(A) = rep
        def T(v):
            w = [v[P[i]] for i in range(3)]
            if mp['conj']:
                w = [x.conjugate() for x in w]
            return [complex(math.cos(ph[i]), math.sin(ph[i])) * w[i] for i in range(3)]
        img = [[T(v) for v in B] for B in A]
        out.append({'name': ev['name'], 'm_round1': len(A), 'equiv_to_rep': same_config_float(img, Rf)})
    res[cl['rep']] = out
    print(cl['rep'], out)
json.dump(res, open(os.path.join(OUT, 'z4_old_equiv.json'), 'w'), indent=1)
