#!/usr/bin/env python3
"""Farley-bound column generation (families' cg_farley.run, imported) for one
configuration at G = I, with an integer cover over the generated columns
(constructive upper bound).  Output to this folder.  Numerical.
Usage: farley_one.py CFGFILE NAME minutes [node_budget]"""
import sys, os, json, time
sys.dont_write_bytecode = True
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
import warnings; warnings.filterwarnings('ignore')
import fam_common as FC
import run_eval as RE
import cg_farley as CF
HERE = os.path.dirname(os.path.abspath(__file__))
cfgfile, nm, minutes = sys.argv[1], sys.argv[2], float(sys.argv[3])
budget = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', cfgfile)))}
al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
tag = nm.replace(':', '_').replace('|', '-')
with open(os.path.join(HERE, 'logs', 'farley_%s.log' % tag), 'w') as log:
    res = CF.run(al, None, budget, 100000, minutes, log)
cols = res.pop('int_cols', None)
nb = len(FC.Config(al).words)
k, sol = FC.milp_min_cover(cols, nb, time_limit=120)
res['int_upper_from_generated_cols'] = k
res['int_sizes'] = None if sol is None else sorted((FC.popcount(x) for x in sol), reverse=True)
res['name'] = nm
hist = res.pop('hist')
res['iters'] = len(hist); res['last'] = hist[-1]
json.dump(res, open(os.path.join(HERE, 'data', 'farley_%s.json' % tag), 'w'), indent=1)
print(json.dumps(res))
