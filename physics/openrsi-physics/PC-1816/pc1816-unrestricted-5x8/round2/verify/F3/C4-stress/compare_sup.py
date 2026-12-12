"""Compare independent dual supports (data/sup_*.json) with the track's wclass.json supports."""
import os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
wc = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family/data/wclass.json'))
MAP = {'offdiag_3+1': 'sym01+1', 'offdiag_3-1': 'sym01-1', 'offdiag_4+1': 'asym01-1', 'offdiag_4-1': 'asym01+1',
       'offdiag_5+1': 'sym02+1', 'offdiag_5-1': 'sym02-1', 'offdiag_6+1': 'asym02-1', 'offdiag_6-1': 'asym02+1',
       'offdiag_7+1': 'sym12+1', 'offdiag_7-1': 'sym12-1', 'offdiag_8+1': 'asym12-1', 'offdiag_8-1': 'asym12+1',
       'l3+1': 'l3+1', 'l3-1': 'l3-1', 'l8+1': 'l8+1', 'l8-1': 'l8-1'}
names = [l.strip() for l in open(os.path.join(HERE, 'data', 'names30.txt')) if l.strip()]
out = {}
allpts = []
for nm in names:
    f = os.path.join(HERE, 'data', 'sup_' + nm.replace(':', '_').replace('|', '-') + '.json')
    if not os.path.exists(f):
        print(nm, 'missing'); continue
    d = json.load(open(f)); r = wc[nm]
    diffs = [abs(r['support'][k] - d['support'][v]) for k, v in MAP.items()]
    mine_max = d['max_abs_support']
    eigs = [p['eig'] for p in d['points'].values() if p]
    tr = [p['trace'] for p in d['points'].values() if p]
    lo = min(min(e) for e in eigs); hi = max(max(e) for e in eigs)
    pur = max(sum(x * x for x in e) for e in eigs)
    cls = '{I/3}' if mine_max < 1e-6 else 'larger than {I/3}'
    out[nm] = {'m': d['m'], 'max_abs_diff_vs_track': max(diffs), 'mine_max_abs_support': mine_max,
               'track_max_abs_support': r['max_abs_support'], 'class_mine': cls, 'class_track': r['W_type'],
               'agree': cls == r['W_type'], 'eig_range_mine_GellMann_pts': [lo, hi], 'max_purity_mine_pts': pur,
               'trace_range': [min(tr), max(tr)]}
    print('%-40s m%d diff %.2e  mine %.4g track %.4g  %s / %s  eig [%.4f, %.4f] pur %.4f' % (
        nm, d['m'], max(diffs), mine_max, r['max_abs_support'], cls, r['W_type'], lo, hi, pur))
print('all agree:', all(v['agree'] for v in out.values()), len(out))
json.dump(out, open(os.path.join(HERE, 'data', 'compare_sup.json'), 'w'), indent=1)
