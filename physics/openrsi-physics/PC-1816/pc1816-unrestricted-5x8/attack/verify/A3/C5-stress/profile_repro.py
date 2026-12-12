#!/usr/bin/env python3
"""Independent recount of the C5 profile directly from the track's state.json (no import of track code)."""
import json, math, statistics, collections, sys
ST = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cegar5x8/results/state.json'
st = json.load(open(ST))
info = st['core_info']
nu = [(k, i) for k, i in enumerate(info) if i['kind'] != 'exact']
res = sorted(i['residual2'] for _, i in nu)
out = {'n_numerical': len(nu), 'min': res[0], 'median': statistics.median(res), 'max': res[-1]}
h = 1 / 26
# recompute active sets from the stored state amplitudes (EDGE_TOL 1e-6)
act = collections.Counter()
mism = []
for k, i in nu:
    s1, s2, s3 = i['state']
    a = []
    if s2 + s3 - 1 < 1e-6: a.append('triangle')
    if s3 - h < 1e-6: a.append('2m')
    if 1 - s2 < 1e-6: a.append('g1=g2')
    if s2 - s3 < 1e-6: a.append('g2=g3')
    lab = '+'.join(a) or 'interior'
    act[lab] += 1
    if a != (i.get('active') or []):
        mism.append((k, a, i.get('active')))
out['active_recomputed'] = dict(act)
out['active_label_mismatches'] = mism
# exponent e with f = 2 * s3^e evaluated at the stored s3 of each minimizer (not only 1/26)
es = []
for k, i in nu:
    s3 = i['state'][2]
    e26 = math.log(i['residual2'] / 2) / math.log(h)
    eloc = math.log(i['residual2'] / 2) / math.log(s3)
    es.append((k, i['residual2'], e26, eloc, '+'.join(i.get('active') or []) or 'interior', i['state'], i.get('confirm_stage', 2), i['settings_used'], i['n_edges']))
out['exp_windows_e26'] = {
    '|e-6|<=0.05': sum(abs(e[2] - 6) <= 0.05 for e in es),
    '5.85<=e<6.45 (rounded 5.9..6.4)': sum(5.85 <= e[2] < 6.45 for e in es),
    '|e-8|<=0.05': sum(abs(e[2] - 8) <= 0.05 for e in es),
    '7.55<=e<8.55 (rounded 7.6..8.5)': sum(7.55 <= e[2] < 8.55 for e in es),
}
# coefficient c if f = c * s3^6 or c * s3^8 at s3 = 1/26
out['coef_if_s3^6_for_cluster'] = sorted(round(e[1] / h ** 6, 3) for e in es if 5.85 <= e[2] < 6.45)
out['coef_if_s3^8_for_cluster'] = sorted(round(e[1] / h ** 8, 3) for e in es if 7.55 <= e[2] < 8.55)
out['non_2m_cores'] = [e for e in es if '2m' not in e[4]]
out['lowest10'] = sorted(es, key=lambda e: e[1])[:10]
out['by_stage'] = dict(collections.Counter(e[6] for e in es))
json.dump(out, open(sys.argv[1], 'w'), indent=1, default=str)
for kk, vv in out.items():
    print(kk, ':', vv if not isinstance(vv, list) or len(vv) < 15 else (vv[:15], '... n=%d' % len(vv)))
