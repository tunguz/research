#!/usr/bin/env python3
"""Collect hunt / law / corner / triangle-scan results into results/c5_stress_summary.json."""
import json, math, os, collections
R = 'results/'
ld = lambda f: json.load(open(R + f)) if os.path.exists(R + f) else {}
hunt, law, corner, tri = ld('hunt.json'), ld('law.json'), ld('corner_scan.json'), ld('tri_scan.json')


def stratum(inf):
    a = []
    if inf['tri_slack'] < 1e-6: a.append('triangle')
    if inf['bnd_slack'] < 1e-6: a.append('2m')
    if inf['g1g2_slack'] < 1e-6: a.append('g1=g2')
    return '+'.join(a) or 'interior'


rows = []
for k, r in hunt.items():
    rows.append((int(k), r['reported_residual2'], '+'.join(r['reported_active'] or []), r['cost'], stratum(r['info']),
                 r['interior_realization']))
out = {'hunt': {
    'cores_done': len(rows),
    'interior_realizations': [x for x in rows if x[5]],
    'mine_lower_by_>10pct': [(k, rep, ra, c, s) for k, rep, ra, c, s, _ in rows if c < 0.9 * rep],
    'mine_within_10pct': sum(abs(c - rep) <= 0.1 * rep for _, rep, _, c, _, _ in rows),
    'mine_higher_by_>10pct': sum(c > 1.1 * rep for _, rep, _, c, _, _ in rows),
    'same_stratum': sum(ra == s for _, _, ra, _, s, _ in rows),
    'stratum_mismatch_when_within_10pct_or_lower': [(k, rep, ra, c, s) for k, rep, ra, c, s, _ in rows
                                                  if c <= 1.1 * rep and ra != s],
    'mine_strata': dict(collections.Counter(s for *_, s, _ in rows)),
}}
lawtab = {}
for k, r in law.items():
    L = r['law']
    f = {int(m): v['cost'] for m, v in L.items()}
    ms = sorted(f)
    lawtab[k] = {'reported': r['reported_residual2'], 'f_by_m': f,
                 'slopes_vs_h': [math.log(f[ms[i + 1]] / f[ms[i]]) / math.log(ms[i] / ms[i + 1]) for i in range(len(ms) - 1)],
                 'any_interior_realization': any(v['interior_realization'] for v in L.values()),
                 'min_points': {m: (round(v['info']['s2'], 5), round(v['info']['s3'], 5)) for m, v in L.items()}}
out['law_region_mode'] = lawtab
out['corner_fixed_P10'] = {k: {'reported_e26': v['reported_e26'], 'f': [r['P10'] if 'P10' in r else r.get('s2rep', r.get('P11')) for r in v['rows']],
                               'slopes': v['local_exponents'], 'c6': [r.get('P10_c6') for r in v['rows']],
                               'c8': [r.get('P10_c8') for r in v['rows']]} for k, v in corner.items()}
out['triangle_scan'] = tri
json.dump(out, open(R + 'c5_stress_summary.json', 'w'), indent=1, default=str)
h = out['hunt']
print({k: (v if not isinstance(v, list) else (len(v), v[:12])) for k, v in h.items()})
for k, v in lawtab.items():
    print(k, 'rep %.2e' % v['reported'], {m: '%.2e' % x for m, x in v['f_by_m'].items()}, [round(s, 2) for s in v['slopes_vs_h']], v['any_interior_realization'])
