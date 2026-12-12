#!/usr/bin/env python3
"""Merge pairdist_all.jsonl, retry_failed.json, certify_hard.json, controls.json
and flag_probe_*.json into results.json (verifier C5-stress)."""
import itertools, json, os, collections
HERE = os.path.dirname(os.path.abspath(__file__))
T = {3: 14, 4: 11, 5: 8, 6: 7, 7: 6}


def min_vc(edges):
    verts = sorted({v for e in edges for v in e})
    for k in range(len(verts) + 1):
        for C in itertools.combinations(verts, k):
            if all(e[0] in C or e[1] in C for e in edges):
                return k
    return 0


R = [json.loads(l) for l in open(os.path.join(HERE, 'pairdist_all.jsonl'))]
rt = json.load(open(os.path.join(HERE, 'retry_failed.json')))
ch = json.load(open(os.path.join(HERE, 'certify_hard.json')))
cert_later = set()
for r in rt['retries']:
    if r['exact_certified_on_retry']:
        cert_later.add((r['name'], r['point'], r['file'], tuple(r['pair'])))
for r in ch:
    if any(r.get(s, {}).get('exact_ok') for s in ('CLARABEL', 'SCS')):
        # certify_hard does not store the file; match by (name, point, pair)
        cert_later.add((r['name'], r['point'], None, tuple(r['pair'])))
recs = []
compatible_pairs = []
for x in R:
    still = []
    for p in x['failed_exact']:
        key = (x['name'], x['point'], x['file'], tuple(p[:2]))
        if key in cert_later or (x['name'], x['point'], None, tuple(p[:2])) in cert_later:
            continue
        still.append(tuple(p[:2]))
    for p in still:
        compatible_pairs.append({'name': x['name'], 'point': x['point'], 'file': x['file'], 'pair': list(p)})
    x['uncertified_final'] = [list(p) for p in still]
    x['exact_bound_final'] = x['size'] - min_vc(still)
    recs.append(x)
pts = {}
for x in recs:
    k = (x['name'], x['point'])
    if k not in pts or x['exact_bound_final'] > pts[k]['exact_bound_final']:
        pts[k] = x
nonI = {k: v for k, v in pts.items() if k[1] != 'I3'}
main = {k: v for k, v in nonI.items() if not v['file'].startswith('points2_near')}
near = {k: v for k, v in nonI.items() if v['file'].startswith('points2_near')}
fp = {}
for mode in ('fn', 'clique'):
    p = os.path.join(HERE, 'flag_probe_%s.json' % mode)
    if os.path.exists(p):
        fp[mode] = json.load(open(p))
flag9 = 9   # flag_indep 9-word set: exactly certified (crosscheck_flag9.json)
# larger pairwise-incompatible sets found by this verifier (exact; crosscheck_*.json)
extra = {('mubF6_s6:000|001|002|004|010|011', 'D210_t0.10'): ('crosscheck_clique14.json', 14),
         ('mubF6_s6:000|001|002|004|010|013', 'D150_t0.10'): ('crosscheck_mubF6_s6_000-001-002-004-010-013_D150_t0.10.json', 15),
         ('mubF6_s6:000|001|002|010|011|015', 'D210_t0.20'): ('crosscheck_mubF6_s6_000-001-002-010-011-015_D210_t0.20.json', 11),
         ('mubF6_s6:000|001|002|004|010|013', 'I3'): ('crosscheck_mubF6_s6_000-001-002-004-010-013_I3.json', 7),
         ('mubF6_s6:000|001|002|004|010|011', 'I3'): ('crosscheck_mubF6_s6_000-001-002-004-010-011_I3.json', 9),
         ('mubF6_s6:000|001|002|003|010|014', 'I3'): ('crosscheck_mubF6_s6_000-001-002-003-010-014_I3.json', 8),
         ('mubF6_s6:000|001|002|003|004|011', 'I3'): ('crosscheck_mubF6_s6_000-001-002-003-004-011_I3.json', 9)}
extra_checked = {}
for k, (fn, sz) in extra.items():
    d = json.load(open(os.path.join(HERE, fn)))
    assert d['size'] == sz and d['exact_ok'] == d['pairs'] and d['track_says_feasible'] == 0
    extra_checked['%s @ %s' % k] = {'file': fn, 'size': sz, 'pairs_exact': d['exact_ok'], 'min_primal_residual': d['min_primal_residual'],
                                    'track_cone_says_infeasible_all': True}
per_orbit = {}
for (nm, pt), v in nonI.items():
    b = v['exact_bound_final']
    if (nm, pt) == ('mubF6_s6:000|001|002|004|010|011', 'D210_t0.10'):
        b = max(b, flag9)
    o = per_orbit.setdefault(nm, {'m': v['m'], 'T(m)': T[v['m']], 'points': 0, 'min_exact_bound_nonI': None, 'at': None})
    o['points'] += 1
    if o['min_exact_bound_nonI'] is None or b < o['min_exact_bound_nonI']:
        o['min_exact_bound_nonI'], o['at'] = b, pt
track = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family/results.json'))
for row in track['table']:
    if row['orbit'] in per_orbit:
        per_orbit[row['orbit']]['I3_lower_bound_round_one'] = row['cover_at_I'].get('lower_bound')
        per_orbit[row['orbit']]['track_min_over_non_I'] = row['min_cover_over_W_points'].get('min_over_non_I_points')
for nm, o in per_orbit.items():
    i3 = o.get('I3_lower_bound_round_one')
    o['min_incl_I3_ceil'] = min(o['min_exact_bound_nonI'], -(-i3 // 1) if i3 else 10 ** 9)
    o['ok_above_T'] = o['min_incl_I3_ceil'] >= o['T(m)'] + 1
    # with this verifier's larger exact sets
    vals = [o['min_exact_bound_nonI']]
    pts_nm = [(k[1], v['exact_bound_final']) for k, v in nonI.items() if k[0] == nm]
    best = []
    for pt, b in pts_nm:
        if (nm, pt) in extra:
            b = max(b, extra[(nm, pt)][1])
        elif (nm, pt) == ('mubF6_s6:000|001|002|004|010|011', 'D210_t0.10'):
            b = max(b, flag9)
        best.append((b, pt))
    o['min_exact_bound_nonI_with_verifier_sets'] = min(best)
changed = [{'name': v['name'], 'point': v['point'], 'stored_size': v['size'], 'exact_bound': v['exact_bound_final'],
            'uncertified_pairs': v['uncertified_final']} for v in nonI.values() if v['exact_bound_final'] < v['size']]
out = {
    'verifier': 'C5-stress (round two, track F3, claim C5)',
    'labels': {'per-point clique bounds': 'exact (integer arithmetic in Q(omega), at the stored floating-point G taken as exact rationals; '
               'the pair cone characterisation is the model theorem)',
               'compatible-pair findings': 'numerical (distance to the pair cone <= 1e-7 by Clarabel native, cvxpy-Clarabel and SCS)',
               'I/3 values': 'round-one numerical Farley bounds, not re-verified here'},
    'counts': {'records': len(recs), 'distinct_points': len(pts), 'distinct_non_I_points': len(nonI),
               'main_non_I': len(main), 'near_I': len(near),
               'pairs_checked': sum(x['pairs'] for x in recs),
               'pairs_exactly_certified': sum(x['pairs'] for x in recs) - len(compatible_pairs),
               'pairs_numerically_compatible': len(compatible_pairs)},
    'ranges_exact': {'main': [min(v['exact_bound_final'] for v in main.values()), max(v['exact_bound_final'] for v in main.values())],
                     'near_I_excluding_flagged': sorted(v['exact_bound_final'] for k, v in near.items() if k != ('mubF6_s6:000|001|002|004|010|011', 'D210_t0.10'))[0:1] +
                                                 [max(v['exact_bound_final'] for v in near.values())]},
    'points_with_stored_set_overstated': changed,
    'numerically_compatible_pairs': compatible_pairs,
    'per_orbit': per_orbit,
    'all_orbits_ok': all(o['ok_above_T'] for o in per_orbit.values()),
    'flagged_point': {'name': 'mubF6_s6:000|001|002|004|010|011', 'point': 'D210_t0.10',
                      'stored_set_exact_bound': pts[('mubF6_s6:000|001|002|004|010|011', 'D210_t0.10')]['exact_bound_final'],
                      'flag_indep_9_set_exact': flag9, 'probe': fp},
    'extra_sets_found_by_verifier': extra_checked,
    'controls': json.load(open(os.path.join(HERE, 'controls.json'))) if os.path.exists(os.path.join(HERE, 'controls.json')) else None,
}
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(json.dumps({k: out[k] for k in ('counts', 'ranges_exact', 'all_orbits_ok')}, indent=1))
for c in changed:
    print(c)
for nm, o in sorted(per_orbit.items()):
    print(nm, o)
