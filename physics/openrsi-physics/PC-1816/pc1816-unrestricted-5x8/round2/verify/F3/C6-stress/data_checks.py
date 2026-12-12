import json, os
F = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
recs = []
for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
    for l in open(os.path.join(F, 'data', fn)):
        r = json.loads(l); r['src'] = fn; recs.append(r)
print('raw records', len(recs))
keys = {}
for r in recs:
    k = (r['name'], r['point'], r['src'].startswith('points2_near'))
    keys.setdefault(k, []).append(r)
print('distinct (orbit, point, near) keys', len(keys))
dups = {k: [x.get('indep_lb') for x in v] for k, v in keys.items() if len(v) > 1}
print('keys with duplicates', len(dups), list(dups.items())[:10])
# unexcludable / not in W
bad = [(r['name'], r['point'], r.get('unexcludable_at_G'), r.get('G_in_W_socp')) for r in recs if r.get('unexcludable_at_G') != 0]
print('records not in W:', bad)
c3 = {a['name']: a for a in json.load(open(os.path.join(ROOT, 'attack', 'povm', 'families', 'results.json')))['alive_configurations']}
# I3 consistency: indep_lb at I3 <= round one integer upper and <= fractional (if complete)
print('\nI3 records: indep_lb vs round-one values')
for r in recs:
    if r['point'] == 'I3':
        a = c3.get(r['name'], {})
        print('%-36s indep_lb %3s  r1 lb %-8s r1 int_upper %-5s  ok(<=upper) %s' % (r['name'], r.get('indep_lb'), a.get('best_valid_lower_bound_fractional'), a.get('povm_int_upper'),
              (a.get('povm_int_upper') is None) or (r.get('indep_lb') or 0) <= a.get('povm_int_upper')))
# margins at points with t>0
T = {}
rows = []
for k, v in keys.items():
    r = max(v, key=lambda x: x.get('best_lb') or 0)
    if r['point'] == 'I3':
        continue
    rows.append((r.get('best_lb', 0) - r['target'], r['name'], r['point'], r['src'], r.get('indep_lb'), r.get('best_lb'), r['target'], r['eig']))
rows.sort()
print('\nTightest t>0 points (margin = best_lb - T(m)):')
for x in rows[:30]:
    print('margin %5.1f %-36s %-22s %-22s indep %s best %s T %d eig %s' % (x[0], x[1], x[2], x[3], x[4], x[5], x[6], [round(e, 4) for e in x[7]]))
print('number of t>0 points:', len(rows), ' with margin <= 2:', sum(1 for x in rows if x[0] <= 2), ' <=3:', sum(1 for x in rows if x[0] <= 3))
json.dump([{'margin': x[0], 'name': x[1], 'point': x[2], 'src': x[3], 'indep_lb': x[4], 'best_lb': x[5], 'T': x[6]} for x in rows], open('point_margins.json', 'w'), indent=1)
# flagged point files
for f in sorted(os.listdir(os.path.join(F, 'data'))):
    if f.startswith('flag_') or f.startswith('check_indep_flag'):
        d = json.load(open(os.path.join(F, 'data', f)))
        d = d if isinstance(d, dict) else d[0]
        print('\n', f, {k: d.get(k) for k in ('name', 'point', 'indep_lb', 'best_lb', 'complete', 'lp', 'lp_restricted', 'int_upper', 'int_sizes', 'iters', 'pairs', 'pairs_certified', 'certified_lower_bound', 'time', 'wall', 'tries')})
