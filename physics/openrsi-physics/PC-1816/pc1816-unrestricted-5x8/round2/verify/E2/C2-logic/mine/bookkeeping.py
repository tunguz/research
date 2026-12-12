#!/usr/bin/env python3
"""Bookkeeping for claim C2: union of verified records, distinctness, membership
in the 143 alive orbits / 644 reps, W categories, unimodular orbits, word counts."""
import json, os, collections
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven'
TC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/E2/C2-logic/track_copy'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
OUT = os.path.dirname(os.path.abspath(__file__))
files = ['anystate_certs', 'anystate_certs2', 'anystate_certs3', 'anystate_certs4', 'anystate_certs5', 'anystate_certs6', 'anystate_certs7']
ver = []
per_file = {}
for f in files:
    o = json.load(open(os.path.join(TC, 'verify_anystate_out_%s.json' % f)))
    per_file[f] = {'records': o['records'], 'verified': len(o['verified']), 'failed': len(o['failed']), 'skipped': o['skipped']}
    ver += [(f, v[0], tuple(v[1])) for v in o['verified']]
keys = [(l, i) for _, l, i in ver]
cnt = collections.Counter(keys)
dups = [k for k, c in cnt.items() if c > 1]
uniq = sorted(set(keys))
reps = json.load(open(os.path.join(ROOT, 'attack/povm/survivors/results/e57_seven_reps.json')))
repset = set(tuple(r) for r in reps['reps'])
orb = [json.loads(l) for l in open(os.path.join(SRC, 'results/orbits7.jsonl'))]
R = json.load(open(os.path.join(SRC, 'results.json')))
verdicts = collections.Counter()
alive = set()
for r in orb:
    v = r.get('verdict')
    verdicts[v] += 1
print('orbits7 keys', list(orb[0].keys()))
print('verdict counter', verdicts)
for r in orb:
    if r.get('verdict') and 'dead' not in r['verdict']:
        alive.add(tuple(r['idx']))
Weq = set(tuple(x) for x in R['W_equal_I3'])
Wamb = set(tuple(x[0]) for x in R['W_ambiguous_1e-5'])
Wlar = set(tuple(x) for x in R['W_larger_than_I3'])
noex = set(tuple(x) for x in R['alive_W_larger_without_anystate_exclusion'])
anyR = set(tuple(x) for x in R['anystate_exact_7x6_excluded']['configs'])
U = set(i for _, i in uniq)
uni = [(10, 11, 12, 13, 14, 16, 19), (10, 11, 13, 14, 16, 18, 19)]
# word count per pair over verified records
wc = []
for f in files:
    vset = set(i for ff, l, i in ver if ff == f)
    for line in open(os.path.join(SRC, 'results', f + '.jsonl')):
        r = json.loads(line)
        if tuple(r['idx']) in vset and r.get('all_pairs_certified'):
            for p in r['pairs']:
                wc.append(len(p['certificate']['words']))
res = {
    'per_file': per_file,
    'verified_total_records': len(ver),
    'distinct_configs': len(uniq),
    'duplicates': [list(map(list, d)) if False else [d[0], list(d[1])] for d in dups],
    'libs': sorted(set(l for l, _ in uniq)),
    'all_idx_len7_distinct': all(len(i) == 7 and len(set(i)) == 7 for i in U),
    'all_in_644_reps': all(i in repset for i in U),
    'n_alive_set': len(alive),
    'all_in_alive143': all(i in alive for i in U),
    'n_W_eq': len(U & Weq), 'n_W_amb': len(U & Wamb), 'n_W_larger': len(U & Wlar),
    'W_sets_sizes': [len(Weq), len(Wamb), len(Wlar)],
    'W_sets_partition_alive': (Weq | Wamb | Wlar) == alive and len(Weq) + len(Wamb) + len(Wlar) == len(alive),
    'not_W_classified': [list(i) for i in U - (Weq | Wamb | Wlar)],
    'intersection_with_noexclusion_list': [list(i) for i in U & noex],
    'n_noexclusion_list': len(noex),
    'U_plus_noex_equals_alive': (U | noex) == alive,
    'results_json_anystate_configs_equal_U': anyR == U,
    'unimodular_included': [i in U for i in uni],
    'words_per_pair_min_max': [min(wc), max(wc)], 'n_pairs': len(wc),
}
print(json.dumps(res, indent=1))
json.dump(res, open(os.path.join(OUT, 'bookkeeping.json'), 'w'), indent=1)
