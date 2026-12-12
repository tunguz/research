#!/usr/bin/env python3
"""Read-only cross-check of E2's W flags against track N's classify_e57_seven.jsonl."""
import json, collections
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/'
N = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate/results/'
R = json.load(open(E2 + 'results.json'))
lab = {}
for i in R['W_larger_than_I3']: lab[tuple(i)] = 'W>{I/3}'
for i in R['W_equal_I3']: lab[tuple(i)] = 'W={I/3}'
for x in R['W_ambiguous_1e-5']: lab[tuple(x[0])] = 'ambiguous'
orb = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(E2 + 'results/orbits7.jsonl')}
for i, o in orb.items():
    if i not in lab:
        lab[i] = 'dead-at-I' if o['verdict'] == 'dead-exact' else 'UNLABELLED:' + o['verdict']
Nrows = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(N + 'classify_e57_seven.jsonl')}
sup = {}
for l in open(N + 'classify_e57_seven_supports.jsonl'):
    r = json.loads(l); sup[tuple(r['idx'])] = r
c = collections.Counter((Nrows[i]['W'], lab[i]) for i in Nrows)
out = {'same_orbit_set': set(Nrows) == set(lab), 'n_N': len(Nrows), 'n_E2': len(lab),
       'pair_counts': {str(k): v for k, v in sorted(c.items())}}
amb = [tuple(x[0]) for x in R['W_ambiguous_1e-5']]
out['ambiguous_in_N'] = {}
for i in amb:
    s = sup.get(i, {})
    out['ambiguous_in_N'][str(list(i))] = {'N_label': Nrows[i]['W'],
                                           'N_supports': s.get('supports'), 'N_keys': list(s.keys())[:30]}
# disagreements where both decided
dis = [(list(i), Nrows[i]['W'], lab[i]) for i in Nrows if
       (Nrows[i]['W'] == 'I3' and lab[i] != 'W={I/3}') or (Nrows[i]['W'] == 'larger' and lab[i] not in ('W>{I/3}', 'ambiguous'))
       or (Nrows[i]['W'] in ('empty', 'nonempty-without-I') and lab[i] != 'dead-at-I')
       or (lab[i] == 'dead-at-I' and Nrows[i]['W'] in ('I3', 'larger', 'nonempty(I in W)'))]
out['disagreements'] = dis
json.dump(out, open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/E2/C4-stress/crosscheck_N.json', 'w'), indent=1)
print(json.dumps(out, indent=1)[:4000])
