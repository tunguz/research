#!/usr/bin/env python3
"""Census of the never-evaluated Z6c configurations in cfg_eis.json: number of
distinct Alice bases m after de-duplication (no SDPs), and whether the
order-3 ones coincide with Z3c configurations.  Read-only on families."""
import sys, os, json, collections
sys.dont_write_bytecode = True
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
import warnings; warnings.filterwarnings('ignore')
import fam_common as FC
import run_eval as RE
cf = json.load(open(os.path.join(FAM, 'data', 'cfg_eis.json')))
names = set()
for f in ['res_queue1.jsonl', 'res_queue2.jsonl']:
    for l in open(os.path.join(FAM, 'data', f)):
        names.add(json.loads(l)['name'])
def cfgkey(al):
    return frozenset(FC.basis_key(B) for B in al)
z3keys = {}
for c in cf:
    if ':Z3c' in c['name'] or ':S5' in c['name'] or ':S4' in c['name'] or ':C4' in c['name']:
        z3keys[cfgkey(FC.distinct_bases(RE.to_alice(c['alice'])))] = c['name']
cnt = collections.Counter(); per_seed_m7 = collections.Counter(); coincide = collections.Counter()
rows = []
for c in cf:
    if ':Z6c' not in c['name']:
        continue
    al = FC.distinct_bases(RE.to_alice(c['alice']))
    k = cfgkey(al)
    order = c['name'].rsplit('_', 1)[1]
    same = z3keys.get(k)
    evaluated = c['name'] in names
    cnt[(order, len(al), 'evaluated' if evaluated else 'NOT evaluated', 'identical to evaluated S/Z3c config' if same else 'new')] += 1
    if order == 'o6' and len(al) == 7 and not same:
        per_seed_m7[c['name'].split(':')[0]] += 1
    rows.append({'name': c['name'], 'm': len(al), 'evaluated': evaluated, 'identical_to': same})
for k, v in sorted(cnt.items()):
    print(v, k)
print('new m=7 Z6c configs per seed:', dict(per_seed_m7))
json.dump(rows, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'z6c_census.json'), 'w'), indent=0)
