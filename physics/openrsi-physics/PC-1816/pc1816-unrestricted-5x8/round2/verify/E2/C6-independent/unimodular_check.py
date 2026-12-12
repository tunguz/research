import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep as I
R = I.library(); B = I.bases_of(R)
uni = [b for b, t in enumerate(B) if all(all(x != I.ZERO for x in R[r]) for r in t)]
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'
jobs = [tuple(i) for l, i in json.load(open(SRC + 'jobs_alive_new.json'))]
O = [json.loads(l) for l in open(SRC + 'orbits7.jsonl')]
alive = [tuple(o['idx']) for o in O if o['verdict'] != 'dead-exact']
res = {'unimodular_bases': uni,
       'all_unimodular_reps_among_112': [j for j in jobs if all(b in uni for b in j)],
       'all_unimodular_reps_among_143_alive': [j for j in alive if all(b in uni for b in j)],
       'all_unimodular_reps_among_644': [tuple(o['idx']) for o in O if all(b in uni for b in o['idx'])]}
print(res)
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'unimodular_check.json'), 'w'))
