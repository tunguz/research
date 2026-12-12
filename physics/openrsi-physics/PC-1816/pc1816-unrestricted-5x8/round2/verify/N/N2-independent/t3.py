import numpy as np, time, json
from mylib import Cfg, PointOracle, DistOracle, column_generation
c = Cfg('u12', [0,19,20,25,47,53])
for name, o in [('exactI-eps', PointOracle(c, np.eye(3))), ('exactI-dist', DistOracle(c, np.eye(3), tol=1e-9))]:
    r = column_generation(o, seconds=100, price_seconds=100)
    print(name, r.get('converged'), r.get('lp_upper'), r.get('best_lb'), r.get('time'), r.get('status'))
cls = [json.loads(l) for l in open('classify72.jsonl')]
r0 = [r for r in cls if r['lib']=='u12' and r['idx']==[0,19,20,25,47,53]][0]
G = np.array([[complex(*z) for z in row] for row in r0['G_lmin']])
o = DistOracle(c, G, tol=1e-6)
r = column_generation(o, seconds=100, price_seconds=100)
print('Glmin-dist1e-6', r.get('converged'), r.get('lp_upper'), r.get('best_lb'), r.get('time'))
