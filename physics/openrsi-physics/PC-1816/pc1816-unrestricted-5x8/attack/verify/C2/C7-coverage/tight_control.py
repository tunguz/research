#!/usr/bin/env python3
"""C7 audit, part 8 (positive/soundness control at a tight instance): the
evaluated reps containing an image of Cabello's 5-basis configuration have
true POVM cover <= 9 (Cabello's 9 projective Bob bases lift).  Run the
CURRENT subset column generation WITHOUT early stop on the archived seed-7
word subsets and check that the Farley bound never exceeds 9."""
import json, os, sys, random, time, warnings
warnings.filterwarnings('ignore')
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
from common import Config, alice_from, PC
from hard_configs import sub_cg

if __name__ == '__main__':
    out = []
    for idx in json.loads(sys.argv[1]):
        C = Config(alice_from('e57', idx)); nb = len(C.words); cone = PC.Cone(C, None)
        rng = random.Random(7); t = time.time(); tries = []
        for us in (250, 400, 700):
            U = sorted(rng.sample(range(nb), us))
            lb, lp = sub_cg(C, cone, U, nb, node_limit=200_000, max_iter=150, tl=100, stop_lb=None)
            tries.append((us, float(lb), None if lp is None else float(lp)))
            print(idx, us, 'bound %.6f' % lb, 'restricted LP %.6f' % lp, 'VIOLATION(>9)' if lb > 9 + 1e-6 else 'ok', '%.0fs' % (time.time() - t), flush=True)
        out.append({'idx': idx, 'tries': tries, 'violation': any(l > 9 + 1e-6 for _, l, _ in tries)})
        json.dump(out, open(sys.argv[2], 'w'), indent=1)
    print('DONE violations', sum(o['violation'] for o in out), flush=True)
