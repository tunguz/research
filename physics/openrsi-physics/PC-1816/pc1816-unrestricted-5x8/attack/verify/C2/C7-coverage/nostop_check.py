#!/usr/bin/env python3
"""C7 audit, part 7: hypothesis check for the old-code mismatches: the
unarchived first-run version ran subset column generation without the
in-loop early stop (stop_lb).  Re-run the CURRENT hard_configs.sub_cg with
stop_lb=None on the same random word subsets (seed 7, same sequence of
sample sizes as e57_seven.job) and report the bound reached for the
LAST subset try of the archived record."""
import json, os, sys, random, time, warnings
warnings.filterwarnings('ignore')
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
from common import Config, alice_from, PC
from hard_configs import sub_cg

if __name__ == '__main__':
    arch = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))}
    out = []
    for idx in json.loads(sys.argv[1]):
        a = arch[tuple(idx)]
        C = Config(alice_from('e57', idx)); nb = len(C.words); cone = PC.Cone(C, None)
        rng = random.Random(7); t = time.time(); tries = []
        for us, lbarch in a['subset_tries']:
            U = sorted(rng.sample(range(nb), us))
            last = (us == a['subset_tries'][-1][0])
            lb, lp = sub_cg(C, cone, U, nb, node_limit=200_000, max_iter=150, tl=240, stop_lb=None if last else 6.0)
            tries.append((us, round(float(lb), 4), lbarch))
        rec = {'idx': idx, 'tries_nostop_last': tries, 'time': time.time() - t}
        print(json.dumps(rec), flush=True)
        out.append(rec)
    json.dump(out, open(sys.argv[2], 'w'), indent=1)
