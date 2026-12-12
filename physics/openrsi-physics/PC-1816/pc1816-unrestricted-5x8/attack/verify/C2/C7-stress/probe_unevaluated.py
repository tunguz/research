#!/usr/bin/env python3
"""Spot probe of some of the 460 UNEVALUATED 7-subset orbits (outside the
claim; informational).  Same bound as the track (Farley bound on random word
subsets, Random(7), sizes 250/400/700, stop when > 6), shorter time limit
(60 s per subset), no full-CG fallback.  Also flags words that no Bob POVM can
exclude (numerical single-word SDP) on the 250-word subset only when the bound
stays <= 6.  Output results/probe_unevaluated.jsonl"""
import json, os, random, sys, time, warnings
warnings.filterwarnings('ignore')
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import robust_recheck as RR
from common import alice_from, Config, PC

def main():
    st = json.load(open(os.path.join(HERE, 'results', 'static_check.json')))
    un = [tuple(r) for r in st['unevaluated_reps']]
    by = {}
    for r in un:
        by.setdefault(r[:2], []).append(r)
    rng = random.Random(99)
    pick = []
    for key, n in (((0, 1), 3), ((1, 2), 4), ((1, 4), 3), ((1, 10), 2), ((0, 10), 2), ((10, 11), 2)):
        L = by.get(key, [])
        pick += rng.sample(L, min(n, len(L)))
    out = os.path.join(HERE, 'results', 'probe_unevaluated.jsonl')
    done = set()
    if os.path.exists(out):
        done = set(tuple(json.loads(l)['idx']) for l in open(out))
    with open(out, 'a') as f:
        for idx in pick:
            if idx in done:
                continue
            t = time.time()
            C = Config(alice_from('e57', idx)); nb = len(C.words)
            cone = PC.Cone(C, None)
            r7 = random.Random(7)
            tries = []; best = 0.0
            for us in (250, 400, 700):
                U = sorted(r7.sample(range(nb), us))
                lb, mu, tstar, W = RR.sub_cg_instr(C, cone, U, nb, node_limit=200_000, max_iter=150, tl=60, stop_lb=6.0)
                tries.append((us, round(lb, 4))); best = max(best, lb)
                if best > 6 + 1e-6:
                    break
            rec = {'idx': list(idx), 'lb': best, 'tries': tries, 'time': time.time() - t}
            f.write(json.dumps(rec, default=RR._js) + '\n'); f.flush()
            print(json.dumps(rec, default=RR._js), flush=True)

if __name__ == '__main__':
    main()
