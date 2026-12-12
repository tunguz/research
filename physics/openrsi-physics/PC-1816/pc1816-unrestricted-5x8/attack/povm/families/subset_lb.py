#!/usr/bin/env python3
"""Lower bound on the number of Bob POVM settings for configurations whose
full column generation hit the pricing node limit: fractional cover of a
word subset S (critical words + random words) at G = I or at the stored
W point (cg_subset.py).  Writes/updates data/subset_lb.json.  Numerical."""
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_subset as CS  # noqa: E402

warnings.filterwarnings('ignore')
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')


def main():
    import povm_check as PC
    cfgfile, resfile, nm = sys.argv[1], sys.argv[2], sys.argv[3]
    sizes = [int(x) for x in sys.argv[4].split(',')]
    seeds = [int(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 else [1]
    cfgs = {c['name']: c for c in json.load(open(cfgfile))}
    R = [json.loads(l) for l in open(resfile)]
    r = [r for r in R if r['name'] == nm][0]
    al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
    C = FC.Config(al)
    nb = len(C.words)
    if r.get('W_G'):
        G = np.array([[complex(*z) for z in row] for row in r['W_G']])
        G = 3 * G / np.trace(G).real
        state = 'W max-lambda_min point'
    else:
        G = None
        state = 'maximally entangled'
    cone0 = PC.Cone(C, None)
    exc0 = RE.word_excludable(C, cone0)
    crit = [w for w in range(nb) if not (exc0 >> w) & 1]
    outp = os.path.join(D, os.environ.get('SUBSET_OUT', 'subset_lb.json'))
    out = json.load(open(outp)) if os.path.exists(outp) else {}
    for size in sizes:
        for sd in seeds:
            rng = np.random.default_rng(sd)
            others = [w for w in range(nb) if w not in crit]
            if os.environ.get('SUBSET_MODE') == 'hard':
                # words with the fewest eligible generators (ties broken at random)
                cone = PC.Cone(C, G)
                ne = []
                for w in others:
                    ne.append((sum(1 for m in cone.masks if (m >> w) & 1), rng.random(), w))
                ne.sort()
                S = sorted(set(crit + [w for _, _, w in ne[:max(0, size - len(crit))]]))
            else:
                S = sorted(set(crit + [int(x) for x in rng.choice(others, size=max(0, size - len(crit)), replace=False)]))
            t = time.time()
            try:
                val, done, it = CS.cg_subset(al, G, S, node_limit=2_000_000)
            except RuntimeError as e:
                val, done, it = None, False, None
            rec = {'mode': os.environ.get('SUBSET_MODE', 'random'), 'state': state, 'subset_size': len(S), 'seed': sd, 'critical_words': len(crit), 'lp': val,
                   'complete': done, 'time': round(time.time() - t, 1), 'm': C.m, 'target': RE.target_for(C.m)}
            print(nm, rec, flush=True)
            out.setdefault(nm, []).append(rec)
            json.dump(out, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
