#!/usr/bin/env python3
"""Spot check of the Eisenstein Z6c (order-6 cyclic sixth-root phase copy) configurations,
which are listed in the track's queue files (cfg_eis.json, cfg_queue1.json, cfg_queue2.json)
but have NO result record anywhere (0 of 300/400).

Per configuration: (1) words not excludable at G = I/3 (track code, cone SDPs);
(2) if some are not excludable: W relaxation restricted to those words (wset.max_lmin);
(3) if all are excludable: Farley-bound column generation (cg_farley.run) for a few minutes.
Appends to p3_results.jsonl.  Numerical.
"""
import json
import os
import sys
import time
import warnings

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_farley as CF  # noqa: E402
import wset  # noqa: E402

warnings.filterwarnings('ignore')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p3_results.jsonl')


def main():
    import povm_check as PC
    names = sys.argv[1].split(',')
    minutes = float(sys.argv[2]) if len(sys.argv) > 2 else 3
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', 'cfg_queue1.json')))}
    done = set()
    if os.path.exists(OUT):
        done = {json.loads(l)['name'] for l in open(OUT)}
    for nm in names:
        if nm in done:
            continue
        t0 = time.time()
        al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
        C = FC.Config(al)
        nb = len(C.words)
        rec = {'name': nm, 'm': C.m, 'target': RE.target_for(C.m), 'words': nb}
        cone = PC.Cone(C, None)
        exc = RE.word_excludable(C, cone)
        bad = [w for w in range(nb) if not (exc >> w) & 1]
        rec['unexcludable_at_I'] = len(bad)
        if bad:
            wr = wset.max_lmin(al, words=[C.words[w] for w in bad[:60]])
            rec['W_relax'] = {k: wr.get(k) for k in ('status', 'tmax', 'eig')}
            rec['W_relax_words_used'] = min(60, len(bad))
        else:
            res = CF.run(al, None, node_budget=3000, max_iter=3000, minutes=minutes)
            cols = res.pop('int_cols', None)
            rec.update({k: v for k, v in res.items() if k != 'hist'})
            if cols is not None:
                k, sol = FC.milp_min_cover(cols, nb, time_limit=60)
                rec['int_upper'] = k
        rec['time'] = round(time.time() - t0, 1)
        print(json.dumps(rec), flush=True)
        with open(OUT, 'a') as f:
            f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main()
