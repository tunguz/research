#!/usr/bin/env python3
"""Fractional POVM cover of a word subset (families' cg_subset.cg_subset,
imported) at G = I for one configuration: a valid lower bound on the number
of Bob POVM settings when pricing completes.  Subsets: 'hard' words (fewest
eligible generators) and random words.  Output to this folder.  Numerical.
Usage: subset_one.py CFGFILE NAME size mode seed"""
import sys, os, json, time
sys.dont_write_bytecode = True
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
import warnings; warnings.filterwarnings('ignore')
import numpy as np
import fam_common as FC
import run_eval as RE
import cg_subset as CSUB
HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    import povm_check as PC
    cfgfile, nm, size, mode, sd = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
    cfgs = {c['name']: c for c in json.load(open(os.path.join(FAM, 'data', cfgfile)))}
    al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
    C = FC.Config(al); nb = len(C.words)
    cone = PC.Cone(C, None)
    rng = np.random.default_rng(sd)
    if mode == 'hard':
        ne = sorted((sum(1 for m in cone.masks if (m >> w) & 1), rng.random(), w) for w in range(nb))
        S = sorted(w for _, _, w in ne[:size])
    else:
        S = sorted(int(x) for x in rng.choice(nb, size=size, replace=False))
    t = time.time()
    try:
        val, done, it = CSUB.cg_subset(al, None, S, node_limit=2_000_000)
    except RuntimeError as e:
        val, done, it = None, False, repr(e)
    rec = {'name': nm, 'mode': mode, 'seed': sd, 'subset_size': len(S), 'lp': val, 'complete': done, 'iters': it,
           'time': round(time.time() - t, 1), 'm': C.m, 'target': RE.target_for(C.m)}
    with open(os.path.join(HERE, 'data', 'subset_lb_audit.jsonl'), 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
