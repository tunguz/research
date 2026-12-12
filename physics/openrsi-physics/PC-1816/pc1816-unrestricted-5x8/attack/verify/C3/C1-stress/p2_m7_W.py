#!/usr/bin/env python3
"""W (admissible marginal set) test for the two m=7 Fourier configurations that
have unexcludable words at G = I/3 (mubF6_s6:000|001|002|011|012|014 and
mubF6_s6:000|001|003|004|010|012).  The track's m7_batch.py stops at the
'unexcludable at I' verdict and never runs the W test for them.

Step 1: unexcludable words at I (cone SDPs, track code).
Step 2: wset.max_lmin restricted to those words (a relaxation: infeasible or
        tmax ~ 0  =>  W has no full-rank point => no perfect game at any state).
Step 3: if the relaxation leaves tmax > 0, add random words and re-solve; at the
        resulting G check every word's excludability (cone SDPs at that G).
Writes p2_results.json.  Numerical (Clarabel).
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
import wset  # noqa: E402

warnings.filterwarnings('ignore')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p2_results.json')


def main():
    import povm_check as PC
    names = sys.argv[1].split(',') if len(sys.argv) > 1 else ['mubF6_s6:000|001|002|011|012|014', 'mubF6_s6:000|001|003|004|010|012']
    cfgfile = sys.argv[2] if len(sys.argv) > 2 else os.path.join(FAM, 'data', 'cfg_queue1.json')
    cfgs = {c['name']: c for c in json.load(open(cfgfile))}
    out = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for nm in names:
        if nm in out and out[nm].get('done'):
            continue
        t0 = time.time()
        al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
        C = FC.Config(al)
        nb = len(C.words)
        cone = PC.Cone(C, None)
        exc = RE.word_excludable(C, cone)
        bad = [w for w in range(nb) if not (exc >> w) & 1]
        rec = {'m': C.m, 'words': nb, 'unexcludable_at_I': len(bad), 't_exc': round(time.time() - t0, 1)}
        print(nm, rec, flush=True)
        if bad:
            wr = wset.max_lmin(al, words=[C.words[w] for w in bad])
            rec['relax_bad'] = {k: wr.get(k) for k in ('status', 'tmax', 'eig', 'amp_ratio_s3_s1')}
            print(' relax(bad words)', rec['relax_bad'], flush=True)
            if wr.get('status') in ('optimal', 'optimal_inaccurate') and wr.get('tmax', 0) > 1e-6:
                rng = np.random.default_rng(0)
                others = [w for w in range(nb) if w not in bad]
                sub = bad + [int(x) for x in rng.choice(others, size=min(150, len(others)), replace=False)]
                wr2 = wset.max_lmin(al, words=[C.words[w] for w in sub])
                rec['relax_150'] = {k: wr2.get(k) for k in ('status', 'tmax', 'eig', 'amp_ratio_s3_s1')}
                print(' relax(bad+150)', rec['relax_150'], flush=True)
                if wr2.get('status') in ('optimal', 'optimal_inaccurate') and wr2.get('tmax', 0) > 1e-6:
                    G = np.array([[complex(*z) for z in row] for row in wr2['G']])
                    G = 3 * G / np.trace(G).real
                    rec['G_candidate'] = wr2['G']
                    coneG = PC.Cone(C, G)
                    excG = RE.word_excludable(C, coneG)
                    rec['unexcludable_at_G_candidate'] = nb - FC.popcount(excG)
                    print(' unexcludable at candidate G', rec['unexcludable_at_G_candidate'], flush=True)
        rec['time'] = round(time.time() - t0, 1)
        rec['done'] = True
        out[nm] = rec
        json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
