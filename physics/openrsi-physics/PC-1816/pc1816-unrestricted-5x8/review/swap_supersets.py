#!/usr/bin/env python3
"""Fixed projective party = Cabello's nine bases plus EXTRA more bases of the E57 library; free party = arbitrary
POVMs at G = I.  For each configuration: projective integer cover, fractional POVM cover (column generation) and,
when that is an integer <= 4, the complementary-slackness test for a cover of that size (slack.py).
Usage: swap_supersets.py EXTRA PROCS        EXTRA = 1 (13 configurations, 59,049 words each) or 2 (78; 177,147 words)
Output: results/swap_supersets_extra<EXTRA>.jsonl.   For EXTRA = 2 prefer swap11_classes.py (one per symmetry class).
Field 'exact_covers_of_support' = number of splits of the dual support into tight sets (0 means no cover).
NUMERICAL."""
import common
import itertools
import json
import multiprocessing as mp
import os
import sys
import time


def analyze(idx):
    import core
    import povm_check
    import slack
    from cover import cover_within, maximal_masks
    from evaluator import Config
    t0 = time.time()
    alice = core.alice_from('e57', idx)
    C = Config(alice)
    nb = len(C.words)
    rec = {'idx': list(idx), 'words': nb}
    pm = maximal_masks(list(C.candidate_masks(include_free=False)))
    rec['proj_cols'] = len(pm)
    for k in (3, 4, 5):
        if cover_within(pm, C.ALL, k) is not None:
            rec['proj_integer_cover'] = k
            break
    try:
        tstar, conv, cols = povm_check.column_generation(alice, verbose=False, max_iter=80, node_limit=400000, return_cols=True)
    except Exception as e:
        rec['cg_error'] = repr(e)[:200]
        rec['sec'] = round(time.time() - t0, 1)
        return rec
    rec.update({'lp': float(tstar), 'converged': bool(conv), 'ncols': len(cols)})
    K = int(round(tstar))
    if conv and tstar <= 4 + 1e-6 and abs(tstar - K) < 1e-6:
        _, mu = povm_check.lp_dual(cols, nb)
        supp = slack.dual_support(mu)
        tight, _top = slack.tight_sets(povm_check.Cone(C), mu, supp)
        rec.update({'supp': len(supp), 'tight_sets': len(tight), 'exact_covers_of_support': len(slack.splits(supp, tight, K))})
    rec['sec'] = round(time.time() - t0, 1)
    return rec


def run(jobs, procs, outname):
    with open(os.path.join(common.RES, outname), 'w') as out, mp.Pool(procs) as pool:
        for r in pool.imap_unordered(analyze, jobs):
            out.write(json.dumps(r) + '\n')
            out.flush()
            print(r, flush=True)


if __name__ == '__main__':
    extra, procs = int(sys.argv[1]), int(sys.argv[2])
    common.check_nine()
    others = [common.STD] + common.FOURIER
    run([tuple(common.NINE + list(c)) for c in itertools.combinations(others, extra)], procs, 'swap_supersets_extra%d.jsonl' % extra)
