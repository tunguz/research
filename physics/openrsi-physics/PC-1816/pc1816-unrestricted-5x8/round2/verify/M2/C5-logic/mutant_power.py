#!/usr/bin/env python3
"""Power test for the encoding cross-checks of claim C5: plant a bug in cmodel.build (in memory only,
the track's files are not touched) and run either the track's enc_test.py or exhaustive_enc.py
against it.  A good cross-check must flag every planted bug.
Bugs:
  B1  served[u] via a coincident vertex v no longer needs a group at v (drop clauses z -> gd[v])  [unsound]
  B2  served[u] unconstrained (drop all 'D' clauses)                                             [unsound]
  B3  no serving along coincidences (drop the z literals from served -> gd[u] v z...)             [incomplete]
  B4  same-setting credit s(q,n) unconstrained (drop the clause -s v witnesses)                  [unsound]
  B5  same-setting credit dropped from the disjoint-T3 exclusion (s literal removed from dw clauses) [incomplete]
  B6  disjoint-T3 exclusion path removed (dw literals removed from every word clause)              [incomplete]
usage: mutant_power.py --bug B1 --which enc_test|exhaustive [args for that script...]
"""
import os
import sys

COINC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, COINC)
import cmodel as M  # noqa: E402

args = sys.argv[1:]
bug = args[args.index('--bug') + 1]
which = args[args.index('--which') + 1]
rest = [a for i, a in enumerate(args) if a not in ('--bug', '--which') and (i == 0 or args[i - 1] not in ('--bug', '--which'))]
_orig = M.build


def build(*a, **k):
    clauses, pool, info = _orig(*a, **k)
    tags = info['tags']
    keep_c, keep_t = [], []
    gd_ids = {pool.obj2id[key] for key in pool.obj2id if isinstance(key, tuple) and key and key[0] == 'gd'}
    zz_ids = {pool.obj2id[key] for key in pool.obj2id if isinstance(key, tuple) and key and key[0] == 'zz'}
    s_ids = {pool.obj2id[key] for key in pool.obj2id if isinstance(key, tuple) and key and key[0] == 's'}
    dw_ids = {pool.obj2id[key] for key in pool.obj2id if isinstance(key, tuple) and key and key[0] == 'dw'}
    for cl, t in zip(clauses, tags):
        if bug == 'B1' and t == 'D' and len(cl) == 2 and -cl[0] in zz_ids and cl[1] in gd_ids:
            continue
        if bug == 'B2' and t == 'D':
            continue
        if bug == 'B3' and t == 'D' and any(l in zz_ids for l in cl):
            cl = [l for l in cl if l not in zz_ids]
        if bug == 'B4' and t == 'S' and len(cl) > 2 and -cl[0] in s_ids:
            continue
        if bug == 'B5' and t == 'W' and cl and -cl[0] in dw_ids:
            cl = [l for l in cl if l not in s_ids]
        if bug == 'B6' and t == 'W' and any(l in dw_ids for l in cl):
            cl = [l for l in cl if l not in dw_ids]
        keep_c.append(cl)
        keep_t.append(t)
    info['tags'] = keep_t
    return keep_c, pool, info


M.build = build
if which == 'enc_test':
    sys.path.insert(0, COINC)
    import enc_test
    sys.argv = ['enc_test.py'] + rest
    enc_test.main()
else:
    sys.path.insert(0, HERE)
    import exhaustive_enc
    sys.argv = ['exhaustive_enc.py'] + rest
    exhaustive_enc.main()
