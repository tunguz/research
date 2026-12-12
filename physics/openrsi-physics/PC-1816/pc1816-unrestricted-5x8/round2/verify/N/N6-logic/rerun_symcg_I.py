# VERIFIER COPY of anystate/symcg_I.py (outputs redirected to this folder; saves best mu)
#!/usr/bin/env python3
"""(generic copy of unresolved_cg2.py taking the orbit as argv[3]; output results/symcg_I_<idx>.json)
Fractional POVM cover at G = I for the E57 six-basis orbit
[10,11,12,14,16,19] (round one: no lower bound obtained).  Track N found
numerically that W = {I/3} for this orbit, so a bound > 7 at I would exclude
6x7 for it at EVERY state.

Symmetrised column generation (monomial symmetries of the configuration,
search via attack/povm/families/cg_sym.symmetry_word_perms), Clarabel cone
tests (fastcg.FastCone), best-first pricing with a wall-clock deadline;
the Farley bound sum(mu)/max(1,U) of every round is a valid lower bound.
NUMERICAL.  Usage: unresolved_cg.py [total_seconds] [price_seconds]
Output: results/unresolved_cg2.json, logs/unresolved_cg2.log
(v2: interior-point duals, up to 40 improving columns per round, all symmetric images)
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ANY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
sys.path.insert(0, ANY)

import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
from cover import maximal_masks, popcount  # noqa: E402
from cg_sym import symmetry_word_perms, apply_perm  # noqa: E402


def main():
    total = float(sys.argv[1]) if len(sys.argv) > 1 else 2400
    price_s = float(sys.argv[2]) if len(sys.argv) > 2 else 120
    lib = 'e57'
    idx = [int(t) for t in sys.argv[3].split(',')] if len(sys.argv) > 3 else [10, 11, 12, 14, 16, 19]
    tagx = '-'.join(map(str, idx))
    C = PC.Config(core.alice_from(lib, idx))
    nb = len(C.words)
    t0 = time.time()
    perms = FG.symmetry_perms(C, nroots=12)
    log = open(os.path.join(HERE, 'rerun_symcg_I_%s.log' % tagx), 'w')
    print('symmetries', len(perms), '%.1fs' % (time.time() - t0), file=log, flush=True)
    cone = FG.FastCone(C, G=np.eye(3))
    cols = maximal_masks([1 << i for i in range(nb)])
    best_lb = 0.0
    hist = []
    outp = os.path.join(HERE, 'rerun_symcg_I_%s.json' % tagx)
    it = 0
    while time.time() - t0 < total:
        val, mu = FG.lp_dual_ipm(cols, nb)
        dl = min(time.time() + price_s, t0 + total)
        coll = []
        best, bestT, U, nodes, exact = FG.price_deadline(C, mu, cone, 10 ** 9, deadline=dl, collect=coll)
        lb = float(mu.sum() / max(1.0, U))
        if lb > best_lb:
            np.save(os.path.join(HERE, 'rerun_symcg_I_%s_bestmu.npy' % tagx), mu)
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'lp': float(val), 'best': float(best), 'U': float(U), 'exact': bool(exact), 'lb': lb,
               'best_lb': best_lb, 'nodes': nodes, 'nsolve': cone.nsolve, 'ncols': len(cols),
               't': round(time.time() - t0, 1)}
        hist.append(rec)
        print(json.dumps(rec), file=log, flush=True)
        json.dump({'lib': lib, 'idx': idx, 'best_farley_lb': best_lb, 'complete': False, 'hist': hist,
                   'symmetries': len(perms), 'label': 'numerical'}, open(outp, 'w'), indent=1)
        if exact and best <= 1 + 1e-7:
            json.dump({'lib': lib, 'idx': idx, 'best_farley_lb': max(best_lb, float(val)), 'complete': True, 'lp': float(val),
                       'hist': hist, 'symmetries': len(perms), 'label': 'numerical',
                       'final_mu': [float(x) for x in mu], 'final_columns_hex': [hex(c) for c in cols],
                       'words': [list(w) for w in C.words]}, open(outp, 'w'), indent=1)
            break
        if bestT is None or best <= 1 + 1e-7:
            # inexact pricing found no improving column: retry with more time
            price_s *= 2
            it += 1
            continue
        newc = [FG.closure(cone, nb, bestT[1])]
        seen = set(newc)
        for wt, E in sorted(coll, key=lambda t: -t[0]):
            c = FG.closure(cone, nb, E)
            if c not in seen:
                seen.add(c)
                newc.append(c)
            if len(newc) >= 40:
                break
        cols = maximal_masks(cols + [apply_perm(c, wp) for c in newc for wp in perms])
        it += 1
    print('done best_lb', best_lb, file=log, flush=True)


if __name__ == '__main__':
    main()
