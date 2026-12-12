#!/usr/bin/env python3
"""C7 stress test: positive controls for the bound pipeline (track's sub_cg
logic, instrumented copy in robust_recheck.py).
 (a) Cabello's 5 Alice bases (E57 bases 0,10,13,18,21), all 243 words: Bob's
     9 Cabello bases cover, so every valid bound must be <= 9.  Run the
     pipeline with stop threshold 9 (it may stop only if the bound EXCEEDS 9,
     which would be a failure) and report the best bound; also the robust W.
 (b) The stored 7-subset [0,1,2,10,13,18,21] (contains Cabello, stored lb 9.0;
     truth <= 9): replay with threshold 9 on the same Random(7) subsets plus
     two extra random subsets; every bound must be <= 9.
 (c) Exact explicit projective min cover (MILP) for (a): must be 9.
Output results/positive_control.json"""
import json, os, random, sys, time, warnings
warnings.filterwarnings('ignore')
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import robust_recheck as RR
from common import alice_from, Config, PC, maximal_masks
from cover import milp_min_cover


def run(idx, Us, thr, tl):
    C = Config(alice_from('e57', idx))
    nb = len(C.words)
    cone = PC.Cone(C, None)
    rows = []
    for U in Us:
        if U is None:
            U = list(range(nb))
        t = time.time()
        lb, mu, tstar, W = RR.sub_cg_instr(C, cone, U, nb, node_limit=500_000, max_iter=300, tl=tl, stop_lb=thr)
        row = {'usize': len(U), 'best_lb': lb, 'exceeds_truth': lb > thr + 1e-6, 'time': time.time() - t}
        if mu is not None:
            mu = np.maximum(mu, 0)
            from cgx import max_weight_feasible_partial
            rc = RR.make_robust_cone(C)
            f, Wr, nodes, comp = max_weight_feasible_partial(C, mu, rc, 1.0, 2_000_000)
            row.update({'sum_mu': float(mu.sum()), 'W_track': W, 'W_robust': Wr, 'complete': comp,
                        'robust_lb': float(mu.sum()) / max(1.0, Wr) if comp else None, 'stats': dict(rc.stats)})
        rows.append(row)
        print(idx, json.dumps(row, default=RR._js), flush=True)
    return C, rows


def main():
    out = {}
    C, rows = run((0, 10, 13, 18, 21), [None], 9.0, 200)
    k, _ = milp_min_cover(list(C.candidate_masks(include_free=False)), len(C.words))
    out['cabello5'] = {'rows': rows, 'explicit_projective_min_cover': k,
                       'lp_explicit': PC.lp_dual(maximal_masks(list(C.candidate_masks(include_free=False))), len(C.words))[0]}
    print('cabello5 explicit projective min cover', k, flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'positive_control.json'), 'w'), indent=1, default=RR._js)
    rng = random.Random(7)
    nb = 3 ** 7
    Us = []
    for us in (250, 400, 700):
        Us.append(sorted(rng.sample(range(nb), us)))
    rng2 = random.Random(2026)
    Us.append(sorted(rng2.sample(range(nb), 400)))
    C, rows = run((0, 1, 2, 10, 13, 18, 21), Us, 9.0, 90)
    out['cab7'] = {'rows': rows}
    json.dump(out, open(os.path.join(HERE, 'results', 'positive_control.json'), 'w'), indent=1, default=RR._js)
    print('done', flush=True)


if __name__ == '__main__':
    main()
