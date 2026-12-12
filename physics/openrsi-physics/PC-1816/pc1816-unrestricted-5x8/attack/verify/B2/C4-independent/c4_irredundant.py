#!/usr/bin/env python3
"""C4 independent check, step 2: irredundancy of the 20-core subset, with exact SAT witnesses.

For every core k of the 20, the formula base + images(20 \\ {k}) is solved from scratch with a
solver that track B2 did not use for this step (default glucose4; track used cadical195 with
activation literals).  The returned model is verified clause-by-clause against EVERY clause of
the reduced formula (vectorised exact check), which is an exact certificate of satisfiability.
As a consistency check the model must falsify at least one image clause of core k (otherwise
the full 20-core formula would be satisfiable).  Witness edge sets are written to
irredundancy.json.  Uses c4_build.py's pickle (base clauses from graph_sat+symbreak, images
computed independently).

usage: c4_irredundant.py [SOLVER]
"""
import json
import os
import pickle
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SUB = [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24]


def main():
    solver_name = sys.argv[1] if len(sys.argv) > 1 else 'glucose4'
    from pysat.solvers import Solver
    D = pickle.load(open(os.path.join(HERE, 'base_and_images.pkl'), 'rb'))
    base, imgs, nv = D['base'], D['img_clauses'], D['nv']
    evar = D['evar']
    inv_e = {v: k for k, v in evar.items()}
    # padded literal matrix for exact vectorised checking
    allc = [(c, -1) for c in base] + [(c, k) for k in SUB for c in imgs[k]]
    L = max(len(c) for c, _ in allc)
    M = np.zeros((len(allc), L), dtype=np.int64)
    grp = np.array([g for _, g in allc], dtype=np.int64)
    for r, (c, _) in enumerate(allc):
        M[r, :len(c)] = c
    nz = M != 0
    var = np.abs(M)
    pos = M > 0
    out = {'solver': solver_name, 'n_clauses_full': len(allc), 'per_core': []}
    t_all = time.time()
    for k in SUB:
        t0 = time.time()
        cls = list(base)
        for j in SUB:
            if j != k:
                cls += imgs[j]
        with Solver(name=solver_name, bootstrap_with=cls) as s:
            ok = s.solve()
            model = s.get_model() if ok else None
        rec = {'core': k, 'reduced_clauses': len(cls), 'solver_result': 'SAT' if ok else 'UNSAT'}
        if ok:
            truth = np.zeros(nv + 1, dtype=bool)
            for l in model:
                if abs(l) <= nv:
                    truth[abs(l)] = l > 0
            lit_true = nz & (truth[var] == pos)
            sat = lit_true.any(axis=1)
            keep = grp != k
            rec['model_satisfies_all_reduced_clauses'] = bool(sat[keep].all())
            rec['n_reduced_clauses_checked'] = int(keep.sum())
            viol = np.where(~sat & (grp == k))[0]
            rec['violated_images_of_dropped_core'] = int(len(viol))
            rec['violated_clauses_other_groups'] = int((~sat & keep).sum())
            true_edges = sorted(inv_e[v] for v in range(1, nv + 1) if truth[v] and v in inv_e)
            rec['n_true_edge_vars'] = len(true_edges)
            rec['true_edges'] = true_edges
            rec['true_vars'] = [int(v) for v in np.nonzero(truth)[0] if v > 0]
            if len(viol):
                rec['example_violated_image'] = sorted(inv_e[-l] for l in allc[viol[0]][0])
        rec['seconds'] = round(time.time() - t0, 1)
        out['per_core'].append(rec)
        print(json.dumps({x: y for x, y in rec.items() if x not in ('true_edges', 'example_violated_image', 'true_vars')}), flush=True)
        with open(os.path.join(HERE, f'irredundancy_{solver_name}.json'), 'w') as f:
            json.dump(out, f, indent=1)
    out['all_sat_and_verified'] = all(r['solver_result'] == 'SAT' and r['model_satisfies_all_reduced_clauses']
                                      and r['violated_images_of_dropped_core'] >= 1 for r in out['per_core'])
    out['seconds'] = round(time.time() - t_all, 1)
    with open(os.path.join(HERE, f'irredundancy_{solver_name}.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print('ALL_SAT_AND_VERIFIED', out['all_sat_and_verified'], out['seconds'], flush=True)


if __name__ == '__main__':
    main()
