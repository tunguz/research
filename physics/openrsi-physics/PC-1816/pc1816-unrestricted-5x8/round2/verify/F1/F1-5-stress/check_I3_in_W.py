#!/usr/bin/env python3
"""Check I/3 in W: every word w has I/3 in K(w) = sum_{a in w} PSD(a^perp).
The 72-element group fixes I/3, so one word per orbit suffices.  Also a
positive control: G = diag(0.3,0.3,0.4) (claimed boundary point of W) and a
negative control G = diag(0.2,0.2,0.6) (should fail for some word)."""
import json
import os
import sys

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep_wtest import build  # noqa: E402


def main():
    S, rays, words, slot, sidx, gens, perp_basis = build()
    sym = S.symmetries()
    NWb = len(words)
    seen = np.zeros(NWb, dtype=bool)
    reps = []
    for w in range(NWb):
        if seen[w]:
            continue
        reps.append(w)
        for s in sym:
            seen[s['word_perm'][w]] = True
    res = {'n_word_orbits': len(reps)}
    for name, G in (('I3', np.eye(3) / 3), ('d334', np.diag([0.3, 0.3, 0.4])), ('d226', np.diag([0.2, 0.2, 0.6]))):
        # stabiliser check: only use orbit reduction when G is fixed by the group
        fixed = all(np.allclose(S.act_G(s, G), G) for s in sym)
        todo = reps if fixed else list(range(NWb))
        worst = 0.0
        bad = 0
        for w in todo:
            acc = 0
            cons = []
            for x, o in enumerate(words[w]):
                Y = cp.Variable((2, 2), hermitian=True)
                cons.append(Y >> 0)
                U = perp_basis(rays[sidx[(x, o)]])
                acc = acc + U @ Y @ U.conj().T
            pr = cp.Problem(cp.Minimize(cp.norm(acc - G, 'fro')), cons)
            pr.solve(solver='CLARABEL')
            worst = max(worst, pr.value)
            bad += pr.value > 1e-6
            if not fixed and bad > 0 and name == 'd226':
                break
        res[name] = {'group_fixed': fixed, 'n_checked': len(todo), 'max_dist': worst, 'n_dist_gt_1e-6': int(bad)}
        print(name, res[name], flush=True)
    json.dump(res, open(os.path.join(HERE, 'check_I3_in_W.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
