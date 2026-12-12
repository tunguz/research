#!/usr/bin/env python3
"""C5 stress test, step 6: dual certificates for EVERY 'infeasible' verdict
used while computing the lowest early-stopped bounds.

The track's Farley bound is valid only if W (maximum mu-weight of a
POVM-excludable word set) is exact, i.e. only if no generator set E declared
infeasible actually has I in its cone.  For each such E (verdict False under
the generous cone of robust_cone.py, rank test passed) find Hermitian H with
  l* H l >= 0 for every eligible special line l,
  U_p* H U_p >= 0 for every eligible plane a_p-perp,
  tr H = -1.
Let eps = largest constraint violation of the returned H (lines have unit
norm, plane bases are orthonormal).  Then H + eps*I satisfies all
constraints exactly and has trace -1 + 3 eps < 0 whenever eps < 1/3, which
proves I is not in the cone (up to floating-point evaluation of the forms,
~1e-14).  Rank-deficient sets are certified by their 3rd singular value.
Usage: certify_infeasible.py lib idx(comma) [mode fast|cg]"""
import json
import os
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import robust_cone as RC  # noqa: E402


def certificate(cone, E):
    """Moreau dual of the distance problem: maximize -tr H over H in the dual
    cone with ||H||_F <= 1 (optimum = dist(I, cone)).  Returns (margin, eps,
    -trH) with eps = largest violation of the dual-cone constraints by the
    returned H and margin = -tr H - 3 eps; margin > 0 certifies that I is not
    in the cone (H + eps I is an exact dual-cone element with negative trace)."""
    import cvxpy as cp
    idx = [g for g in range(len(cone.masks)) if (E >> g) & 1]
    Ls = [g for g in idx if g < cone.nl]
    Ps = [g - cone.nl for g in idx if g >= cone.nl]
    H = cp.Variable((3, 3), hermitian=True)
    cons = [cp.norm(H, 'fro') <= 1]
    for g in Ls:
        l = cone.lines[g]
        cons.append(cp.real(l.conj() @ H @ l) >= 0)
    for p in Ps:
        U = cone.planes[p]
        cons.append(U.conj().T @ H @ U >> 0)
    prob = cp.Problem(cp.Maximize(-cp.real(cp.trace(H))), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        try:
            prob.solve(solver=cp.SCS, eps=1e-10, max_iters=200000)
        except Exception:
            return None, None, None
    if H.value is None:
        return None, None, None
    Hv = (H.value + H.value.conj().T) / 2
    eps = 0.0
    for g in Ls:
        l = cone.lines[g]
        eps = max(eps, -float(np.real(l.conj() @ Hv @ l)))
    for p in Ps:
        U = cone.planes[p]
        eps = max(eps, -float(np.linalg.eigvalsh(U.conj().T @ Hv @ U).min()))
    eps = max(eps, 0.0)
    mtr = -float(np.real(np.trace(Hv)))
    return mtr - 3 * eps, eps, mtr


if __name__ == '__main__':
    lib = sys.argv[1]
    idx = tuple(int(t) for t in sys.argv[2].split(','))
    mode = sys.argv[3] if len(sys.argv) > 3 else 'fast'
    RC.install()
    if '--orig' in sys.argv:
        RC.MODE = 'orig'
    RC.INSTANCES.clear()
    t0 = time.time()
    SURV = RC.SURV
    sys.path.insert(0, SURV)
    if mode == 'fast':
        import fast_lb
        r = fast_lb.job((lib, idx, (150, 250, 400), 7.0, 400))
        lb = r.get('lb')
    else:
        import cg_batch
        r = cg_batch.job((lib, idx, 400_000, 400, 7.0, False))
        lb = r.get('lb')
    t1 = time.time()
    n_inf = n_rank = n_cert = 0
    worst = None
    uncert = []
    max_sv3 = 0.0
    min_d = None
    smallest = []
    for cone in RC.INSTANCES:
        for E, (s0, dist, v) in cone.log.items():
            ok0 = s0 in ('optimal', 'optimal_inaccurate')
            if ok0 or s0 == 'empty':
                continue
            if s0 == 'rank<3':
                n_rank += 1
                max_sv3 = max(max_sv3, dist)
                continue
            n_inf += 1
            min_d = dist if min_d is None else min(min_d, dist)
            margin, eps, mtr = certificate(cone, E)
            if margin is None or margin <= 0:
                uncert.append((hex(E), s0, dist, margin, eps, mtr, 'verdict_used=%s' % v))
            else:
                n_cert += 1
                worst = margin if worst is None else min(worst, margin)
            smallest.append((dist, margin, eps, s0, v))
    smallest.sort(key=lambda t: t[0])
    rec = {'lib': lib, 'idx': list(idx), 'mode': mode, 'lb_rerun': lb, 'infeasible_verdicts': n_inf,
           'certified': n_cert, 'uncertified': len(uncert), 'uncertified_examples': uncert[:10],
           'smallest_certified_margin': worst, 'five_smallest_distance_sets (dist, margin, eps, status, verdict_used)': smallest[:5],
           'cone_mode': RC.MODE, 'rank_deficient_verdicts': n_rank,
           'largest_3rd_singular_value_among_rank_deficient': max_sv3, 'min_distance_among_infeasible': min_d,
           'time_job': t1 - t0, 'time_cert': time.time() - t1}
    print(json.dumps(rec), flush=True)
    with open(os.path.join(HERE, 'certificates.jsonl'), 'a') as f:
        f.write(json.dumps(rec) + '\n')
