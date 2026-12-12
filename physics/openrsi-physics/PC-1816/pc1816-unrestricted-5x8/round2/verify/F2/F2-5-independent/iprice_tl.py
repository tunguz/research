"""Independent complete pricing: U = max mu(T) over word sets T (within supp mu) that are
excludable by ONE Bob setting at SOME G of the region (ball ||3G-I||_F <= r, optionally
intersected with the cut polytope W').  Branch and bound over words (desc weight), with
pairwise-compatibility bound; oracle = igeom.RegionOracle (cvxpy, own formulation).
Farley bound = sum(mu) / max(1, U).

usage: iprice_tl.py MUFILE RADIUS CUTS|none OUTJSON TOL TIMELIMIT_S   (time-limited variant;
if the limit is hit, 'complete' is False and U is only a lower bound on the true max weight)
"""
import json
import sys
import time

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-independent')
from igeom import Geo, RegionOracle, load_cuts  # noqa: E402


def relevant(cuts, r):
    out = []
    for H in cuts:
        H0 = H - np.trace(H).real / 3 * np.eye(3)
        n0 = np.linalg.norm(H0)
        if n0 < 1e-12 or np.trace(H).real / n0 <= r + 1e-9:
            out.append(H)
    return out


def main():
    muf, rad, cutsf, outf = sys.argv[1:5]
    tol = float(sys.argv[5]) if len(sys.argv) > 5 else 1e-7
    tlim = float(sys.argv[6]) if len(sys.argv) > 6 else 1e9
    stopped = [False]
    r = float(rad)
    mu = {int(k): float(v) for k, v in json.load(open(muf))['mu'].items()}
    geo = Geo()
    cuts = [] if cutsf == 'none' else relevant(load_cuts(cutsf), r)
    orc = RegionOracle(geo, cuts=cuts, mode='ball', r=r, tol=tol)
    ws = sorted(mu, key=lambda w: -mu[w])
    mw = [mu[w] for w in ws]
    n = len(ws)
    el = [geo.elig[w] for w in ws]
    t0 = time.time()
    single = [orc.feasible(el[i]) for i in range(n)]
    pair = np.zeros((n, n), dtype=bool)
    for i in range(n):
        pair[i, i] = single[i]
        for j in range(i + 1, n):
            if single[i] and single[j]:
                pair[i, j] = pair[j, i] = orc.feasible(el[i] & el[j])
    tp = time.time() - t0
    best = [0.0, []]
    nodes = [0]
    nan_count = [0]

    def rec(i, E, T, wt, cand):
        nodes[0] += 1
        if stopped[0] or time.time() - t0 > tlim:
            stopped[0] = True
            return
        if wt > best[0] + 1e-12:
            best[0], best[1] = wt, list(T)
        cand = [j for j in cand if j >= i]
        if not cand:
            return
        if wt + sum(mw[j] for j in cand) <= best[0] + 1e-9:
            return
        j = cand[0]
        rest = cand[1:]
        E2 = E & el[j]
        if E2 == E:
            rec(j + 1, E, T + [j], wt + mw[j], [k for k in rest if pair[j, k]])
            return
        v = orc.value(E2)
        if np.isnan(v):
            nan_count[0] += 1
        if orc.feasible(E2):
            rec(j + 1, E2, T + [j], wt + mw[j], [k for k in rest if pair[j, k]])
        rec(j + 1, E, T, wt, rest)

    full = (1 << geo.ng) - 1
    rec(0, full, [], 0.0, [i for i in range(n) if single[i]])
    U = best[0]
    Tbest = [ws[i] for i in best[1]]
    Eb = full
    for w in Tbest:
        Eb &= geo.elig[w]
    res = {'mu_file': muf, 'radius': r, 'cuts_file': cutsf, 'cuts_used': len(cuts), 'tol': tol,
           'mu_sum': sum(mw), 'n_support': n, 'U_max_weight': U, 'farley': sum(mw) / max(1.0, U),
           'argmax_words': sorted(Tbest), 'argmax_dist': orc.value(Eb), 'nodes': nodes[0],
           'oracle_calls': orc.calls, 'nan_results': nan_count[0],
           'n_single_infeasible': int(n - sum(single)), 'pair_time': round(tp, 1),
           'time': round(time.time() - t0, 1), 'complete': not stopped[0], 'time_limit_s': tlim}
    # margins: distances of all evaluated sets close to the threshold (robustness)
    close = sorted([(abs(v - r), v) for v in orc.cache.values() if np.isfinite(v)])[:5]
    res['closest_to_threshold'] = [c[1] for c in close]
    json.dump(res, open(outf, 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
