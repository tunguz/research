#!/usr/bin/env python3
"""Numerical probe: are the non-coincidence premises of single-N certificates genuinely needed?
For a certified core with exactly one N literal {a,b}, force the Alice rays u_a, u_b to coincide and
look for a realization of ALL the core's edges (u^* G u' = 0) at a positive definite G whose
eigenvalue ratio is bounded below (floor built into the parametrization).  A realization means no
certificate without that literal can exist, i.e. the positive c-literal in the clause is necessary.
Method: scipy least_squares (TRF) from random starts on the unsteered parametrization
(Alice bases = Q factors of complex matrices, G = U diag(g) U^*, g_i = floor + exp(t_i), Tr G = 1).
usage: realize_flip.py OUT.json N_SAMPLE SEED [STARTS]"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check as IC  # noqa: E402

FLOOR = 0.01


def unpack(z, P):
    bases = []
    o = 0
    for x in range(P):
        M = (z[o:o + 9] + 1j * z[o + 9:o + 18]).reshape(3, 3)
        o += 18
        Q, R = np.linalg.qr(M)
        bases.append(Q)
    M = (z[o:o + 9] + 1j * z[o + 9:o + 18]).reshape(3, 3)
    o += 18
    U, _ = np.linalg.qr(M)
    g = FLOOR + np.exp(np.clip(z[o:o + 3], -30, 5))
    g = g / g.sum()
    G = U @ np.diag(g) @ U.conj().T
    return bases, G, g


def residuals(z, P, E, pair):
    bases, G, g = unpack(z, P)
    out = []
    for (a, b) in E:
        ua, ub = bases[a[0]][:, a[1]], bases[b[0]][:, b[1]]
        v = ua.conj() @ G @ ub
        out += [v.real, v.imag]
    a, b = pair
    ua, ub = bases[a[0]][:, a[1]], bases[b[0]][:, b[1]]
    r = ub - ua * (ua.conj() @ ub)
    out += list(r.real) + list(r.imag)
    return np.array(out)


def try_core(E, pair, rng, starts, tcap=45.0):
    P = 5
    best = None
    t0 = time.time()
    for s in range(starts):
        if s > 0 and time.time() - t0 > tcap:
            break
        z0 = rng.normal(size=18 * P + 18 + 3)
        try:
            sol = least_squares(residuals, z0, args=(P, E, pair), method='trf', xtol=1e-15, ftol=1e-15,
                                gtol=1e-15, max_nfev=400)
        except Exception:
            continue
        f = float(np.sum(sol.fun ** 2))
        if best is None or f < best[0]:
            best = (f, sol.x)
        if f < 1e-26:
            break
    f, z = best
    bases, G, g = unpack(z, P)
    ev = np.linalg.eigvalsh(G)
    return {'res2': f, 'eig_ratio': float(ev[0] / ev[-1]), 'starts_used': s + 1, 'sec': round(time.time() - t0, 1)}


def main():
    out, n, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    starts = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    rng = np.random.default_rng(seed)
    rows = IC.load_cores()
    byk = {f'{t}:{k}': E for t, k, E in rows}
    ck = json.load(open(os.path.join(HERE, 'indep_check_results.json')))['cert_keys']
    singles = sorted(k for k, v in ck.items() if len(v[1]) == 1)
    pick = [singles[i] for i in rng.choice(len(singles), min(n, len(singles)), replace=False)]
    res = {'n_single_N_cores': len(singles), 'sample': len(pick), 'starts': starts, 'floor': FLOOR, 'cores': {}}
    t0 = time.time()
    for key in pick:
        E = [tuple(sorted(e)) for e in byk[key]]
        pr = ck[key][1][0]
        pair = (tuple(pr[0]), tuple(pr[1]))
        r = try_core(E, pair, rng, starts)
        r['realized'] = r['res2'] < 1e-22
        res['cores'][key] = r
        print(key, r, flush=True)
        json.dump(res, open(out, 'w'), indent=1)
    res['summary'] = {'realized': sum(v['realized'] for v in res['cores'].values()),
                      'tested': len(res['cores']), 'min_res2_unrealized': min([v['res2'] for v in res['cores'].values() if not v['realized']] or [None]),
                      'seconds': round(time.time() - t0, 1)}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps(res['summary']), flush=True)


if __name__ == '__main__':
    main()
