#!/usr/bin/env python3
"""Independent recount of claim C5 (track A3) from the raw state file, with own code.

1. Recomputes min/median/max of 'residual2' over the numerical cores, the active-set
   histogram, and the exponent histogram e = log(f/2)/log(1/26).
2. Re-evaluates every stored z_best with an independent implementation of the
   objective (free complex vectors, orthonormality + G-adjacency residuals, closed-mode
   bilinear region map written from the formulas in the region_real docstring),
   and recomputes the state and active set from z_best.
3. Evaluates the exact-unitary objective at the polar-orthonormalized z_best
   (sum over core edges of |phi^* G phi|^2 with exactly unitary settings).

Usage: python -B recount.py STATE.json OUT.json
"""
import json
import math
import statistics
import sys
from collections import Counter

import numpy as np

M = 13                 # |X| + |Y| for 5x8
EDGE_TOL = 1e-6


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def region_closed(t, m=M):
    h = 1.0 / (2 * m)
    P00, P10, P11, P01 = (np.array([.5, .5]), np.array([1 - h, h]), np.array([1., h]), np.array([1., 1.]))
    u, v = math.sin(t[0]) ** 2, math.sin(t[1]) ** 2
    s = (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01
    return float(s[0]), float(s[1])


def active(s2, s3, m=M):
    out = []
    if s2 + s3 - 1 < EDGE_TOL:
        out.append('triangle')
    if s3 - 1 / (2 * m) < EDGE_TOL:
        out.append('2m')
    if 1 - s2 < EDGE_TOL:
        out.append('g1=g2')
    if s2 - s3 < EDGE_TOL:
        out.append('g2=g3')
    return out


def relaxed_cost(V, g, ce, P):
    f = 0.0
    for x in range(P):
        for i in range(3):
            for j in range(i, 3):
                val = np.vdot(V[3 * x + i], V[3 * x + j]) - (1.0 if i == j else 0.0)
                f += val.real ** 2 + (val.imag ** 2 if i != j else 0.0)
    for (x, i), (y, j) in ce:
        val = np.vdot(V[3 * x + i], g * V[3 * y + j])
        f += abs(val) ** 2
    return f


def unitary_cost(V, g, ce, P):
    U = []
    for x in range(P):
        W, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T)
        U.append(W @ Vh)                     # columns = orthonormalized phi_{x,i}
    return float(sum(abs(np.vdot(U[x][:, i], g * U[y][:, j])) ** 2 for (x, i), (y, j) in ce))


def main():
    st = json.load(open(sys.argv[1]))
    rows = []
    for k, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
        if info['kind'] == 'exact':
            continue
        ce, P = compress(C)
        z = np.array(info['z_best'], float)
        nv = 3 * P
        assert len(z) == 6 * nv + 2, (k, len(z), P)
        V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
        s2, s3 = region_closed(z[6 * nv:])
        g = np.array([1.0, s2 * s2, s3 * s3])
        rc = relaxed_cost(V, g, ce, P)
        uc = unitary_cost(V, g, ce, P)
        rows.append({'core': k, 'P': P, 'n_edges': len(C), 'reported_residual2': info['residual2'],
                     'recomputed_residual2': rc, 'ratio': rc / info['residual2'] if info['residual2'] else None,
                     'reported_state': info['state'], 'recomputed_state': [1.0, s2, s3],
                     'reported_active': info['active'], 'recomputed_active': active(s2, s3),
                     'unitary_cost_at_polar': uc, 'confirm_stage': info.get('confirm_stage')})
    res = sorted(r['reported_residual2'] for r in rows)
    out = {
        'n_numerical': len(rows),
        'reported_residual2': {'min': res[0], 'median': statistics.median(res), 'max': res[-1]},
        'recomputed_residual2_minmedmax': [min(r['recomputed_residual2'] for r in rows),
                                           statistics.median(r['recomputed_residual2'] for r in rows),
                                           max(r['recomputed_residual2'] for r in rows)],
        'max_rel_dev_recomputed_vs_reported': max(abs(r['ratio'] - 1) for r in rows),
        'active_reported': dict(Counter('+'.join(r['reported_active']) for r in rows)),
        'active_recomputed': dict(Counter('+'.join(r['recomputed_active']) for r in rows)),
        'active_mismatch': [r['core'] for r in rows if r['reported_active'] != r['recomputed_active']],
        'exponent_hist': dict(sorted(Counter(round(math.log(r / 2) / math.log(1 / 26), 1) for r in res).items())),
        'exponent_window_counts': {
            '[5.95,6.05)': sum(5.95 <= math.log(r / 2) / math.log(1 / 26) < 6.05 for r in res),
            '[5.85,6.45)': sum(5.85 <= math.log(r / 2) / math.log(1 / 26) < 6.45 for r in res),
            '[7.95,8.05)': sum(7.95 <= math.log(r / 2) / math.log(1 / 26) < 8.05 for r in res),
            '[7.55,8.45)': sum(7.55 <= math.log(r / 2) / math.log(1 / 26) < 8.45 for r in res),
            '[7.25,8.45)': sum(7.25 <= math.log(r / 2) / math.log(1 / 26) < 8.45 for r in res),
            '[7.55,8.55)': sum(7.55 <= math.log(r / 2) / math.log(1 / 26) < 8.55 for r in res),
        },
        'unitary_over_relaxed_ratio_minmedmax': [
            min(r['unitary_cost_at_polar'] / r['recomputed_residual2'] for r in rows),
            statistics.median(r['unitary_cost_at_polar'] / r['recomputed_residual2'] for r in rows),
            max(r['unitary_cost_at_polar'] / r['recomputed_residual2'] for r in rows)],
        'rows': rows,
    }
    json.dump(out, open(sys.argv[2], 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'rows'}, indent=1))


if __name__ == '__main__':
    main()
