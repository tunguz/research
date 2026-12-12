#!/usr/bin/env python3
"""Independent re-evaluation of every core's reported minimizer (z_best) in core_table.json.

Own implementation (does not import region_real): decode z -> Alice vectors and state via the
bilinear quadrilateral map documented in region_real.py, check region membership
(s3 <= s2 <= 1, s2 + s3 > 1, s3 >= 1/(2m) up to 1e-12), recompute the squared residual of
orthonormality + G-adjacency equations, and the max edge residual after polar projection.
Also checks counts / min / median / max quoted in claim C1 and that the cores in the table are
exactly the archived cores.
"""
import json, os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
TAB = os.path.join(ROOT, 'attack/state/cores/core_table.json')
SRC = {'4x11': os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json'),
       '5x8': os.path.join(ROOT, 'nonmax/results/cegar_B8_state.json')}


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def state_from_t(a, b, m):
    h = 1.0 / (2 * m)
    P00, P10, P11, P01 = map(np.array, ([.5, .5], [1 - h, h], [1., h], [1., 1.]))
    u, v = np.sin(a) ** 2, np.sin(b) ** 2
    s = (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01
    return s


def evaluate(z, P, ce, m):
    z = np.asarray(z, float)
    nv = 3 * P
    V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
    s2, s3 = state_from_t(z[6 * nv], z[6 * nv + 1], m)
    g = np.array([1.0, s2 * s2, s3 * s3])
    r2 = 0.0
    for x in range(P):
        M = V[3 * x:3 * x + 3]
        D = M.conj() @ M.T - np.eye(3)
        # count each unordered pair once with re+im (as region_real), diagonal once (real)
        iu = np.triu_indices(3, 1)
        r2 += np.sum(np.real(np.diag(D)) ** 2) + np.sum(np.abs(D[iu]) ** 2)
    emax_raw = 0.0
    for (x, i), (y, j) in ce:
        val = np.vdot(V[3 * x + i], g * V[3 * y + j])
        r2 += abs(val) ** 2
        emax_raw = max(emax_raw, abs(val))
    U = []
    for x in range(P):
        W_, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T)
        U.append(W_ @ Vh)
    emax = max(abs(np.vdot(U[x][:, i], g * U[y][:, j])) for (x, i), (y, j) in ce)
    # residual normalised by vector norms in the G metric (scale-free measure)
    return dict(s2=float(s2), s3=float(s3), residual2=float(r2), max_edge_raw=float(emax_raw),
                max_edge_polar=float(emax),
                in_region=bool(s3 <= s2 + 1e-15 and s2 <= 1 + 1e-15 and s2 + s3 > 1 + 1e-12 and s3 >= 1 / (2 * m) - 1e-12),
                tri_slack=float(s2 + s3 - 1), bnd_slack=float(s3 - 1 / (2 * m)))


def main():
    T = json.load(open(TAB))['cores']
    out = []
    ok_src = True
    for src in ('4x11', '5x8'):
        cores = json.load(open(SRC[src]))['cores']
        rows = [c for c in T if c['source'] == src]
        if len(rows) != len(cores):
            ok_src = False
            print('COUNT MISMATCH', src, len(rows), len(cores))
        for c in rows:
            k = c['index']
            if [list(map(list, e)) for e in cores[k]] != [list(map(list, e)) for e in c['edges']]:
                ok_src = False
                print('EDGE MISMATCH', src, k)
            ce, P = compress([tuple(map(tuple, e)) for e in c['edges']])
            ev = evaluate(c['z_best'], P, ce, c['m'])
            ev.update(source=src, index=k, m=c['m'], reported=c['min_residual2_over_region'],
                      realizable_flag=c['realizable_in_region'], found_by=c['min_found_by'])
            out.append(ev)
    print('cores match archived state files:', ok_src)
    for src in ('4x11', '5x8'):
        R = [o for o in out if o['source'] == src]
        rep = np.array([o['reported'] for o in R])
        rec = np.array([o['residual2'] for o in R])
        print(src, 'n=', len(R), 'realizable flags:', sum(o['realizable_flag'] for o in R),
              'reported min/median/max: %.3g %.3g %.3g' % (rep.min(), np.median(rep), rep.max()))
        print('   recomputed at z_best min/median/max: %.3g %.3g %.3g' % (rec.min(), np.median(rec), rec.max()))
        bad = [(o['index'], o['reported'], o['residual2'], o['found_by']) for o in R
               if not (abs(o['residual2'] - o['reported']) <= 1e-3 * o['reported'] + 1e-22)]
        print('   z_best not reproducing reported value (rel 1e-3):', len(bad))
        for b in bad[:20]:
            print('      ', b)
        notin = [(o['index'], o['s2'], o['s3'], o['tri_slack'], o['bnd_slack']) for o in R if not o['in_region']]
        print('   z_best outside region:', notin)
        print('   min max_edge_polar: %.3g' % min(o['max_edge_polar'] for o in R))
    json.dump(out, open(os.path.join(HERE, 'recheck_table.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
