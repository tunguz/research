#!/usr/bin/env python3
"""Stress test of claim C5 with my own realizer (myreal.py), single process.

mode 'hunt' : every numerical core of the track's state.json (lowest reported residual first),
              region m = 13, `--starts` random LM starts (nfev 2000) + polish of the best 2 (20000).
              Records best residual + location, best residual among end points with triangle
              slack > 1e-3, and any INTERIOR realization (residual < 1e-20, triangle slack > 1e-8).
mode 'law'  : selected cores, region with m' in --ms (s3 >= 1/(2m')), to test the claimed
              f = 2 s3^6 / 2 s3^8 scaling by varying the conditioning edge.
Checkpoints after every core.
"""
import argparse, json, os, time, math
import numpy as np
import myreal as M

ST = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cegar5x8/results/state.json'
TOL, INTERIOR = 1e-20, 1e-8


def run_core(edges, m, starts, seed0, polish=2, polish_nfev=20000, nfev=2000):
    ce, Pc, _ = M.compress([tuple(map(tuple, e)) for e in edges])
    pb = M.Prob(Pc, ce, 'region', m)
    res = []
    for k in range(starts):
        c, z = pb.solve(seed0 + k, nfev)
        res.append((c, z))
        inf = pb.info(z)
        if c < TOL and inf['tri_slack'] > INTERIOR:
            return {'interior_realization': True, 'cost': c, 'info': inf, 'z': z.tolist(), 'starts_used': k + 1}
    res.sort(key=lambda r: r[0])
    out = list(res)
    for c, z in res[:polish]:
        c2, z2 = pb.solve(z0=z, nfev=polish_nfev)
        out.append((c2, z2))
        inf = pb.info(z2)
        if c2 < TOL and inf['tri_slack'] > INTERIOR:
            return {'interior_realization': True, 'cost': c2, 'info': inf, 'z': z2.tolist(), 'starts_used': starts}
    out.sort(key=lambda r: r[0])
    best_c, best_z = out[0]
    inner = [(c, z) for c, z in out if pb.info(z)['tri_slack'] > 1e-3]
    return {'interior_realization': False, 'cost': best_c, 'info': pb.info(best_z), 'z': best_z.tolist(),
            'inner_best_cost': (inner[0][0] if inner else None),
            'inner_best_info': (pb.info(inner[0][1]) if inner else None),
            'n_below_1e-20_on_edge': sum(c < TOL for c, _ in out)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['hunt', 'law'])
    ap.add_argument('--starts', type=int, default=24)
    ap.add_argument('--ms', default='13,26,52')
    ap.add_argument('--cores', default='')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(ST))
    info = st['core_info']
    nu = [k for k, i in enumerate(info) if i['kind'] != 'exact']
    nu.sort(key=lambda k: info[k]['residual2'])
    if a.cores:
        nu = [int(x) for x in a.cores.split(',')]
    out = json.load(open(a.out)) if os.path.exists(a.out) else {}
    t0 = time.time()
    for k in nu:
        if str(k) in out:
            continue
        rep = {'reported_residual2': info[k]['residual2'], 'reported_state': info[k]['state'],
               'reported_active': info[k].get('active'), 'n_edges': info[k]['n_edges'],
               'settings': info[k]['settings_used']}
        tc = time.time()
        if a.mode == 'hunt':
            r = run_core(st['cores'][k], 13, a.starts, 1000 * k + 17)
            r.pop('z', None) if not r['interior_realization'] else None
            rep.update(r)
        else:
            rep['law'] = {}
            for m in [int(x) for x in a.ms.split(',')]:
                r = run_core(st['cores'][k], m, a.starts, 1000 * k + 31 + m)
                if not r['interior_realization']:
                    r.pop('z', None)
                h = 1 / (2 * m)
                r['e_if_2s3^e_at_h'] = (math.log(r['cost'] / 2) / math.log(h)) if r['cost'] > 0 else None
                rep['law'][str(m)] = r
        rep['time'] = time.time() - tc
        out[str(k)] = rep
        tmp = a.out + '.tmp'
        json.dump(out, open(tmp, 'w'), indent=1, default=float)
        os.replace(tmp, a.out)
        if a.mode == 'hunt':
            print(f'[{time.time()-t0:6.0f}s] core {k}: rep {rep["reported_residual2"]:.3e} {rep["reported_active"]} | '
                  f'mine {rep["cost"]:.3e} {rep["info"]} interior_real={rep["interior_realization"]} '
                  f'inner_best={rep.get("inner_best_cost")}', flush=True)
        else:
            print(f'[{time.time()-t0:6.0f}s] core {k}: rep {rep["reported_residual2"]:.3e} | ' + ' | '.join(
                f'm={m}: {v["cost"]:.3e} e={v["e_if_2s3^e_at_h"]} s=({v["info"]["s2"]:.5f},{v["info"]["s3"]:.5f}) '
                f'IR={v["interior_realization"]}' for m, v in rep['law'].items()), flush=True)


if __name__ == '__main__':
    main()
