#!/usr/bin/env python3
"""C4 independent re-check driver.
phase 'class' : for each orbit: I/3 in W (primal feasibility, numpy residual check);
                16 Gell-Mann supports (own primal -> lower bound + maximiser; own dual -> repaired
                floating-point certificate upper bound).
phase 'extent': lambda_max ascent / lambda_min descent / purity ascent over W, started from the
                maximisers of the class phase (monotone fixed-point iterations; numerical).
Usage: run_c4.py PHASE WORKER NWORKERS
Writes data/class_<orbit>.json, data/extent_<orbit>.json (checkpoint per orbit) and logs to stdout.
"""
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import c4lib as L  # noqa: E402

DATA = os.path.join(HERE, 'data')
os.makedirs(DATA, exist_ok=True)


def fn(kind, nm):
    return os.path.join(DATA, '%s_%s.json' % (kind, nm.replace(':', '_').replace('|', '-')))


def orbits30():
    tw = json.load(open(L.FAM + '/data/wclass.json'))
    names = [nm for nm, r in tw.items() if r['W_type'] != 'empty']
    return sorted(names), tw


def gstat(G):
    ev = np.sort(np.linalg.eigvalsh(G))[::-1]
    s = np.sqrt(np.maximum(ev, 0))
    return {'eig': [float(x) for x in ev], 'purity': float(np.trace(G @ G).real),
            's3_over_s1': float(s[2] / s[0]), 'triangle_ok': bool(s[0] < s[1] + s[2]),
            'G': [[[float(z.real), float(z.imag)] for z in row] for row in G]}


def classify(nm, n, spec):
    t0 = time.time()
    C = L.Conf(nm, n, spec)
    rec = {'name': nm, 'm': C.m, 'n_words': len(C.words), 'exponents': [list(e) for e in C.exps[1:]]}
    # I/3 in W
    PF = L.Primal(C, fixG=np.eye(3) / 3)
    st = PF.solve()
    _, res, miny, _, _ = PF.check()
    rec['I3_in_W'] = {'status': st, 'max_residual': res, 'min_eig_Y': miny}
    P = L.Primal(C)
    D = L.Dual(C)
    sup = {}
    for lab, M in L.gellmann():
        for sg in (1, -1):
            Mc = sg * M
            key = '%s%+d' % (lab, sg)
            st = P.solve(L.vec_from_herm(Mc) * L.WT)
            ent = {'primal_status': st}
            if st in ('optimal', 'optimal_inaccurate'):
                G, res, miny, ming, tr = P.check()
                ent.update({'primal_value': float(np.trace(Mc @ G).real), 'primal_res': res, 'primal_minY': miny,
                            'primal_minG': ming, 'primal_trace': tr, 'point': gstat(G)})
            st2 = D.solve(Mc)
            ent['dual_status'] = st2
            if st2 in ('optimal', 'optimal_inaccurate'):
                cert = D.certify()
                ent.update({'dual_t': float(D.t.value), 'cert_bound': cert['bound'], 'cert_repair': cert['repair_total'],
                            'cert_max_neg': cert['max_neg_compression']})
            sup[key] = ent
    rec['support'] = sup
    ub = [e.get('cert_bound', np.inf) for e in sup.values()]
    lb = [e.get('primal_value', -np.inf) for e in sup.values()]
    rec['max_cert_bound'] = float(max(ub))
    rec['max_primal_value'] = float(max(lb))
    rec['min_cert_bound'] = float(min(ub))
    if rec['I3_in_W']['status'] in ('optimal', 'optimal_inaccurate') and max(ub) < 1e-5:
        rec['W_type'] = '{I/3}'
    elif max(lb) > 1e-3:
        rec['W_type'] = 'larger than {I/3}'
    else:
        rec['W_type'] = 'undecided'
    pts = [e['point'] for e in sup.values() if 'point' in e]
    allev = [x for p in pts for x in p['eig']]
    rec['ext_eig_range'] = [float(min(allev)), float(max(allev))] if allev else None
    rec['ext_max_purity'] = float(max(p['purity'] for p in pts)) if pts else None
    rec['time'] = round(time.time() - t0, 1)
    return rec


def extent(nm, n, spec, crec, iters=8):
    t0 = time.time()
    C = L.Conf(nm, n, spec)
    P = L.Primal(C)
    pts = [np.array([[complex(*z) for z in row] for row in e['point']['G']]) for e in crec['support'].values() if 'point' in e]
    out = {'name': nm}

    def run(mode, starts):
        best = None
        traj_all = []
        for v in starts:
            traj = []
            val_prev = None
            for it in range(iters):
                M = np.outer(v, v.conj()) - np.eye(3) / 3
                if mode == 'min':
                    M = -M
                st = P.solve(L.vec_from_herm(M) * L.WT)
                if st not in ('optimal', 'optimal_inaccurate'):
                    traj.append({'status': st}); break
                G, res, miny, ming, tr = P.check()
                ev, V = np.linalg.eigh((G + G.conj().T) / 2)
                if mode == 'max':
                    val, v = ev[-1], V[:, -1]
                else:
                    val, v = ev[0], V[:, 0]
                traj.append({'val': float(val), 'res': res, 'minY': miny})
                if best is None or (mode == 'max' and val > best[0]) or (mode == 'min' and val < best[0]):
                    best = (float(val), gstat(G), res, miny)
                if val_prev is not None and abs(val - val_prev) < 1e-7:
                    break
                val_prev = val
            traj_all.append(traj)
        return best, traj_all

    # starts: eigenvectors of the class-phase maximisers with extreme eigenvalues + 2 random
    rng = np.random.default_rng(12345)
    tops = sorted(pts, key=lambda G: -np.linalg.eigvalsh(G)[-1])[:3]
    bots = sorted(pts, key=lambda G: np.linalg.eigvalsh(G)[0])[:3]
    smax = [np.linalg.eigh(G)[1][:, -1] for G in tops]
    smin = [np.linalg.eigh(G)[1][:, 0] for G in bots]
    for _ in range(2):
        z = rng.normal(size=3) + 1j * rng.normal(size=3)
        smax.append(z / np.linalg.norm(z))
        z = rng.normal(size=3) + 1j * rng.normal(size=3)
        smin.append(z / np.linalg.norm(z))
    bmax, tmax = run('max', smax)
    bmin, tmin = run('min', smin)
    out['lambda_max'] = {'best': bmax[0], 'point': bmax[1], 'res': bmax[2], 'minY': bmax[3], 'traj': tmax}
    out['lambda_min'] = {'best': bmin[0], 'point': bmin[1], 'res': bmin[2], 'minY': bmin[3], 'traj': tmin}
    # purity ascent from the 2 purest maximisers
    pur = []
    for G0 in sorted(pts, key=lambda G: -np.trace(G @ G).real)[:2]:
        G = G0
        traj = []
        for it in range(iters):
            M = G - np.eye(3) / 3
            st = P.solve(L.vec_from_herm((M + M.conj().T) / 2) * L.WT)
            if st not in ('optimal', 'optimal_inaccurate'):
                break
            Gn, res, miny, _, _ = P.check()
            p = float(np.trace(Gn @ Gn).real)
            traj.append({'purity': p, 'res': res})
            if abs(p - float(np.trace(G @ G).real)) < 1e-8:
                G = Gn
                break
            G = Gn
        pur.append({'final': gstat(G), 'traj': traj})
    out['purity'] = pur
    out['time'] = round(time.time() - t0, 1)
    return out


def main():
    phase, wk, nwk = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    names, tw = orbits30()
    specs = L.load_specs()
    # balance by m: sort by size, deal round-robin
    order = sorted(names, key=lambda nm: -tw[nm]['m'])
    mine = [nm for i, nm in enumerate(order) if i % nwk == wk]
    for nm in mine:
        n, spec = specs[nm]
        if phase == 'class':
            f = fn('class', nm)
            if os.path.exists(f):
                continue
            r = classify(nm, n, spec)
            json.dump(r, open(f, 'w'), indent=1)
            print(nm, 'm', r['m'], r['W_type'], 'I3:%s res %.1e' % (r['I3_in_W']['status'], r['I3_in_W']['max_residual']),
                  'max cert ub %.3e' % r['max_cert_bound'], 'max primal lb %.4f' % r['max_primal_value'],
                  'ext eig', r['ext_eig_range'], '%.1fs' % r['time'], flush=True)
        elif phase == 'extent':
            if tw[nm]['W_type'] != 'larger than {I/3}':
                continue
            f = fn('extent', nm)
            if os.path.exists(f):
                continue
            crec = json.load(open(fn('class', nm)))
            r = extent(nm, n, spec, crec)
            json.dump(r, open(f, 'w'), indent=1)
            print(nm, 'lambda_max %.5f lambda_min %.5f purity %s' % (r['lambda_max']['best'], r['lambda_min']['best'],
                  [round(p['final']['purity'], 5) for p in r['purity']]), '%.1fs' % r['time'], flush=True)


if __name__ == '__main__':
    main()
