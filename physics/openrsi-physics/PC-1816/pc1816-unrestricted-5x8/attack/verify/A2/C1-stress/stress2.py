#!/usr/bin/env python3
"""Second stress pass for claim C1.
  D  every one of the 165 cores: 16 fresh LM starts with start distributions the track did not
     use (state started on the 2m edge u=1 [8], on the g1=g2 edge v=1 [4], near G=I [4]),
     2000 evaluations each; record min and any interior sub-1e-20 point.
  E  core 43 (5x8): continuation along the 2m edge towards s2 -> 1 in geometric steps
     (1 - s2 = 1e-3 ... 1e-12, then s2 = 1) to locate the edge infimum near the corner P11.
  F  core 100 (5x8): continuation from its stored best point to the scan minimum s2 ~ 0.9728,
     then free-state region LM (closed mode, 60000 evaluations) from there.
Results -> stress2_results.json.  Pool(2).
"""
import json, os, sys, time
from multiprocessing import Pool
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stress as S  # noqa: E402
RR = S.RR
OUT = os.path.join(HERE, 'stress2_results.json')


def task_E(args):
    P, ce, m, z = args
    s3 = 1.0 / (2 * m)
    pb = RR.Problem(P, ce, m, 'closed')
    nv = pb.nvec
    z = np.asarray(z, float)
    V = z[:6 * nv].copy()
    s2s = list(np.linspace(0.99884, 0.999, 3)) + [1 - 10.0 ** (-k / 2) for k in range(6, 25)] + [1.0]
    out = []
    for s2 in s2s:
        c, V = S.fixed_lm(RR.Problem(P, ce, m, 'closed'), V, float(s2), s3, 8000)
        out.append((float(s2), c))
    return ('E', '5x8:43', out)


def task_F(args):
    P, ce, m, z = args
    s3 = 1.0 / (2 * m)
    pb = RR.Problem(P, ce, m, 'closed')
    nv = pb.nvec
    z = np.asarray(z, float)
    V = z[:6 * nv].copy()
    path = []
    for s2 in np.linspace(0.9615384615384616, 0.972756, 15):
        c, V = S.fixed_lm(RR.Problem(P, ce, m, 'closed'), V, float(s2), s3, 6000)
        path.append((float(s2), c))
    pbr = RR.Problem(P, ce, m, 'closed')
    t = pbr.region.params(1.0, (0.972756 - (1 - 1 / (2 * m))) / (1 / (2 * m)))   # u=1 edge; v from s2 on the 2m edge
    z0 = np.concatenate([V, t])
    c0 = pbr.cost(z0)
    c1, z1, nf = pbr.solve(max_nfev=60000, z0=z0)
    inf = pbr.state_info(z1)
    return ('F', '5x8:100', {'path': path, 'start_cost': c0, 'free_state_cost': c1, 'nfev': int(nf),
                             'state': inf['amplitudes_s1_1'], 'active': inf['active'],
                             'interior': bool(RR.interior(inf)), 'z': z1.tolist()})


def task_D(args):
    tag, P, ce, m, seed, kind = args
    r = S.task_B((tag, P, ce, m, seed, kind, 2000))[2]
    r.pop('z', None)
    return ('D', tag, r)


def disp(item):
    k, a = item
    return {'D': task_D, 'E': task_E, 'F': task_F}[k](a)


def main():
    T = json.load(open(os.path.join(S.CORES, 'core_table.json')))['cores']
    ext = json.load(open(os.path.join(S.CORES, 'results/B8_extra_table.json')))
    get = lambda src, k: [c for c in T if c['source'] == src and c['index'] == k][0]
    tasks = []
    c43 = get('5x8', 43)
    ce, P = S.compress([tuple(map(tuple, e)) for e in c43['edges']])
    tasks.append(('E', (P, ce, 13, ext['43']['z_best'])))
    c100 = get('5x8', 100)
    ce, P = S.compress([tuple(map(tuple, e)) for e in c100['edges']])
    tasks.append(('F', (P, ce, 13, c100['z_best'])))
    for c in T:
        ce, P = S.compress([tuple(map(tuple, e)) for e in c['edges']])
        tag = f"{c['source']}:{c['index']}"
        for s in range(16):
            kind = 'edge' if s < 8 else ('g12' if s < 12 else 'GI')
            tasks.append(('D', (tag, P, ce, c['m'], 20_000_000 + 100 * c['index'] + s + (0 if c['source'] == '5x8' else 50_000), kind)))
    res = {'D': {}, 'E': None, 'F': None}
    t0 = time.time()
    with Pool(2) as pool:
        for n, (k, tag, r) in enumerate(pool.imap_unordered(disp, tasks, chunksize=2)):
            if k == 'D':
                res['D'].setdefault(tag, []).append(r)
            else:
                res[k] = r
                print(f'[{time.time()-t0:6.0f}s] {k} {tag} done', flush=True)
            if n % 100 == 0 or k != 'D':
                json.dump(res, open(OUT, 'w'))
                print(f'[{time.time()-t0:6.0f}s] {n+1}/{len(tasks)}', flush=True)
    json.dump(res, open(OUT, 'w'))
    print('done', time.time() - t0, flush=True)


if __name__ == '__main__':
    main()
