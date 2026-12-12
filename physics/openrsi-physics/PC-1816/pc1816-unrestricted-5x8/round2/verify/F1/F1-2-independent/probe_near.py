#!/usr/bin/env python3
"""Verifier F1-2, part 3 (process A):
 (1) W membership (single-word excludability, certified) at all 44 points;
 (2) the track's near5 / seg0.3250 cliques re-tested at points much closer to I/3
     along the same directions (s = fraction of the way from I/3 to the boundary point);
 (3) NEW directions (other boundary / random points) at s = 0.05 and 0.01: own clique search
     on a candidate pool (union of near-I/3 clique words), pair verdicts by certified dual.
Writes probe_near.json (checkpointed)."""
import os, sys, json, itertools, time
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import Model, G_from_json
from clique import max_clique

OUT = os.path.dirname(os.path.abspath(__file__))
LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
I3 = np.eye(3) / 3


def graph_clique(m, G, words, tlimit=60):
    words = list(words)
    n = len(words)
    nbrs = [0] * n
    nuncert = 0
    for a, b in itertools.combinations(range(n), 2):
        ok, val, cert = m.pair_incompatible(G, words[a], words[b])
        if ok:
            nbrs[a] |= 1 << b
            nbrs[b] |= 1 << a
        elif val is not None and val < -1e-7:
            nuncert += 1
    best, complete = max_clique(nbrs, n, tlimit)
    return [int(words[i]) for i in best], complete, nuncert


def main():
    m = Model()
    outf = OUT + '/probe_near.json'
    res = json.load(open(outf)) if os.path.exists(outf) else {}
    pts = {p['label']: G_from_json(p['G']) for p in json.load(open(LAND + '/pts_landscape2.json'))}
    pts['I3'] = I3.astype(complex)
    # (1) W membership
    if 'W_membership' not in res:
        Wm = {}
        for lab, G in pts.items():
            t0 = time.time()
            unex = []
            for i in range(m.NW):
                lines, slots = m.elig_set([i])
                val, z = m.separate(G, lines, slots)
                if val is not None and val < -1e-9:
                    cert = m.certify_infeasible(G, lines, slots, z)
                    if cert is not None and cert < -1e-9:
                        unex.append([i, float(cert)])
            Wm[lab] = {'n_unexcludable_certified': len(unex), 'examples': unex[:5],
                       'min_eig': float(np.linalg.eigvalsh(G)[0]), 'time_s': time.time() - t0}
            print('W', lab, len(unex), flush=True)
        res['W_membership'] = Wm
        json.dump(res, open(outf, 'w'), indent=1)
    cl = {}
    cl.update(json.load(open(LAND + '/point_clique.json')))
    cl.update(json.load(open(LAND + '/point_clique_b.json')))
    # (2) scaled cliques along the near5 directions
    if 'scaled' not in res:
        sc = {}
        for lab, base, s0 in [('near5_d334', 'd334', 0.05), ('near5_X10', 'X10', 0.05), ('near5_R6', 'R6', 0.05),
                              ('near5_X8', 'X8', 0.05), ('near5_X0', 'X0', 0.05), ('near5_R1', 'R1', 0.05),
                              ('seg0.3250', 'd334', 0.25)]:
            D = pts[base] - I3
            # sanity: the near point equals I3 + s0 D
            err = float(np.abs(pts[lab] - (I3 + s0 * D)).max())
            words = cl[lab]['clique']
            rows = []
            for s in [s0, 0.01, 0.002, 0.0005, 0.0001]:
                G = I3 + s * D
                cw, comp, nunc = graph_clique(m, G, words, 20)
                rows.append({'s': s, 'eig_dev_max': float(np.abs(np.linalg.eigvalsh(G) - 1 / 3).max()),
                             'clique_within_track_words': len(cw), 'complete': comp})
            sc[lab] = {'direction': base, 'reconstruct_err': err, 'k_track': len(words), 'rows': rows}
            print('scaled', lab, err, [(r['s'], r['clique_within_track_words']) for r in rows], flush=True)
        res['scaled'] = sc
        json.dump(res, open(outf, 'w'), indent=1)
    # (3) new directions
    pool = set(cl['I3']['clique'])
    for lab in ['near5_d334', 'near5_X10', 'near5_R6', 'near5_X8', 'near5_X0', 'near5_R1', 'seg0.3250']:
        pool |= set(cl[lab]['clique'])
    pool = sorted(pool)
    res['pool_size'] = len(pool)
    nd = res.get('new_dirs', {})
    for base in ['R2', 'R3', 'R4', 'R5', 'R9', 'R13', 'R14', 'R20', 'R22', 'R23', 'R30',
                 'rnd0', 'rnd1', 'rnd2', 'rnd3', 'rnd4', 'rnd5', 'trine0', 'trine1', 'b722_1']:
        for s in [0.05, 0.01]:
            key = f'{base}@{s}'
            if key in nd:
                continue
            t0 = time.time()
            D = pts[base] - I3
            G = I3 + s * D
            cw, comp, nunc = graph_clique(m, G, pool, 30)
            nd[key] = {'clique': cw, 'size': len(cw), 'complete_within_pool': comp,
                       'eig_dev_max': float(np.abs(np.linalg.eigvalsh(G) - 1 / 3).max()),
                       'n_uncertified_negative': nunc, 'time_s': time.time() - t0}
            res['new_dirs'] = nd
            json.dump(res, open(outf, 'w'), indent=1)
            print('newdir', key, len(cw), comp, round(time.time() - t0, 1), flush=True)


if __name__ == '__main__':
    main()
