#!/usr/bin/env python3
"""Verifier F1-2, part 2: re-certify the track's pairwise-incompatible cliques at every
landscape point with the independent model (dual SOCP + numpy certificate check).
Usage: check_cliques.py PART NPARTS  -> cliques_partK.json (checkpointed per point)."""
import os, sys, json, itertools, time
for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from indep import Model, G_from_json

OUT = os.path.dirname(os.path.abspath(__file__))
LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def main():
    part, nparts = int(sys.argv[1]), int(sys.argv[2])
    m = Model()
    pts = {p['label']: G_from_json(p['G']) for p in json.load(open(LAND + '/pts_landscape2.json'))}
    cl = {}
    cl.update(json.load(open(LAND + '/point_clique.json')))
    cl.update(json.load(open(LAND + '/point_clique_b.json')))
    land = {e['label']: e for e in json.load(open(LAND + '/landscape.json'))}
    labels = sorted(l for l in cl if l != 'I3')
    labels = labels[part::nparts]
    outf = OUT + f'/cliques_part{part}.json'
    res = json.load(open(outf)) if os.path.exists(outf) else {}
    for lab in labels:
        if lab in res:
            continue
        t0 = time.time()
        G = pts[lab]
        ev = np.linalg.eigvalsh(G)
        words = cl[lab]['clique']
        nbad = 0
        worst = -np.inf
        bad = []
        for i, j in itertools.combinations(words, 2):
            ok, val, cert = m.pair_incompatible(G, i, j)
            if cert is not None:
                worst = max(worst, cert)
            if not ok:
                # retry with SCS as a second opinion
                ok2, val2, cert2 = m.pair_incompatible(G, i, j, solver='SCS')
                if ok2:
                    worst = max(worst, cert2) if cert2 is not None else worst
                    continue
                nbad += 1
                bad.append([int(i), int(j), float(val), None if cert is None else float(cert)])
        res[lab] = {'k': len(words), 'n_pairs': len(words) * (len(words) - 1) // 2,
                    'n_not_certified': nbad, 'bad_pairs': bad[:50],
                    'worst_certified_margin': float(worst),
                    'trace': float(np.real(np.trace(G))), 'eig': ev.tolist(),
                    'herm_err': float(np.abs(G - G.conj().T).max()),
                    'landscape_claim_clique': land.get(lab, {}).get('integer_lower_pairwise_clique'),
                    'landscape_eig': land.get(lab, {}).get('eig'),
                    'time_s': time.time() - t0}
        json.dump(res, open(outf, 'w'), indent=1)
        print(lab, res[lab]['k'], res[lab]['n_not_certified'], res[lab]['worst_certified_margin'],
              round(res[lab]['time_s'], 1), flush=True)


if __name__ == '__main__':
    main()
