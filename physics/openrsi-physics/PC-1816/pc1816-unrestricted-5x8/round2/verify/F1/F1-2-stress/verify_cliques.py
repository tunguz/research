#!/usr/bin/env python3
"""Re-verify every claimed pairwise-incompatible clique of claim F1-2 with the
independent dual-separator test of indep.py.  Output: cliques_verify.json"""
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep import Indep, dual_sep, load_kit_alice, G_from_json  # noqa: E402

L = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def main():
    C = load_kit_alice()
    I = Indep(C.alice)
    assert I.words == list(C.words)
    pts = {p['label']: p for p in json.load(open(os.path.join(L, 'pts_landscape2.json')))}
    pts.update({p['label']: p for p in json.load(open(os.path.join(L, 'pts_test.json')))})
    cl = json.load(open(os.path.join(L, 'point_clique.json')))
    cl.update(json.load(open(os.path.join(L, 'point_clique_b.json'))))
    land = {r['label']: r for r in json.load(open(os.path.join(L, 'landscape.json')))}
    only = set(sys.argv[1].split(',')) if len(sys.argv) > 1 and sys.argv[1] != 'all' else None
    outfn = os.path.join(HERE, sys.argv[2] if len(sys.argv) > 2 else 'cliques_verify.json')
    out = json.load(open(outfn)) if os.path.exists(outfn) else {}
    # order: smallest claimed bound first
    labels = sorted(land, key=lambda k: (land[k].get('integer_lower_pairwise_clique') or 999))
    for lab in labels:
        if lab in out or lab not in cl:
            continue
        if only and lab not in only:
            continue
        G = G_from_json(pts[lab])
        words = cl[lab]['clique']
        t0 = time.time()
        recs = []
        for a in range(len(words)):
            for b in range(a + 1, len(words)):
                Ls, Ps = I.pair_gens(words[a], words[b])
                Lr, Pb = I.gens_rows(Ls, Ps)
                st, val, cert, delta, z = dual_sep(Lr, Pb, G)
                recs.append((words[a], words[b], st, val, cert, delta, len(Ls), len(Ps)))
        certs = np.array([r[4] for r in recs])
        vals = np.array([r[3] for r in recs])
        bad = [r[:6] for r in recs if not (r[4] < -1e-9)]
        res = {'claimed_lb': land[lab].get('integer_lower_pairwise_clique'), 'clique_size': len(words),
               'n_pairs': len(recs), 'n_certified': int((certs < -1e-9).sum()),
               'max_cert': float(certs.max()), 'min_dist': float(-vals.max()),
               'statuses': sorted(set(r[2] for r in recs)), 'uncertified_pairs': bad[:20],
               'eig': np.linalg.eigvalsh(G).tolist(), 'time': round(time.time() - t0, 1)}
        out[lab] = res
        print(lab, {k: res[k] for k in ('claimed_lb', 'clique_size', 'n_pairs', 'n_certified', 'max_cert', 'min_dist', 'statuses', 'time')}, flush=True)
        json.dump(out, open(outfn, 'w'), indent=1)


if __name__ == '__main__':
    main()
