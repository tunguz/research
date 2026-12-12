#!/usr/bin/env python3
"""Independent W-membership test of the landscape points: G is in W iff every
single word w is excludable, i.e. G in sum_{a in w} PSD(a^perp) (every line
hitting w lies in one of these planes).  Dual separator per word (indep.py);
a word is certified UNexcludable if cert < -1e-9.  Also reports the smallest
primal-side margin proxy (max over words of the dual value, i.e. -min dist).
Usage: w_membership.py labels|all [outname]"""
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
    pts = {p['label']: p for p in json.load(open(os.path.join(L, 'pts_landscape2.json')))}
    pts.update({p['label']: p for p in json.load(open(os.path.join(L, 'pts_test.json')))})
    labels = list(pts) if sys.argv[1] == 'all' else sys.argv[1].split(',')
    outfn = os.path.join(HERE, sys.argv[2] if len(sys.argv) > 2 else 'w_membership.json')
    out = json.load(open(outfn)) if os.path.exists(outfn) else {}
    # precompute per-word plane blocks
    blocks = []
    for i in range(len(I.words)):
        R = I.word_rays(i)
        Lr, Pb = I.gens_rows([], R)
        blocks.append((Lr, Pb))
    for lab in labels:
        if lab in out:
            continue
        G = G_from_json(pts[lab])
        t0 = time.time()
        unexc = []
        worst = -1.0
        for i, (Lr, Pb) in enumerate(blocks):
            st, val, cert, delta, z = dual_sep(Lr, Pb, G)
            worst = max(worst, -cert)
            if cert < -1e-9:
                unexc.append((i, cert))
        res = {'eig': np.linalg.eigvalsh(G).tolist(), 'n_unexcludable_certified': len(unexc),
               'worst_word_cert': float(-worst), 'examples': unexc[:5], 'time': round(time.time() - t0, 1)}
        out[lab] = res
        print(lab, res['n_unexcludable_certified'], '%.3e' % res['worst_word_cert'], res['time'], flush=True)
        json.dump(out, open(outfn, 'w'), indent=1)


if __name__ == '__main__':
    main()
