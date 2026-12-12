#!/usr/bin/env python3
"""Lower bounds at well-spread points of W with EXACT certificates.

Points: the optimisers of data/wext_<tag>.json (max lambda_min and the 16
Gell-Mann support directions), their centroid, the midpoints between the
max-lambda_min point and every other optimiser (interior points of W by
convexity), and I/3 when every word is excludable there.  Each point is
rounded to an exact Hermitian Q(omega) matrix Gx of trace 1 (positive
definite).  At Gx a greedy anticlique (pairwise incompatible words) is grown
with the conservative cone and every pair gets an exact certificate H
(v^dag H v >= 0 on the pair's lines, H >= 0 on planes of common rays,
tr(H Gx) < 0).  Then every perfect game at a state with Alice marginal Gx
needs >= (anticlique size) Bob settings.
Usage: wpoints.py SEED A B --tag TAG [--want 10]  -> certs/pointsG_<tag>.json
"""
import argparse
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import fastcone as FCN  # noqa: E402
import cert_gen as CG  # noqa: E402
import clique_lb as CL  # noqa: E402
import qw  # noqa: E402
from evaluator import Config  # noqa: E402

warnings.filterwarnings('ignore')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--tag', required=True)
    ap.add_argument('--want', type=int, default=10)
    ap.add_argument('--tries', type=int, default=60)
    args = ap.parse_args()
    t0 = time.time()
    EC = CG.ExactClass(args.seed, (args.a, args.b))
    C = Config(EC.al)
    nb = len(C.words)
    wx = json.load(open(os.path.join(CM.HERE, 'data', 'wext_%s.json' % args.tag)))
    pts = [np.array([[complex(*z) for z in row] for row in P]) for P in wx['points']]
    labels = ['lmin'] + ['dir%d%s' % (d['k'], '+' if d['sign'] > 0 else '-') for d in wx['dirs'] if 'eig' in d]
    labels = labels[:len(pts)]
    if pts:
        # pull boundary optimisers 3% towards the max-lambda_min point (interior by convexity)
        pts = [pts[0]] + [0.97 * P + 0.03 * pts[0] for P in pts[1:]]
        cen = sum(pts) / len(pts)
        mids = [(pts[0] + P) / 2 for P in pts[1:]]
        pts = pts + [cen] + mids
        labels = labels + ['centroid'] + ['mid(lmin,%s)' % l for l in labels[1:]]
    cI = FCN.FastCone(C, None)
    if all(FCN.word_planes_feasible(cI, w) for w in range(nb)):
        pts.append(np.eye(3, dtype=complex) / 3)
        labels.append('I/3')
    out = {'kind': 'pointsG', 'name': 'eis%d_%d:Z6c_%d%d' % (EC.cols and CM.load_seeds()[args.seed]['k'], args.seed, args.a, args.b),
           'tag': args.tag, **CG.class_header(EC), 'points': []}
    rng = np.random.default_rng(0)
    for lab, P in zip(labels, pts):
        Gx = CG.exact_point(P)
        if Gx is None:
            out['points'].append({'label': lab, 'error': 'rounded point not positive definite'})
            continue
        Gf = np.array([[qw.to_c(t) for t in row] for row in Gx])
        orc = CL.PairOracle(C, 3 * Gf, 2e-3)   # margin: only robustly incompatible pairs
        n_unexc = sum(1 for w in range(nb) if not orc.excludable(w))
        ngen = np.array([bin(e).count('1') for e in orc.elig])
        pc = {}
        for attempt in range(6):
            best = []
            for t in range(args.tries):
                key = ngen + rng.uniform(0, 1 + 3 * (t / max(1, args.tries)) * ngen.std(), nb)
                ch = CL.greedy(orc, np.argsort(key), args.want, rng)
                if len(ch) > len(best):
                    best = ch
                if len(best) >= args.want:
                    break
            # exact certificates for all pairs; uncertifiable pairs are treated as compatible
            pairs = []
            okall = True
            for u, w in itertools.combinations(sorted(best), 2):
                if (u, w) not in pc:
                    pc[(u, w)] = CG.certify(EC, [], pair_words=(C.words[u], C.words[w]), Gx=Gx)[0]
                cert = pc[(u, w)]
                if cert is None:
                    okall = False
                    orc.cache[(u, w)] = True
                    break
                pairs.append(cert)
            if okall:
                break
        rec = {'label': lab, 'G': CG.enc_herm(Gx), 'eig': np.linalg.eigvalsh(Gf).tolist(),
               'unexcludable_numerical': n_unexc, 'anticlique_numerical': len(best)}
        if okall and len(best) >= 2:
            rec.update({'anticlique': sorted(best), 'words': [list(map(int, C.words[w])) for w in sorted(best)],
                        'pairs': pairs, 'lower_bound_settings': len(best)})
        else:
            rec['lower_bound_settings'] = None
        out['points'].append(rec)
        print(lab, 'eig', np.round(rec['eig'], 4), 'unexc', n_unexc, 'anticlique', len(best), 'certified', okall,
              '%.0fs' % (time.time() - t0), flush=True)
    lbs = [p.get('lower_bound_settings') for p in out['points']]
    out['min_lower_bound_over_points'] = min([x for x in lbs if x is not None], default=None)
    out['n_points'] = len(out['points'])
    out['n_certified_points'] = sum(1 for x in lbs if x is not None)
    out['time'] = round(time.time() - t0, 1)
    json.dump(out, open(os.path.join(CM.HERE, 'certs', 'pointsG_%s.json' % args.tag), 'w'))
    print(json.dumps({k: out[k] for k in ('name', 'n_points', 'n_certified_points', 'min_lower_bound_over_points', 'time')}))


if __name__ == '__main__':
    main()
