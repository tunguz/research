#!/usr/bin/env python3
"""Step 3 of the independent re-check of claim C2: produce MY OWN exact
certificates (not the track's) with a different solver and formulation.

Numerics (different from the track: SCS instead of Clarabel, 3x3 projector
LMIs instead of SVD-based 2x2 compressions, no in-SDP margin):
    t* = min tr H  s.t.  Sym(Pi_x H Pi_x) >= 0 (all rays x of the word),  -I <= H <= I.
Alive (excludable) word => t* = 0 exactly (tr H >= 0 for every feasible H);
dead word => t* < 0.  For t* < 0 put H' = H + (|t*|/6) I (tr H' = t*/2 < 0 and
compressions >= |t*|/6 - solver error), round to Q(sqrt d) and verify exactly
with exactlib.check_cert (principal minors of P H' P).

Modes:
  hint   : for every claimed configuration, try first the word the track named
           (input only); if that fails, scan all words.
  nohint : scan words in a seeded random order, ignoring the track's word; stop
           at the first word with an exact certificate.
Usage: own_certs.py MODE OUT.jsonl [--sample N] [--procs 2]"""
import argparse
import json
import os
import random
import sys
import time
import itertools
import warnings
from fractions import Fraction as Fr
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
RES = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')
sys.path.insert(0, HERE)

import numpy as np   # noqa: E402

LIBS = {}


def get_lib(name):
    from exactlib import Lib
    if name not in LIBS:
        LIBS[name] = Lib(name)
    return LIBS[name]


def sdp(rays_c):
    import cvxpy as cp
    H = cp.Variable((3, 3), hermitian=True)
    cons = [H << np.eye(3), H >> -np.eye(3)]
    for r in rays_c:
        r = r / np.linalg.norm(r)
        Pi = np.eye(3) - np.outer(r, r.conj())
        S = Pi @ H @ Pi
        cons.append((S + S.H) / 2 >> 0)
    p = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    try:
        p.solve(solver=cp.SCS, eps_abs=1e-9, eps_rel=1e-9, max_iters=200000)
    except Exception:
        return None, None
    if H.value is None:
        return None, None
    return H.value, float(np.real(np.trace(H.value)))


def round_H(Hn, d, DEN):
    from exactlib import Q
    s = (-d) ** 0.5
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        H[i][i] = Q(Fr(round(Hn[i, i].real * DEN), DEN), 0, d)
        for j in range(i + 1, 3):
            z = Hn[i, j]
            H[i][j] = Q(Fr(round(z.real * DEN), DEN), Fr(round(z.imag / s * DEN), DEN), d)
            H[j][i] = H[i][j].conj()
    return H


def certify_word(L, rays_e):
    from exactlib import check_cert
    rays_c = [np.array([x.to_c() for x in r]) for r in rays_e]
    Hn, t = sdp(rays_c)
    if Hn is None:
        return None, t
    if t > -1e-7:
        return None, t
    for frac in (6.0, 4.0, 10.0):
        Hs = Hn + (abs(t) / frac) * np.eye(3)
        for DEN in (10 ** 6, 10 ** 9, 10 ** 12):
            H = round_H(Hs, L.d, DEN)
            ok, info = check_cert(H, rays_e, L.d)
            if ok:
                return {'trace': str(info), 'H': [[[str(H[i][j].a), str(H[i][j].b)] for j in range(3)] for i in range(3)],
                        'field': 'Q(sqrt(%d)) entries a + b*sqrt(%d)' % (L.d, L.d), 'sdp_t': t}, t
    return None, t


def job(arg):
    warnings.filterwarnings('ignore')
    mode, lib, idx, hint, seed = arg
    L = get_lib(lib)
    t0 = time.time()
    words = list(itertools.product(range(3), repeat=len(idx)))
    if mode == 'hint' and hint is not None:
        order = [tuple(hint)] + [w for w in words if w != tuple(hint)]
    else:
        rng = random.Random(seed)
        order = words[:]
        rng.shuffle(order)
    tried = 0
    sdp_alive = 0
    for w in order:
        rays_e = [L.rays[L.bases[b][k]] for b, k in zip(idx, w)]
        cert, t = certify_word(L, rays_e)
        tried += 1
        if cert is not None:
            return {'mode': mode, 'lib': lib, 'idx': list(idx), 'word': list(w), 'hint_word': hint,
                    'same_as_hint': hint is not None and list(w) == list(hint),
                    'certificate': cert, 'words_tried': tried, 'words_numerically_alive_before': sdp_alive,
                    'time': time.time() - t0}
        if t is not None and t > -1e-7:
            sdp_alive += 1
        if mode == 'hint' and tried >= 60:
            break
    return {'mode': mode, 'lib': lib, 'idx': list(idx), 'word': None, 'hint_word': hint, 'words_tried': tried,
            'words_numerically_alive_before': sdp_alive, 'time': time.time() - t0}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['hint', 'nohint'])
    ap.add_argument('out')
    ap.add_argument('--sample', type=int, default=0)
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--seed', type=int, default=12345)
    args = ap.parse_args()
    recs6 = json.load(open(os.path.join(RES, 'exact_dead_words.json')))
    recs5 = [json.loads(l) for l in open(os.path.join(RES, 'exact_dead5.jsonl')) if l.strip()]
    jobs = [(args.mode, 'e57', tuple(r['idx']), (r['certified_word'] or {}).get('word'), args.seed + n)
            for n, r in enumerate(recs6)]
    jobs += [(args.mode, r['lib'], tuple(r['idx']), (r['certified_word'] or {}).get('word'), args.seed + 1000 + n)
             for n, r in enumerate(recs5)]
    if args.sample:
        rng = random.Random(args.seed)
        six = [j for j in jobs if len(j[2]) == 6]
        five = [j for j in jobs if len(j[2]) == 5]
        jobs = six + rng.sample(five, min(args.sample, len(five)))
    done = set()
    if os.path.exists(args.out):
        for line in open(args.out):
            r = json.loads(line)
            done.add((r['lib'], tuple(r['idx'])))
    todo = [j for j in jobs if (j[1], j[2]) not in done]
    print('jobs', len(jobs), 'todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs) as P:
        for n, r in enumerate(P.imap_unordered(job, todo, chunksize=2)):
            f.write(json.dumps(r) + '\n')
            f.flush()
            if n % 50 == 0 or r['word'] is None:
                print(n, '%.0fs' % (time.time() - t), r['lib'], r['idx'],
                      'CERT word %s (tried %d)' % (r['word'], r['words_tried']) if r['word'] is not None
                      else 'NO CERT (tried %d)' % r['words_tried'], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
