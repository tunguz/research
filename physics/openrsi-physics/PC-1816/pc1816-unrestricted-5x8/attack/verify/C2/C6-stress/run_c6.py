#!/usr/bin/env python3
"""Stress test of claim C6 (track C2) on all 331 E57 six-basis orbit reps.

Per representative:
  * exact (Eisenstein-integer) conservative candidate masks (c6lib), compared
    with the track's search/evaluator masks (maximal-mask sets must agree);
  * packing-LP value and an EXACT rational dual lower bound on the cover number;
  * CaDiCaL SAT: cover with <= 8 (all reps), <= 10 (reps whose exact LP bound
    does not already exceed 10), <= 9 restricted to explicit (non-free) masks
    for reps with claimed minimum 9;
  * max coverage by 6 masks (HiGHS MILP, mip_rel_gap 0, status recorded).
Writes one JSON line per representative (resumable).
"""
import argparse
import json
import os
import sys
import time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, HERE)

R = B = None


def init():
    global R, B
    import eis
    R, B = eis.e57_library()


def track_masks(idx):
    sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))
    import warnings
    warnings.filterwarnings('ignore')
    from common import Config, alice_from, projective_masks, maximal_masks
    C = Config(alice_from('e57', idx))
    ms, st = projective_masks(C, realizable=False)
    return set(maximal_masks(list(ms)))


def evaluate(idx):
    import c6lib as L
    t = time.time()
    mm, masks, S, dirs, slots = L.config_masks(R, B, idx, return_kinds=True)
    nb = 3 ** len(idx)
    rec = {'idx': list(idx), 'nmax': len(mm), 'nspecial': len(S), 'ndirs': len(dirs)}
    try:
        tm = track_masks(idx)
        rec['masks_equal_track'] = (set(mm) == tm)
        if set(mm) != tm:
            rec['only_mine'] = len(set(mm) - tm); rec['only_track'] = len(tm - set(mm))
    except Exception as e:                                   # pragma: no cover
        rec['masks_equal_track'] = 'error: %r' % e
    lpv, cert = L.lp_dual_certificate(mm, nb)
    rec['lp'] = lpv
    rec['cert_num'] = cert.numerator; rec['cert_den'] = cert.denominator
    rec['cert_float'] = float(cert)
    if cert <= 8:
        ok8, _ = L.sat_cover(mm, nb, 8)
        rec['sat_le8'] = ok8
    else:
        rec['sat_le8'] = 'skipped: exact LP bound > 8'
    if cert <= 10:
        ok10, ch10 = L.sat_cover(mm, nb, 10)
        rec['sat_le10'] = ok10
        ok9, ch9 = L.sat_cover(mm, nb, 9)
        rec['sat_le9'] = ok9
        expl = [m for m in mm if masks[m][0] != 'v']
        okr, chr_ = L.sat_cover(expl, nb, 9)
        rec['sat_le9_explicit'] = okr
        if okr:
            rec['cover9_explicit'] = [str(expl[j]) for j in chr_]
            rec['cover9_kinds'] = [masks[expl[j]][0] for j in chr_]
    cov, ch, st = L.milp_maxcov(mm, nb, 6, time_limit=240)
    rec['maxcov6'] = cov; rec['surv6'] = None if cov is None else nb - cov; rec['maxcov6_status'] = st
    rec['time'] = time.time() - t
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--out', default=os.path.join(HERE, 'results', 'c6_reps.jsonl'))
    ap.add_argument('--order', default='hard_first')
    args = ap.parse_args()
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    reps = json.load(open(os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results', 'e57_six_reps.json')))['reps']
    track = {tuple(json.loads(l)['idx']): json.loads(l) for l in
             open(os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results', 'e57_six.jsonl'))}
    # interesting ones first: low claimed min / low claimed survivors / low LP
    reps.sort(key=lambda r: (track[tuple(r)]['min_cons'], track[tuple(r)]['surv6_cons']))
    done = set()
    if os.path.exists(args.out):
        for l in open(args.out):
            done.add(tuple(json.loads(l)['idx']))
    todo = [tuple(r) for r in reps if tuple(r) not in done]
    print('todo', len(todo), flush=True)
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs, initializer=init) as P:
        for n, rec in enumerate(P.imap(evaluate, todo, chunksize=1)):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), rec['idx'], 'eq', rec['masks_equal_track'],
                  'lp %.4f cert %.4f' % (rec['lp'], rec['cert_float']), 'sat8', rec['sat_le8'],
                  'sat10', rec.get('sat_le10'), 'sat9x', rec.get('sat_le9_explicit'),
                  'surv6', rec['surv6'], rec['maxcov6_status'], '%.1fs' % rec['time'], flush=True)
    print('done %.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
