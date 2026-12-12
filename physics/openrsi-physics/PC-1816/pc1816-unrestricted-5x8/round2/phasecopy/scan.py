#!/usr/bin/env python3
"""Step 2/3 of track Z for every class of data/z6c_classes.json:
  * words not excludable at G = I (single-word cone SOCP, fastcone; status
    'unknown' counts as excludable, so only confident infeasibility is dead);
  * W (marginals at which every word is excludable) by cutting planes:
    maximise lambda_min(G) over the words collected so far (CVXPY/Clarabel),
    check all words at the optimiser with the fast cone, add violated words,
    repeat.  Relaxation infeasible => W empty.  No violated word => the
    optimiser lies in W (W nonempty, its max lambda_min found).
All numerical.  Usage: scan.py PART NPARTS [--only m7new|all]
Appends to data/scan_<part>.jsonl.
"""
import argparse
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import fastcone as FCN  # noqa: E402
from evaluator import Config  # noqa: E402
import wset  # noqa: E402


def lmin_on(al, C, words_idx):
    return wset.max_lmin(al, words=[C.words[w] for w in words_idx])


def check_at(C, G):
    cone = FCN.FastCone(C, G)
    return [w for w in range(len(C.words)) if not FCN.word_planes_feasible(cone, w)]


def W_cutting(al, C, start, max_rounds=40, add_per_round=60, max_words=900):
    S = list(dict.fromkeys(start))
    hist = []
    for rnd in range(max_rounds):
        wr = lmin_on(al, C, S)
        st = wr.get('status')
        hist.append({'round': rnd, 'n_words': len(S), 'status': st, 'tmax': wr.get('tmax')})
        if st not in ('optimal', 'optimal_inaccurate'):
            return {'W': 'empty', 'status': st, 'words_used': len(S), 'hist': hist, 'cut_words': S}
        G = np.array([[complex(*z) for z in row] for row in wr['G']])
        G = 3 * G / np.trace(G).real
        viol = check_at(C, G)
        hist[-1]['violated'] = len(viol)
        if not viol:
            return {'W': 'nonempty', 'tmax': wr['tmax'], 'eig': wr['eig'], 'G': wr['G'],
                    'amp_ratio_s3_s1': wr.get('amp_ratio_s3_s1'), 'words_used': len(S), 'hist': hist,
                    'dist_from_I3': wr.get('dist_from_I3')}
        new = [w for w in viol if w not in S]
        if not new:
            return {'W': 'undecided (violations already in set: numerical edge)', 'tmax': wr['tmax'], 'eig': wr['eig'],
                    'G': wr['G'], 'words_used': len(S), 'hist': hist}
        rng = np.random.default_rng(rnd)
        if len(new) > add_per_round:
            new = list(rng.choice(new, add_per_round, replace=False))
        S += [int(w) for w in new]
        if len(S) > max_words:
            break
    return {'W': 'undecided (round/word cap)', 'words_used': len(S), 'hist': hist}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('part', type=int)
    ap.add_argument('nparts', type=int)
    ap.add_argument('--only', default='all')
    args = ap.parse_args()
    classes = json.load(open(os.path.join(CM.HERE, 'data', 'z6c_classes.json')))
    seeds = CM.load_seeds()
    # order: target class, new m=7 classes, then everything else
    def prio(c):
        new = not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv']
        return (0 if 'eis21_24:Z6c_13_o6' in c['members'] else 1, 0 if (new and c['m'] == 7) else 1, c['class'])
    todo = sorted(classes, key=prio)
    if args.only == 'm7new':
        todo = [c for c in todo if c['m'] == 7 and not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv']]
    todo = todo[args.part::args.nparts]
    outp = os.path.join(CM.HERE, 'data', 'scan_%d.jsonl' % args.part)
    done = set()
    if os.path.exists(outp):
        done = {json.loads(l)['class'] for l in open(outp) if l.strip()}
    for c in todo:
        if c['class'] in done:
            continue
        t0 = time.time()
        a, b = c['gen']
        al = CM.distinct_bases(CM.z6c_config(CM.seed_matrix(seeds[c['seed']]), a, b))
        C = Config(al)
        rec = {'class': c['class'], 'rep': c['rep'], 'm': C.m, 'words': len(C.words), 'target_T': 44 // C.m}
        bad = check_at(C, None)
        rec['unexcludable_at_I'] = len(bad)
        rec['bad_words_sample'] = [list(C.words[w]) for w in bad[:20]]
        rec['t_excl'] = round(time.time() - t0, 1)
        if bad:
            rng = np.random.default_rng(0)
            start = bad if len(bad) <= 60 else list(rng.choice(bad, 60, replace=False))
            rec['W_cut'] = W_cutting(al, C, [int(w) for w in start])
        else:
            rec['alive_at_I'] = True
        rec['time'] = round(time.time() - t0, 1)
        with open(outp, 'a') as f:
            f.write(json.dumps(rec, default=float) + '\n')
        print(c['class'], c['rep'], 'm', C.m, 'unexc', len(bad), rec.get('W_cut', {}).get('W'),
              rec.get('W_cut', {}).get('tmax'), '%.1fs' % rec['time'], flush=True)


if __name__ == '__main__':
    main()
