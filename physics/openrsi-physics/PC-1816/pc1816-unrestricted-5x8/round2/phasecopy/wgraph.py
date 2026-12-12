#!/usr/bin/env python3
"""W-uniform incompatibility graph on candidate words (the words of the exact
anticliques at the W sample points, most frequent first), with exact pairW
certificates for W-incompatible pairs (do_pairsW.w_test_pair + cert_gen).
  wgraph.py SEED A B --tag TAG --top N --part P --nparts K   -> data/wgraph_<tag>_<P>.json
  wgraph.py SEED A B --tag TAG --combine                     -> certs/pairsW_<tag>.json if a clique >= 2
"""
import argparse
import collections
import glob
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402
import cert_gen as CG  # noqa: E402
import do_pairsW as DW  # noqa: E402
from evaluator import Config  # noqa: E402

warnings.filterwarnings('ignore')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int)
    ap.add_argument('a', type=int)
    ap.add_argument('b', type=int)
    ap.add_argument('--tag', required=True)
    ap.add_argument('--top', type=int, default=25)
    ap.add_argument('--part', type=int, default=0)
    ap.add_argument('--nparts', type=int, default=1)
    ap.add_argument('--minutes', type=float, default=12)
    ap.add_argument('--combine', action='store_true')
    ap.add_argument('--round', type=int, default=0)
    args = ap.parse_args()
    t0 = time.time()
    EC = CG.ExactClass(args.seed, (args.a, args.b))
    C = Config(EC.al)
    widx = {tuple(w): i for i, w in enumerate(C.words)}
    P = json.load(open(os.path.join(CM.HERE, 'certs', 'pointsG_%s.json' % args.tag)))
    freq = collections.Counter()
    for p in P['points']:
        for w in p.get('anticlique', []) or []:
            freq[w] += 1
    cand = [w for w, _ in freq.most_common(args.top)]
    pairs = list(itertools.combinations(sorted(cand), 2))
    if args.combine:
        res = {}
        for f in glob.glob(os.path.join(CM.HERE, 'data', 'wgraph_%s_*.json' % args.tag)):
            for k, v in json.load(open(f))['pairs'].items():
                res[tuple(map(int, k.split(',')))] = v
        inc = {k for k, v in res.items() if v.get('cert')}
        adj = {w: set() for w in cand}
        for u, v in inc:
            adj[u].add(v)
            adj[v].add(u)
        best = []

        def rec(R, P_):
            nonlocal best
            if len(R) > len(best):
                best = list(R)
            for i, v in enumerate(P_):
                if len(R) + len(P_) - i <= len(best):
                    return
                rec(R + [v], [u for u in P_[i + 1:] if u in adj[v]])
        rec([], sorted(cand, key=lambda w: -len(adj[w])))
        print('pairs tested', len(res), 'W-incompatible', len(inc), 'max clique', len(best), best)
        if len(best) >= 2:
            srt = sorted(best)
            out = {'kind': 'pairW', 'name': P.get('name'), **CG.class_header(EC), 'anticlique': srt,
                   'words': [list(map(int, C.words[x])) for x in srt],
                   'pairs': [res[(u, v)]['cert'] for u, v in itertools.combinations(srt, 2)],
                   'lower_bound_settings': len(srt)}
            old = os.path.join(CM.HERE, 'certs', 'pairsW_%s.json' % args.tag)
            if not os.path.exists(old) or json.load(open(old)).get('lower_bound_settings', 0) < len(srt):
                json.dump(out, open(old, 'w'))
        return
    done = set()
    for f in glob.glob(os.path.join(CM.HERE, 'data', 'wgraph_%s_*.json' % args.tag)):
        done |= set(json.load(open(f))['pairs'].keys())
    pairs = [pq for pq in pairs if '%d,%d' % pq not in done]
    mine = pairs[args.part::args.nparts]
    rng = np.random.default_rng(args.part + 10 * args.round)
    out = {'tag': args.tag, 'candidates': cand, 'pairs': {}}
    outp = os.path.join(CM.HERE, 'data', 'wgraph_%s_%s.json' % (args.tag, str(args.part) if not args.round else 'r%dp%d' % (args.round, args.part)))
    for u, v in mine:
        if time.time() - t0 > args.minutes * 60:
            break
        pw = (C.words[u], C.words[v])
        r, S, rounds = DW.w_test_pair(EC, C, pw, [], rng)
        rec = {'result': r, 'rounds': rounds}
        if r is True:
            cert, info = CG.certify(EC, [C.words[x] for x in S], pair_words=pw, at_I=False)
            rec['cert'] = cert
        out['pairs']['%d,%d' % (u, v)] = rec
        json.dump(out, open(outp, 'w'))
    print('part', args.part, 'tested', len(out['pairs']), 'of', len(mine), '%.0fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
