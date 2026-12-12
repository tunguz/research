#!/usr/bin/env python3
"""Independent clique lower bound at a point: candidate words = the N heaviest
words of the CG dual (mu_support) of a cg_point.py record; pairwise
incompatibility by the independent dual-separator test (indep.py).
Usage: point_clique_indep.py result.jsonl label N [outname]"""
import json
import os
import sys
import time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from indep import Indep, dual_sep, load_kit_alice  # noqa: E402
from near_dirs import bitset_clique  # noqa: E402


def main():
    fn, lab, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
    outname = sys.argv[4] if len(sys.argv) > 4 else 'clique_indep_%s.json' % lab
    C = load_kit_alice()
    I = Indep(C.alice)
    rec = [json.loads(l) for l in open(fn) if json.loads(l)['label'] == lab][-1]
    G = np.array([[complex(*z) for z in row] for row in rec['G']])
    G = G / np.trace(G).real
    mu = sorted(rec['mu_support'], key=lambda x: -x[1])
    words = sorted(int(w) for w, m in mu[:N])
    n = len(words)
    t0 = time.time()
    adj = [[False] * n for _ in range(n)]
    certs = {}
    for a in range(n):
        for b in range(a + 1, n):
            Ls, Ps = I.pair_gens(words[a], words[b])
            Lr, Pb = I.gens_rows(Ls, Ps)
            st, val, cert, delta, z = dual_sep(Lr, Pb, G)
            certs[(a, b)] = cert
            if cert < -1e-9:
                adj[a][b] = adj[b][a] = True
    tpair = time.time() - t0
    best, complete = bitset_clique(n, adj, tlim_s=180)
    margins = [-certs[(min(a, b), max(a, b))] for i, a in enumerate(best) for b in best[i + 1:]]
    res = {'label': lab, 'eig': np.linalg.eigvalsh(G).tolist(), 'n_candidates': n, 'lp_final': rec.get('lp_final'),
           'complete_cg': rec.get('complete'), 'int_upper': rec.get('int_upper'), 'max_clique': len(best),
           'clique_search_complete': complete, 'clique_words': [words[i] for i in best],
           'clique_min_margin': min(margins) if margins else None, 'pair_time': round(tpair, 1),
           'total_time': round(time.time() - t0, 1)}
    print(res, flush=True)
    json.dump(res, open(os.path.join(HERE, outname), 'w'), indent=1)


if __name__ == '__main__':
    main()
