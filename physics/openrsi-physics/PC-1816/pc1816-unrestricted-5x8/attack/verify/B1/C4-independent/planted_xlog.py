#!/usr/bin/env python3
"""Coverage add-on for planted.py: verify EVERY firing of the common-perpendicular
rule X (not only first derivations), split by j = 0 / j != 0 and by the kind of
independence witness, exactly in the planted realization.
usage: planted_xlog.py SEED_START N OUT.json
"""
import json
import sys
from collections import Counter
from mpc_closure import closure
import planted as pl

L = pl.L


def run(seed):
    K, settings, kind, real, ac = pl.build(seed)
    P = len(settings)
    verts = [(x, i) for x in range(P) for i in range(3)]
    vec = {(x, i): settings[x][i] for x in range(P) for i in range(3)}
    edges = [[list(verts[s]), list(verts[t])] for s in range(len(verts)) for t in range(s + 1, len(verts))
             if pl.hdot(vec[verts[s]], vec[verts[t]]) == pl.Z]
    coincident = any(pl.parallel(vec[verts[s]], vec[verts[t]]) for s in range(len(verts))
                     for t in range(s + 1, len(verts)) if verts[s][0] != verts[t][0])
    Ka = pl.adj(K)

    def powv(v, e):
        cur = vec[v]
        M = K if e > 0 else Ka
        for _ in range(abs(e)):
            cur = pl.reduce_vec(pl.matvec(M, cur))
        return cur

    cnt = Counter()
    bad = []
    modes = [False] if coincident else [False, True]
    for distinct in modes:
        log = []
        closure(P, edges, L=L, distinct=distinct, stop_early=False, log=log)
        for kind_, a, d, e, why in log:
            j = why[2][3] - why[1][3]
            wit = 'distinct_j0' if why[-1] == ('DISTINCT_J0',) else 'orth_witness'
            key = ('distinct' if distinct else 'coincident', 'j0' if j == 0 else 'jnonzero', wit)
            ok = pl.parallel(vec[verts[a]], powv(verts[d], e))
            cnt['|'.join(key)] += 1
            if not ok:
                bad.append([seed, list(key), str(verts[a]), str(verts[d]), e])
    return cnt, bad


if __name__ == '__main__':
    s0, n, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    tot = Counter()
    bads = []
    for seed in range(s0, s0 + n):
        c, b = run(seed)
        tot.update(c)
        bads.extend(b)
    json.dump({'seeds': [s0, s0 + n], 'firings_checked': dict(tot), 'false_conclusions': bads},
              open(outp, 'w'), indent=1)
    print(dict(tot), 'false:', len(bads))
