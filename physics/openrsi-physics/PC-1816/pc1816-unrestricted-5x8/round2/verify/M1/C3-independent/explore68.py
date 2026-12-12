#!/usr/bin/env python3
"""Verifier C3 (exploratory, numerical): provisional block 68 turned out to be realizable in the admissible region,
so graphs containing it were excluded by an unsound block.  Explore them: 5x8 formula (graph_sat + closure, NO lex
so that a fixed image can be forced), force the identity image of block 68, block lazily every image of every
other exact/provisional block (own embedder), then for each image-free model compute a minimal covering edge set
S (own greedy deletion keeping the cover of all 243 words with the model's Bob groups) and test S numerically
(own trf realizer, box ratio <= 676).  Each tested S is then forbidden (exploration bookkeeping only).
usage: explore68.py SECONDS"""
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sat_recheck as SR
import num_recheck as N

T0 = time.time()


def log(m):
    print(f'[{time.time() - T0:6.1f}s] {m}', flush=True)


def minimal_cover(edges, groups, P=5):
    cur = list(edges)
    need = set()
    for g in groups:
        g = [tuple(w) for w in g]
        if len(g) >= 2:
            for a in range(len(g)):
                for b in range(a + 1, len(g)):
                    need.add(SR.canon(g[a], g[b]))
    for e in list(cur):
        if e in need:
            continue
        trial = [f for f in cur if f != e]
        if not SR.cover_check(trial, groups, P):
            cur = trial
    return cur


def main():
    from pysat.solvers import Solver
    import graph_sat as GS
    import closure_enc as CE
    tl = float(sys.argv[1]) if len(sys.argv) > 1 else 480
    st = json.load(open(os.path.join(N.TRACK, 'state_5x8_final.json')))
    P, B = 5, 8
    cnf, ids, V, cross = GS.build(P, B, None, True, False)

    def ev(u, v):
        u, v = SR.canon(u, v)
        return ids.id(('e', u, v))

    clauses = [list(c) for c in cnf.clauses]
    for name, cl in CE.Enc(P, ev, ids, 3, 2, 2, distinct=True).clauses().items():
        clauses += cl
    core68 = SR.core_edges(st['provisional'][68]['blocked'])
    for e in core68:
        clauses.append([ev(*e)])
    cores = [('exact', k, SR.core_edges(C)) for k, C in enumerate(st['cores'])]
    cores += [('prov', k, SR.core_edges(p['blocked'])) for k, p in enumerate(st['provisional']) if k != 68]
    evar = {SR.canon(u, v): ev(u, v) for u, v in cross}
    s = Solver(name='glucose4', bootstrap_with=clauses)
    tested = []
    nsat = 0
    while time.time() - T0 < tl:
        ok = s.solve()
        nsat += 1
        if not ok:
            log('UNSAT: no further image-free model containing block 68')
            break
        model = s.get_model()
        ms = set(l for l in model if l > 0)
        gedges = sorted(e for e, var in evar.items() if var in ms)
        gset = set(gedges)
        newcl = []
        for kind, k, ce in cores:
            for img in SR.images_in_graph(ce, gset, P):
                newcl.append([-evar[e] for e in img])
        if newcl:
            for c in newcl:
                s.add_clause(c)
            continue
        groups = []
        for obj, var in ids.obj2id.items():
            if isinstance(obj, tuple) and obj and obj[0] in ('g1', 'g2', 'g3') and var in ms:
                groups.append([tuple(w) for w in obj[1:]])
        S = minimal_cover(gedges, groups, P)
        contains68 = set(core68) <= set(S)
        t1 = time.time()
        okr, best = N.test(S, 16, 500001, np.log(676.0) / 2)
        rec = {'model_edges': len(gedges), 'S_edges': len(S), 'S_contains_block68': contains68,
               'realizable': okr, 'best_maxres': best[0] if best else None, 'ratio': best[3] if best else None,
               'seconds': round(time.time() - t1, 1), 'S': [[list(u), list(v)] for u, v in S],
               'groups': [[list(w) for w in g] for g in groups]}
        tested.append(rec)
        log(f'candidate {len(tested)}: model {len(gedges)} edges, S {len(S)} edges (contains 68: {contains68}), '
            f'realizable {okr}, best {rec["best_maxres"]:.2e} ratio {rec["ratio"]:.1f}')
        json.dump({'sat_calls': nsat, 'tested': tested}, open(os.path.join(HERE, 'explore68.json'), 'w'), indent=1)
        if okr:
            log('REALIZABLE CANDIDATE (numerical) - stop')
            break
        s.add_clause([-evar[e] for e in S])
    json.dump({'sat_calls': nsat, 'tested': tested, 'seconds': round(time.time() - T0, 1)},
              open(os.path.join(HERE, 'explore68.json'), 'w'), indent=1)
    log(f'done: {len(tested)} candidates tested, {sum(r["realizable"] for r in tested)} realizable')


if __name__ == '__main__':
    main()
