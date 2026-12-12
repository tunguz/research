#!/usr/bin/env python3
"""C6-coverage: are any of the 1,093 branch cores duplicates of each other up to relabelling (which would
mean a SAT model contained an already-blocked core image, i.e. a blocking/embedding bug), or does any
later core CONTAIN an image of an earlier core (the later candidate should then have been blocked)?
Method: for every ordered pair (earlier A, later B) with |E_A|<=|E_B|, |C_A|<=|C_B|, |N_A|<=|N_B| and
settings(A) <= settings(B), search a relabelling mapping E_A into E_B, C_A into C_B and N_A into N_B
(strict, own backtracking).  Equal sizes + a map = isomorphic duplicate.
usage: dup_check.py OUT.json"""
import json
import os
import sys
import time

T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'


def load():
    st = json.load(open(os.path.join(T, 'runs/P5B8_branchC_final.json')))
    out = []
    for c in st['cores']:
        d = {k: [tuple(sorted((tuple(p[0]), tuple(p[1])))) for p in c[k]] for k in ('E', 'C', 'N')}
        d['S'] = sorted({w[0] for k in ('E', 'C', 'N') for p in d[k] for w in p})
        d['sets'] = {k: {frozenset(p) for p in d[k]} for k in ('E', 'C', 'N')}
        out.append(d)
    return out, st['core_info']


def contains(A, B):
    """relabelling f (injective on settings, bijective outcome maps) with f(A_k) subset of B_k for k in E, C, N."""
    lits = [(k, p) for k in ('E', 'C', 'N') for p in A[k]]
    verts = sorted({w for _, p in lits for w in p})
    nb = {v: [] for v in verts}
    for k, (a, b) in lits:
        nb[a].append((k, b))
        nb[b].append((k, a))
    order, placed = [], set()
    while len(order) < len(verts):
        v = max((w for w in verts if w not in placed), key=lambda q: (sum(1 for _, r in nb[q] if r in placed), len(nb[q])))
        order.append(v)
        placed.add(v)
    Bverts = sorted({w for k in ('E', 'C', 'N') for p in B[k] for w in p})
    vm, sm, used, sused = {}, {}, set(), set()

    def rec(i):
        if i == len(order):
            return True
        c = order[i]
        cands = [w for w in Bverts if (w[0] == sm[c[0]] if c[0] in sm else w[0] not in sused)]
        for t in cands:
            if t in used:
                continue
            good = True
            for k, r in nb[c]:
                if r in vm and frozenset((t, vm[r])) not in B['sets'][k]:
                    good = False
                    break
            if not good:
                continue
            vm[c] = t
            used.add(t)
            new = c[0] not in sm
            if new:
                sm[c[0]] = t[0]
                sused.add(t[0])
            if rec(i + 1):
                return True
            del vm[c]
            used.discard(t)
            if new:
                del sm[c[0]]
                sused.discard(t[0])
        return False
    return rec(0)


def main():
    cores, info = load()
    t0 = time.time()
    dups, contained = [], []
    npairs = 0
    for j in range(len(cores)):
        B = cores[j]
        for i in range(j):
            A = cores[i]
            if len(A['E']) > len(B['E']) or len(A['C']) > len(B['C']) or len(A['N']) > len(B['N']) or len(A['S']) > len(B['S']):
                continue
            npairs += 1
            if contains(A, B):
                rec = {'earlier': i, 'later': j, 'sizes_A': [len(A['E']), len(A['C']), len(A['N'])],
                       'sizes_B': [len(B['E']), len(B['C']), len(B['N'])],
                       'it_A': info[i].get('it'), 'it_B': info[j].get('it'), 'how_B': info[j].get('how')}
                if rec['sizes_A'] == rec['sizes_B']:
                    dups.append(rec)
                else:
                    contained.append(rec)
        if j % 100 == 0:
            print(f'[{time.time()-t0:.0f}s] j={j} pairs={npairs} dups={len(dups)} contained={len(contained)}', flush=True)
    res = {'pairs_tested': npairs, 'duplicates_up_to_relabelling': dups, 'later_contains_earlier': contained,
           'elapsed': round(time.time() - t0, 1)}
    json.dump(res, open(sys.argv[1], 'w'), indent=1)
    print(json.dumps({'pairs_tested': npairs, 'n_dups': len(dups), 'n_contained': len(contained)}), flush=True)


if __name__ == '__main__':
    main()
