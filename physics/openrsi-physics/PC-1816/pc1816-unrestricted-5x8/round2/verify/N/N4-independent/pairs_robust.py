#!/usr/bin/env python3
"""Verifier N4 (numerical): an independent ROBUST lower bound for e57 [0,10,11,12,16]
over all of W.  Find K words pairwise NOT co-excludable by one Bob POVM at any G in
an outer box B of W (Gell-Mann supports from my wshape run, +1e-6 slack, plus G >= 0,
tr G = 1).  Then every Bob setting at every G in W excludes at most one of them, so
the fractional cover is >= K at every state with this Alice configuration.

Pair cone (own construction): C({w,w'}) = cone{v v^dag : v special line orthogonal to
some ray of w and some ray of w'} + sum_{a common ray of w, w'} PSD(a^perp); special
lines = conj(a x b) for ALL pairs of distinct rays, same setting included (deduplicated),
as in round one's evaluator.Config.special_lines.
Words: max independent set (HiGHS MILP) w.r.t. the pairs found co-excludable on B.
Usage: python -B pairs_robust.py OUT.json"""
import itertools
import json
import os
import sys
import time

os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
import cvxpy as cp
from scipy.optimize import milp, LinearConstraint, Bounds

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_check as E  # noqa: E402
from wshape import perp_basis, gellmann  # noqa: E402

LIB, IDX = 'e57', [0, 10, 11, 12, 16]
TOL = 1e-9


def main():
    out = sys.argv[1]
    t0 = time.time()
    rays, bases = E.library(LIB)
    al = [[np.array([E.cfloat(x) for x in rays[k]]) for k in bases[b]] for b in IDX]
    al = [[a / np.linalg.norm(a) for a in B] for B in al]
    m = len(IDX)
    words = list(itertools.product(range(3), repeat=m))
    # special lines
    lines = []
    for x in range(m):
        for y in range(x, m):          # same-setting pairs included (their perpendicular is the third ray)
            for a in al[x]:
                for b in al[y]:
                    if a is b:
                        continue
                    v = np.conj(np.cross(a, b))
                    n = np.linalg.norm(v)
                    if n < 1e-9:
                        continue
                    v = v / n
                    if not any(abs(abs(np.vdot(v, u)) - 1) < 1e-9 for u in lines):
                        lines.append(v)
    hit = np.zeros((len(lines), len(words)), bool)
    for li, v in enumerate(lines):
        for wi, w in enumerate(words):
            hit[li, wi] = any(abs(np.vdot(al[x][w[x]], v)) < TOL for x in range(m))
    sh = json.load(open(os.path.join(HERE, 'wshape_e57_0-10-11-12-16_CLARABEL.json')))
    sup = {(s['gm'], s['sign']): s['support'] for s in sh['supports']}
    GM = gellmann()
    Uc = {}

    def U(x, o):
        if (x, o) not in Uc:
            Uc[(x, o)] = perp_basis(al[x][o])
        return Uc[(x, o)]

    def pair_feasible(i, j):
        w, w2 = words[i], words[j]
        L = [lines[l] for l in range(len(lines)) if hit[l, i] and hit[l, j]]
        common = [x for x in range(m) if w[x] == w2[x]]
        G = cp.Variable((3, 3), hermitian=True)
        cons = [G >> 0, cp.real(cp.trace(G)) == 1]
        for k in range(8):
            cons += [cp.real(cp.trace(GM[k] @ G)) <= sup[(k, 1)] + 1e-6,
                     -cp.real(cp.trace(GM[k] @ G)) <= sup[(k, -1)] + 1e-6]
        terms = []
        if L:
            c = cp.Variable(len(L), nonneg=True)
            terms += [c[q] * np.outer(L[q], L[q].conj()) for q in range(len(L))]
        for x in common:
            Q = cp.Variable((2, 2), hermitian=True)
            cons.append(Q >> 0)
            terms.append(U(x, w[x]) @ Q @ U(x, w[x]).conj().T)
        if not terms:
            return False, 'no generators'
        cons.append(G == sum(terms))
        prob = cp.Problem(cp.Minimize(0), cons)
        prob.solve(solver=cp.CLARABEL)
        return prob.status in ('optimal', 'optimal_inaccurate'), prob.status

    # Step 1: candidate words = max independent set w.r.t. the final master columns of
    # ROUND ONE's column generation at G = I (HiGHS MILP); Step 2 re-checks every pair on the box.
    import warnings
    warnings.filterwarnings('ignore')
    sys.path.insert(0, os.path.join(E.ROOT, 'search'))
    import library_sweep as LS
    import povm_check as PC
    LS.init(LIB)
    alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in IDX]
    val, done, cols = PC.column_generation(alice, verbose=False, return_cols=True)
    C = PC.Config(alice)
    assert [tuple(w) for w in C.words] == [tuple(w) for w in words], 'word order differs'
    n = len(words)
    A = np.array([[(c >> i) & 1 for i in range(n)] for c in cols], float)
    extra = []          # pairs found co-excludable on the box (lazy constraints)
    status_count = {}
    checked = {}
    history = []
    for rnd in range(30):
        rows = [A] + ([np.array([[1.0 if k in pq else 0.0 for k in range(n)] for pq in extra])] if extra else [])
        AA = np.vstack(rows)
        res = milp(c=-np.ones(n), constraints=[LinearConstraint(AA, -np.inf, 1)],
                   integrality=np.ones(n), bounds=Bounds(0, 1), options={'time_limit': 120})
        S = [i for i in range(n) if res.x[i] > 0.5]
        newbad = []
        for a_, b_ in itertools.combinations(S, 2):
            if (a_, b_) not in checked:
                ok, st = pair_feasible(a_, b_)
                status_count[st] = status_count.get(st, 0) + 1
                checked[(a_, b_)] = ok
            if checked[(a_, b_)]:
                newbad.append((a_, b_))
        history.append([len(S), len(newbad)])
        print('round', rnd, 'MIS', len(S), 'co-excludable pairs on box', len(newbad), '%.0fs' % (time.time() - t0), flush=True)
        if not newbad:
            break
        extra += newbad
    bad = [pq for pq, ok in checked.items() if ok and pq[0] in S and pq[1] in S]
    print('round-one CG at I:', val, done, 'columns', len(cols), 'MIS size', len(S), '%.0fs' % (time.time() - t0), flush=True)
    # greedy removal of vertices in co-excludable pairs
    S2 = list(S)
    while True:
        deg = {i: sum(1 for p_ in bad if i in p_ and p_[0] in S2 and p_[1] in S2) for i in S2}
        worst = max(deg, key=deg.get) if deg else None
        if worst is None or deg[worst] == 0:
            break
        S2.remove(worst)
    rec = {'lib': LIB, 'idx': IDX, 'n_words': n, 'n_special_lines': len(lines),
           'round_one_cg_at_I': [float(val), bool(done), len(cols)],
           'candidate_set_size': len(S), 'pair_sdps': len(checked), 'lazy_rounds': history,
           'sdp_status_counts': status_count, 'co_excludable_pairs_on_box': [[list(words[a_]), list(words[b_])] for a_, b_ in bad],
           'final_pairwise_non_co_excludable_set_size': len(S2),
           'words': [list(words[i]) for i in S2], 'time_s': time.time() - t0,
           'meaning': 'numerical: every Bob setting at every G in the outer box of W (hence in W) excludes at most one '
                      'of these words, so the fractional cover is >= their number at every state'}
    json.dump(rec, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in rec.items() if k != 'words'}), flush=True)


if __name__ == '__main__':
    main()
