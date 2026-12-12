#!/usr/bin/env python3
"""Certified (numerical) integer lower bounds at fixed points: a set of words
that are pairwise incompatible at G (no Bob setting excludes two of them,
i.e. G not in cone(elig w & elig w')) forces that many settings at G.
Candidate words: support of the restricted-LP dual from a CG run (plus its
stabiliser images).  Usage: point_clique.py cg_results.jsonl [more...] -> point_clique_b.json"""
import json, sys, time
import numpy as np
from fl_common import *

def max_clique(nbrs, order, limit_s=60):
    best = []
    t0 = time.time()
    def expand(R, P):
        nonlocal best
        if time.time() - t0 > limit_s:
            return
        if len(R) > len(best):
            best = list(R)
        if len(R) + bin(P).count('1') <= len(best):
            return
        Q = P; cols = 0
        while Q:
            cols += 1; avail = Q
            while avail:
                v = (avail & -avail).bit_length() - 1
                avail &= ~nbrs[v] & ~(1 << v); Q &= ~(1 << v)
        if len(R) + cols <= len(best):
            return
        while P:
            v = (P & -P).bit_length() - 1
            expand(R + [v], P & nbrs[v])
            P &= ~(1 << v)
            if len(R) + bin(P).count('1') <= len(best):
                return
    expand([], (1 << len(order)) - 1)
    return best, time.time() - t0 <= limit_s

def main():
    S = Setup()
    out = {}
    try:
        out = json.load(open('point_clique_b.json'))
    except Exception:
        pass
    for fn in sys.argv[1:]:
        for line in open(fn):
            r = json.loads(line)
            lab = r['label']
            if lab in out or 'mu_support' not in r:
                continue
            G = np.array([[complex(*z) for z in row] for row in r['G']])
            stab = S.stabilizer(G, tol=1e-7)
            wt = {}
            for w, m in r['mu_support']:
                for s in stab:
                    w2 = int(s['word_perm'][w]); wt[w2] = max(wt.get(w2, 0), m)
            words = sorted(wt, key=lambda x: -wt[x])[:320]
            words = sorted(words)
            fc = FastCone(S, 3 * G / np.trace(G).real, tol=r.get('tol', 1e-7))
            n = len(words)
            t0 = time.time()
            inc = [0] * n
            for i in range(n):
                for j in range(i + 1, n):
                    if not fc.feasible(S.elig_word[words[i]] & S.elig_word[words[j]]):
                        inc[i] |= 1 << j; inc[j] |= 1 << i
            cl, exact = max_clique(inc, words, 120)
            out[lab] = {'n_candidates': n, 'clique': [words[i] for i in cl], 'lower_bound': len(cl), 'clique_search_complete': exact,
                        'lp_restricted': r.get('lp_final'), 'int_upper': r.get('int_upper'), 'complete': r.get('complete'),
                        'stab': r.get('stab'), 'eig': r.get('eig'), 'time': round(time.time() - t0, 1)}
            print(lab, out[lab]['lower_bound'], 'of', n, 'LP', r.get('lp_final'), 'int', r.get('int_upper'), '%.0fs' % (time.time() - t0), flush=True)
            json.dump(out, open('point_clique_b.json', 'w'), indent=1)

if __name__ == '__main__':
    main()
