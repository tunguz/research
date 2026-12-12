"""Rank probe for pairwise-incompatible words (written during round two; numerical, negative result).

Two Alice words can be excluded by one Bob setting only if some POVM resolving G has every
effect inside the generators (lines and planes) eligible for both words. At a full-rank G
(Schmidt rank 3) those effects must span C^3, so a pair whose common generator set has rank < 3
is incompatible at every admissible state. This script builds that rank-deficiency graph and
searches it for a large clique, which would give a state-independent lower bound.

Result for the seven-basis Fourier configuration mubF6_s6:000|001|002|003|004|005:
2187 words, 111 generators (90 lines, 21 planes); every one of the 2,390,391 pairs has a
full-rank common generator set (incompatibility degree 0), so the probe gives nothing there.
Incompatibility in that configuration comes only from the SDP separators (tracks F1, F2, Z).

Usage, from pc1816-unrestricted-5x8/attack/povm/families/ (about 35 s):
  $PY ../../../round2/probes/rank_clique.py data/cfg_queue1.json 'mubF6_s6:000|001|002|003|004|005'
"""
import sys, json, itertools, time
import numpy as np
import os
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '..', '..'))
FAM = os.path.join(ROOT, 'attack', 'povm', 'families')
sys.path.insert(0, FAM)
import fam_common as FC
import run_eval as RE
sys.path.insert(0, os.path.join(ROOT, 'search'))
import povm_check as PC

def main(cfgfile, name):
    cfgs = {c['name']: c for c in json.load(open(cfgfile))}
    al = FC.distinct_bases(RE.to_alice(cfgs[name]['alice']))
    C = FC.Config(al)
    cone = PC.Cone(C, None)
    nb = len(C.words); ng = len(cone.masks); nl = cone.nl
    print('m', C.m, 'words', nb, 'generators', ng, 'lines', nl, 'planes', ng - nl)
    elig = [0] * nb
    for g, mk in enumerate(cone.masks):
        x = mk
        while x:
            low = x & -x
            elig[low.bit_length() - 1] |= 1 << g
            x ^= low
    vecs = []
    for g in range(ng):
        if g < nl:
            vecs.append(np.array([cone.lines[g]]))
        else:
            vecs.append(cone.planes[g - nl].T)
    rank_cache = {}
    def full_rank(E):
        r = rank_cache.get(E)
        if r is None:
            rows = [vecs[g] for g in range(ng) if (E >> g) & 1]
            r = bool(rows) and np.linalg.matrix_rank(np.vstack(rows), tol=1e-8) >= 3
            rank_cache[E] = r
        return r
    t = time.time()
    adj = [0] * nb   # incompatibility (rank-deficient common generator set)
    for i in range(nb):
        ei = elig[i]
        for j in range(i + 1, nb):
            if not full_rank(ei & elig[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    deg = [bin(a).count('1') for a in adj]
    print('pairs done %.1fs' % (time.time() - t), 'distinct common sets', len(rank_cache))
    print('incompat degree min/mean/max', min(deg), sum(deg) / nb, max(deg))
    # simple branch and bound for a maximum clique
    best = []
    sys.setrecursionlimit(10000)
    nodes = [0]
    def expand(R, P):
        nonlocal best
        nodes[0] += 1
        if nodes[0] > 2_000_000:
            return
        if not P:
            if len(R) > len(best):
                best = list(R); print('clique', len(best), best, flush=True)
            return
        if len(R) + bin(P).count('1') <= len(best):
            return
        # pivot-free branching on the highest-index vertex in P
        while P:
            if len(R) + bin(P).count('1') <= len(best):
                return
            v = P.bit_length() - 1
            expand(R + [v], P & adj[v])
            P &= ~(1 << v)
    P = (1 << nb) - 1
    expand([], P)
    print('max clique found', len(best), 'nodes', nodes[0])
    print('words', [C.words[v] for v in best])

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
