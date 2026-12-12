#!/usr/bin/env python3
"""Diagnose the disagreement at the flagged point: words that my pair test finds incompatible
with all 9 words of the track's flag set, although the track's greedy set is maximal under the
track's Cone verdicts.  For each such word w and each s in the 9-set: my margin, the track's
Cone verdict (imported read-only from the track's lib, for diagnosis only), and a third
opinion (cvxpy + SCS primal feasibility of G in K(w,s), own generators)."""
import itertools, json, os, sys, time, warnings
import numpy as np
warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairnnls as P
FAM = P.FAM
sys.path.insert(1, os.path.join(FAM, 'lib')); sys.path.insert(2, FAM)
NAME = 'mubF6_s6:000|001|002|004|010|011'; POINT = 'D210_t0.10'

def scs_feasible(G, lines, planes):
    import cvxpy as cp
    lam = cp.Variable(len(lines), nonneg=True) if len(lines) else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    expr = 0
    if len(lines):
        expr = expr + sum(lam[k] * np.outer(lines[k], lines[k].conj()) for k in range(len(lines)))
    for X, a in zip(Xs, planes):
        U = P.plane_basis(a); expr = expr + U @ X @ U.conj().T
    t = cp.Variable()
    prob = cp.Problem(cp.Minimize(cp.norm(expr - G, 'fro')), [X >> 0 for X in Xs])
    prob.solve(solver=cp.SCS, eps_abs=1e-9, eps_rel=1e-9, max_iters=200000)
    return float(prob.value), prob.status

def main():
    specs = P.load_specs()
    rec = [r for r in P.load_records() if r['name'] == NAME and r['point'] == POINT][0]
    B = P.bases_of(specs[NAME]); m = len(B)
    G = np.array([[complex(*z) for z in row] for row in rec['G']]); G = (G + G.conj().T) / 2; G = G / np.trace(G).real
    g = P.hvec(G)
    W = [P.word_of(i, m) for i in range(3 ** m)]
    S9 = json.load(open(os.path.join(FAM, 'data', 'flag_indep_mubF6_s6_000-001-002-004-010-011_D210_t0.10_s7.json')))['indep_set']
    fr = json.load(open(os.path.join(HERE, 'frac_flag.json')))
    # track Cone (diagnosis only)
    import fam_common as FC, run_eval as RE, povm_check as PC, cgpt
    spec = {c['name']: c['alice'] for c in json.load(open(os.path.join(FAM, 'data', 'cfg_mubF6.json')))}[NAME]
    C = FC.Config(FC.distinct_bases(RE.to_alice(spec)))
    cone = PC.Cone(C, 3 * G)
    el = cgpt.elig_table(C, cone)
    print('track words == mine:', all(list(C.words[i]) == W[i] for i in range(len(W))), 'special lines', len(cone.lines), 'planes', len(cone.planes))
    # candidate words: incompatible (mine) with all of S9
    cands = []
    for w in range(3 ** m):
        if w in S9: continue
        ok = True
        for s in S9:
            lines, planes = P.pair_generators(B, W[w], W[s])
            d = P.dist_to_cone(g, lines, planes)
            if not d['margin'] > 1e-9:
                d2 = P.lp_separator(g, lines, planes)
                if d2['margin'] > d['margin']: d = d2
            if not d['margin'] > 1e-9:
                ok = False; break
        if ok: cands.append(w)
        if len(cands) >= 4: break
    print('first candidate words incompatible (mine) with all 9:', cands)
    out = []
    for w in cands[:3]:
        for s in S9:
            lines, planes = P.pair_generators(B, W[w], W[s])
            d = P.dist_to_cone(g, lines, planes)
            if not d['margin'] > 1e-9:
                d2 = P.lp_separator(g, lines, planes)
                if d2['margin'] > d['margin']: d = d2
            E = el[w] & el[s]
            idx = [k for k in range(len(cone.masks)) if (E >> k) & 1]
            tl = [k for k in idx if k < cone.nl]; tp = [k for k in idx if k >= cone.nl]
            cone.cache.clear()
            tv = bool(E) and cone.feasible(E)
            # status detail
            sd, st = scs_feasible(G, lines, planes)
            row = {'w': w, 's': s, 'my_margin': d['margin'], 'my_lines': len(lines), 'my_lines_distinct': len(P.dedupe_lines(lines)) if hasattr(P, 'dedupe_lines') else None,
                   'my_planes': len(planes), 'track_lines': len(tl), 'track_planes': len(tp), 'track_feasible': tv, 'scs_dist': sd, 'scs_status': st}
            out.append(row)
            print(row, flush=True)
    json.dump(out, open(os.path.join(HERE, 'diag_flag.json'), 'w'), indent=1)

if __name__ == '__main__':
    os.environ['OMP_NUM_THREADS'] = '1'
    main()
