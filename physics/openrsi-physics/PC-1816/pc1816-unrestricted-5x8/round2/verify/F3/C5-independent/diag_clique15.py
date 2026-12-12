#!/usr/bin/env python3
"""Third-opinion check of the 15-word clique found by clique_flag.py at the flagged point:
for every pair, (i) own margin (NNLS/LP, verified separator), (ii) cvxpy+SCS primal distance
from G to K(w,s) (own generators), (iii) the track's Cone verdict (Clarabel; diagnosis only)."""
import itertools, json, os, sys, warnings
import numpy as np
warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairnnls as P
FAM = P.FAM
sys.path.insert(1, os.path.join(FAM, 'lib')); sys.path.insert(2, FAM)
from diag_flag import scs_feasible
NAME = 'mubF6_s6:000|001|002|004|010|011'; POINT = 'D210_t0.10'

def main():
    specs = P.load_specs()
    rec = [r for r in P.load_records() if r['name'] == NAME and r['point'] == POINT][0]
    B = P.bases_of(specs[NAME]); m = len(B)
    G = np.array([[complex(*z) for z in row] for row in rec['G']]); G = (G + G.conj().T) / 2; G = G / np.trace(G).real
    g = P.hvec(G)
    W = [P.word_of(i, m) for i in range(3 ** m)]
    Q = json.load(open(os.path.join(HERE, 'clique_flag_seed1.json')))['best_clique']
    import fam_common as FC, run_eval as RE, povm_check as PC, cgpt
    spec = {c['name']: c['alice'] for c in json.load(open(os.path.join(FAM, 'data', 'cfg_mubF6.json')))}[NAME]
    C = FC.Config(FC.distinct_bases(RE.to_alice(spec)))
    cone = PC.Cone(C, 3 * G)
    el = cgpt.elig_table(C, cone)
    rows = []
    for w, s in itertools.combinations(Q, 2):
        lines, planes = P.pair_generators(B, W[w], W[s])
        d = P.dist_to_cone(g, lines, planes)
        if not d['margin'] > 1e-9:
            d2 = P.lp_separator(g, lines, planes)
            if d2['margin'] > d['margin']: d = d2
        sd, st = scs_feasible(G, lines, planes)
        E = el[w] & el[s]
        tv = bool(E) and cone.feasible(E)
        rows.append({'w': w, 's': s, 'my_margin': d['margin'], 'scs_dist': sd, 'scs_status': st, 'track_cone_feasible': tv,
                     'shared_rays': sum(W[w][x] == W[s][x] for x in range(m))})
    summ = {'clique': Q, 'pairs': len(rows), 'min_my_margin': min(r['my_margin'] for r in rows),
            'min_scs_dist': min(r['scs_dist'] for r in rows), 'scs_statuses': sorted({r['scs_status'] for r in rows}),
            'track_cone_says_feasible': sum(r['track_cone_feasible'] for r in rows),
            'max_shared_rays': max(r['shared_rays'] for r in rows)}
    json.dump({'summary': summ, 'rows': rows}, open(os.path.join(HERE, 'diag_clique15.json'), 'w'), indent=1)
    print(json.dumps(summ))

if __name__ == '__main__':
    os.environ['OMP_NUM_THREADS'] = '1'
    main()
