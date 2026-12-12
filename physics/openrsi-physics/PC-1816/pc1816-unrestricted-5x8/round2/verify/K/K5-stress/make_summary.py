#!/usr/bin/env python3
"""K5 stress test: collect results/*.json into results.json (summary for the harness)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    f = os.path.join(HERE, 'results', name)
    return json.load(open(f)) if os.path.exists(f) else None


an = load('analysis.json') or {}
k2 = load('scan_k2.json') or {}
summary = {
    'claim': 'K5 (track K, negative-search/conjecture): at s1-s2>0 the T5 one-input bound is loose; at (1,17/19,2/19) '
             'best optimised frame = band E\' value 19/160 (59.4% of 1/5); at (1,13/15,2/15) 5/32 vs 1/4; if band frames '
             'were extremal the vertex along s1-s2=s3 would be (2/3)(sqrt((k+1)^2+3)-(k+1)).',
    'labels': {
        'verify_exact': 'exact (sympy rational arithmetic): bounds 1/5, 1/4; band values 19/160, 5/32; closed form of '
                        'the conjectural vertex',
        'sanity': 'numerical: independent z-slice evaluator vs track K meridian evaluator and closed forms',
        'search': 'numerical / negative-search: L-BFGS-B + Powell polish on smoothed grid objective, complete family '
                  'with K<=12 top-block outcomes, exact z-slice re-evaluation of top candidates',
        'scan_k2': 'numerical: complete K=2 family (rotation angle a, q split lam) over a map of spectra inside (i)',
    },
    'verify_exact': load('verify_exact.json'),
    'sanity': load('sanity.json'),
    'repro_conj_only': 'track K vertex_search.py conj-only re-run in a copy (repro/): same numbers 0.19443/0.16341/0.14087 '
                       '(scan with Delta step 0.001; the closed form gives 0.194335/0.163332/0.140735)',
    'search_best_per_spectrum': {t: {kk: v[kk] for kk in ('s', 'band', 'bound', 'runs', 'best_exact', 'best_exact_over_band',
                                                         'best_exact_over_bound', 'best_K', 'best_kind', 'runs_by_K',
                                                         'max_grid_by_K')} for t, v in an.items()},
    'scan_k2_points': k2.get('points'),
    'highres_check': load('highres_check.json'),
    'verdict': {'refuted': False, 'overstated': False,
                'summary': 'All deterministic numbers verified exactly (1/5, 19/160, 1/4, 5/32, closed form and its values). '
                           'Independent search (own evaluator, 194 runs at each of v5x8 and cv5 with K<=12, 40 runs at '
                           'v4x11, mid, mid2, in15; complete K=2 family on 66 admissible spectra) found no frame above '
                           'the band value at any admissible spectrum (max - band <= 4e-16 at high resolution); '
                           'positive controls recovered the non-band optimum 0.13927 outside (i) and the sharp value 0.2 '
                           'at s1=s2. Conjecture remains unproven (negative search only).'},
    'caps_and_limits': [
        'one-input bad-set problem only (the union-bound method of track K), rule pdF, uniform full-sphere measure',
        'frames with at most 12 distinct top-block outcomes; local optimisation (L-BFGS-B smoothing schedule + short Powell '
        'polish) from 13 seeds per K (K=2,3,4,5,6,8,10,12) plus 30 extra seeds for K=3,4,5 at v5x8 and cv5 (194 runs each), '
        '8 seeds per K (K=2,3,4,6,8) at v4x11, mid, mid2, in15 (40 runs each); grid objective (2500/6000 points, random '
        'rotation) then 200k-point grid; exact z-slice re-evaluation of the top 6 per spectrum and high-resolution check '
        'of the top 3 against the band frame through the same integrator',
        'runs with K>=8 end in poorer local optima (best ~0.11 at v5x8), so many-outcome frames are covered less well',
        'seeds derive from Python hash() (randomised per interpreter): runs are not bit-reproducible, but every final '
        'candidate (p, p*h, q) is stored in results/search_*.jsonl and re-evaluated by analyse.py / highres_check.py',
        'a first version of scan_k2.py (exact evaluator inside a 3731-point loop) was too slow and was stopped by me '
        'without output; the vectorised version produced results/scan_k2.json',
        'no global optimality certificate: absence of a better frame is a negative search, not a proof',
        'wall-time cap 60 min, CPU cap 2 processes',
    ],
}
json.dump(summary, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=float)
print('written results.json')
