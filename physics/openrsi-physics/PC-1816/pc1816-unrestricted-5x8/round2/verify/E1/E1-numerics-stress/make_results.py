"""Assemble results.json for verifier E1-numerics-stress from the JSON outputs."""
import json
import os


def load(p):
    return json.load(open(p)) if os.path.exists(p) else None


def strip(d, drop=('adj', 'cols', 'support_columns', 'tight_frames', 'not_certified', 'clique')):
    if not isinstance(d, dict):
        return d
    return {k: v for k, v in d.items() if k not in drop}


R = {'claim': 'E1-numerics', 'verifier': 'E1-numerics-stress', 'labels': 'numerical unless stated'}
R['rerun_track_scripts'] = {
    'pairs.py': 'identical pairs_graph.json (53,766 incompatible / 211,590 compatible / 0 undecided, 7,790 pair orbits, 6,517 SDPs); see rerun_pairs.log',
    'clique.py 600': load('clique.json') and strip(load('clique.json')),
    'test_core.py': 'uniform max 144, 29,892 nodes, complete, 68 SDPs, 0 undecided; see rerun_test_core.log',
    'orbit_scan.py': 'all 28 orbit maxima identical to the track (orbit_scan.json)',
    'cg_sub.py 0,2,4,5,6 60 300': [json.loads(l) for l in open('cg_rerun_02456.log') if l.startswith('{')] if os.path.exists('cg_rerun_02456.log') else None,
}
R['independent_pairs'] = strip(load('indep_pairs.json'))
R['independent_clique'] = strip(load('indep_clique_degasc.json'))
R['clique_routine_sanity'] = load('clique_sanity.json')
R['independent_max144_K145'] = strip(load('indep_max144_K145.json'))
k144 = load('indep_max144_K144.json')
if k144:
    R['independent_max144_K144'] = strip(k144)
    R['independent_max144_K144']['n_feasible_minimal'] = len(k144.get('not_certified', []))
    R['independent_max144_K144']['feasible_sizes'] = sorted(set(x['size'] for x in k144.get('not_certified', [])))
R['tight_frames'] = (load('indep_max144_K145.json') or {}).get('tight_frames')
R['cg_columns_W0'] = load('indep_cgcols.json')
R['dual_weights_vs_P435'] = load('check_weights.json')
fu = load('full_ub_support.json')
R['full_problem_restricted_LP'] = strip(fu) if fu else None
R['control_cabello'] = load('control_cabello.json')
json.dump(R, open('results.json', 'w'), indent=1, default=str)
print(json.dumps(R, indent=1, default=str)[:6000])
R['control_cabello_pairs'] = load('control_cabello_pairs.json')
R['notes'] = [
    'All track numbers reproduced by rerunning the track scripts (outputs written only to this folder).',
    'Independent oracle (indep.py): own special lines/planes/masks, dual SOCP with box normalisation, every infeasible verdict backed by a re-checked H (margin), feasible verdicts by value ~0 and (for columns) explicit primal decompositions.',
    'Pair graph: 265,248 distinct generator sets over all 265,356 pairs decided without symmetry; edge set identical to the track (53,766 edges); infeasible gaps >= 2.44e-3, feasible |values| <= 4.4e-8.',
    'Max clique 41: from-scratch Ostergard algorithm on the independent graph, complete; routine sanity-tested on 50 random graphs.',
    'Max excludable set 144: all 1,578,190 closed word sets with >= 145 words enumerated; all 488,907 inclusion-minimal ones certified infeasible (box-normalised min Tr H <= -0.5). At K = 144: exactly 3 feasible minimal sets, all of size 144, equal to the 3 four-ray tight frames (equal weights 3/4).',
    'W0 fractional cover 43.5: all 297 final columns independently feasible (worst primal residual 1.5e-8); LP over them 43.5; dual weights = P435/24 exactly (sum 87/2, max over columns 1).',
    'Full fractional cover at G = I: a restricted LP over 583 archived columns (closures of the W0 columns + per-orbit pricing seeds, 36 images each) has value 43.5 with all 81 support columns independently verified (dual oracle + primal residual <= 2e-8). With the exact lower bound 87/2 (P435) the full fractional cover equals 43.5 (upper side numerical). The stated interval [43.5, 49.5] is therefore correct but not tight.',
    'Provenance of 49.5: round one attack/povm/survivors/logs/cgclosed.log iteration 1 (restricted LP 49.5, incomplete pricing); its columns were not archived, and the C2 report / results JSON record 56.0. Not reproducible from archived artifacts; superseded by the 43.5 restricted LP here.',
    'Positive control: Cabello 5 bases at G = I: independent pair graph has clique number 9 (= the known 9 settings).',
]
json.dump(R, open('results.json', 'w'), indent=1, default=str)
