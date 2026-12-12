#!/usr/bin/env python3
"""Add the status block to results.json (after summarize.py)."""
import json
r = json.load(open('results.json'))
r['status'] = 'partial'
r['main_conclusions'] = {
 'exact_local_theorem': ('No perfect game with <= 6 Bob settings (arbitrary Bob POVMs) for any state whose Alice '
                         'marginal satisfies ||3 rho_A - I||_F <= 1/5, i.e. Tr rho_A^2 <= 76/225 '
                         '(cert/bp_r020.json, verify_bp.py; ball-only versions r = 3/50, 2/25, 1/10; r = 3/20 with cuts).'),
 'exact_outer_region': ('552 exact single-word cuts valid on W (cert/exact_cuts_c1.json, verify_cuts.py); six of them '
                        'give G33 - G11 >= |G12| and G33 - G22 >= |G12| on W, so G33 >= 1/3 and I/3 is a boundary point of W.'),
 'uniform_bound_whole_W': ('not established: union-family fractional cover over the outer polytope bracketed in '
                           '[5.31, 7] (numerical); no 7 words pairwise non-co-excludable over W within the 180-word '
                           'support of the symmetrised I/3 dual (max 3).'),
 'landscape': ('fixed-state covers 7 at I/3 and 34-51 at far symmetric points; >= 7 pairwise non-co-excludable '
               'words at all 180 sampled states (numerical); no 7x6 candidate found.'),
}
r['open_issues'] = [
 'W minus the certified ball (||3G-I||_F in (0.2, ~0.4]) is not certified; thin region, mostly G33 >= 0.348.',
 'union LP over the whole outer polytope undecided (Farley lower bound 5.31, restricted master 7).',
 'decomposition runs (rim/upper/slab pieces), larger balls (0.22, 0.25, 0.3) and whole-region runs stopped by the time cap below 6.',
 'sampling cannot exclude an isolated low-cover point on a lower-dimensional stratum outside the ball.',
]
json.dump(r, open('results.json', 'w'), indent=1, default=str)
print('ok')
