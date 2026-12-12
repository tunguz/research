#!/usr/bin/env python3
"""Independent exact re-check of the 147 dead-word certificates used for Z4's
coverage (a class with a dead word at I/3 is outside "all words excludable at
G = I").  H Hermitian, H >= 0 on a^perp for every ray a of the word (2x2
compression on an explicit basis of a^perp), tr H < 0.  Exact, stdlib only."""
import glob, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from z4_check import PC, OUT, E, Fr, build, parse_mat, hermitian, psd_on_plane
ok_n, bad = 0, []
for f in sorted(glob.glob(os.path.join(PC, 'certs', 'dead_*.json'))):
    c = json.load(open(f))
    cols = [[E(Fr(p), Fr(q)) for p, q in col] for col in c['seed_columns_Zomega']]
    B = build(cols, *c['gen'])
    w = c['word']
    H = parse_mat(c['H'])
    ok = len(B) == c['m'] and len(w) == len(B) and all(o in (0, 1, 2) for o in w) and hermitian(H)
    ok = ok and all(psd_on_plane(H, B[x][o]) for x, o in enumerate(w))
    ok = ok and (H[0][0] + H[1][1] + H[2][2]).re() < 0
    ok_n += ok
    if not ok:
        bad.append(os.path.basename(f))
print('dead certs independently verified: %d, failed: %s' % (ok_n, bad))
json.dump({'verified': ok_n, 'failed': bad}, open(os.path.join(OUT, 'z4_dead_recheck.json'), 'w'), indent=1)
