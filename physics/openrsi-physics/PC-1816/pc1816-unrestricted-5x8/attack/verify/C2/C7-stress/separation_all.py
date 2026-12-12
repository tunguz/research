#!/usr/bin/env python3
"""Tolerance separation for all 184 evaluated 7-subsets: smallest nonzero
|<special line, Alice ray>| and |<ray, ray>| (the track decides orthogonality
with tol 1e-9; a value between 1e-12 and 1e-6 would make the combinatorics
unreliable)."""
import json, os, sys
import numpy as np
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
HERE = os.path.dirname(os.path.abspath(__file__))
from common import alice_from, Config

def main():
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))]
    worst_line = 1.0; worst_ray = 1.0; grey = 0; worst_lineline = 1.0
    for r in recs:
        C = Config(alice_from('e57', r['idx']))
        S = np.array(C.special_lines()); R = np.array(C.rays)
        M = np.abs(R.conj() @ S.T)
        nz = M[M > 1e-12]
        worst_line = min(worst_line, nz.min())
        grey += int(((M > 1e-12) & (M < 1e-6)).sum())
        RR = np.abs(R.conj() @ R.T)
        nz2 = RR[(RR > 1e-12) & (np.abs(RR - 1) > 1e-12)]
        worst_ray = min(worst_ray, nz2.min())
        SS = np.abs(S.conj() @ S.T)
        nz3 = SS[(SS > 1e-12) & (np.abs(SS - 1) > 1e-12)]
        if nz3.size:
            worst_lineline = min(worst_lineline, nz3.min())
        grey += int(((SS > 1e-12) & (SS < 1e-6)).sum()) + int(((np.abs(SS - 1) > 1e-12) & (np.abs(SS - 1) < 1e-6)).sum())
    out = {'n': len(recs), 'min_nonzero_line_ray': float(worst_line), 'min_nonzero_ray_ray': float(worst_ray),
           'min_nonzero_line_line': float(worst_lineline), 'grey_zone_count_1e-12_to_1e-6': grey}
    json.dump(out, open(os.path.join(HERE, 'results', 'separation_all.json'), 'w'), indent=1)
    print(out)

if __name__ == '__main__':
    main()
