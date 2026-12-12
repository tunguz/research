#!/usr/bin/env python3
"""C4 stress (verifier): exact rational LP-duality check of the final CEGAR
step.  Hitting-set relaxation: min sum_j x_j s.t. every core c meets the
projective part (sum over conservative maximal masks j covering a word of c
of x_j >= 1), x >= 0.  A dual y >= 0 on cores with sum_{c met by j} y_c <= 1
for every mask j proves that every set of masks hitting all cores has at
least sum_c y_c masks; if sum_c y_c > 6, no '6 projective + 1 POVM'
completion exists (given the certified cores).  y is rationalised and
checked in exact Fraction arithmetic.  If the LP bound is <= 6, the case is
reported as 'LP gap' (needs the integer program)."""
import json, os, sys, time, warnings
from fractions import Fraction
warnings.filterwarnings('ignore')
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)


def main():
    from common import alice_from
    from evaluator import Config
    from cover import maximal_masks
    from scipy.optimize import linprog
    srcs = {'track_stored': {tuple(json.loads(l)['idx']): json.loads(l)['cores'] for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl')) if json.loads(l).get('min_real') == 9},
            'verifier_cons': {tuple(json.loads(l)['idx']): json.loads(l)['cores'] for l in open(os.path.join(HERE, 'results', 'cegar_cons.jsonl'))}}
    out = []
    masks_cache = {}
    for src, d in srcs.items():
        for idx, cores in d.items():
            if idx not in masks_cache:
                C = Config(alice_from('e57', list(idx)))
                masks_cache[idx] = maximal_masks(list(C.candidate_masks(include_free=True)))
            mm = masks_cache[idx]
            cm = [sum(1 << w for w in c) for c in cores]
            A = np.array([[1.0 if (m & c) else 0.0 for m in mm] for c in cm])   # cores x masks
            # dual: max sum y s.t. A^T y <= 1, y >= 0
            res = linprog(-np.ones(len(cores)), A_ub=A.T, b_ub=np.ones(len(mm)), bounds=(0, None), method='highs')
            y = res.x
            # rationalise, then scale down to restore exact feasibility
            yq = [Fraction(v).limit_denominator(1000) if v > 1e-12 else Fraction(0) for v in y]
            loads = [sum((yq[i] for i in range(len(cores)) if A[i, j]), Fraction(0)) for j in range(len(mm))]
            mx = max(loads)
            scale = Fraction(1) / mx if mx > 1 else Fraction(1)
            yq = [v * scale for v in yq]
            tot = sum(yq, Fraction(0))
            loads = [sum((yq[i] for i in range(len(cores)) if A[i, j]), Fraction(0)) for j in range(len(mm))]
            assert all(v >= 0 for v in yq) and max(loads) <= 1
            rec = {'source': src, 'idx': list(idx), 'ncores': len(cores), 'nmasks': len(mm),
                   'lp_value_float': -res.fun, 'exact_dual_total': str(tot), 'exact_dual_total_float': float(tot),
                   'proves_more_than_6': tot > 6, 'proves_more_than_7': tot > 7}
            out.append(rec)
            print(json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'lp_dual_exact.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
