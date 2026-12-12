#!/usr/bin/env python3
"""C7 stress test: monotonicity cross-check (cheap, combinatorial).
Adding an Alice setting can only enlarge every Bob exclusion set, so the
minimum number of Bob settings c(S) of a 7-subset S is <= c(S') for every
6-subset S' of S.  The track's six-basis file (results/e57_six.jsonl) lists for
some 6-orbits the minimum number of REALIZABLE projective Bob bases
('min_real').  Hence a valid lower bound lb(S) must satisfy
   lb(S) <= min_{S' subset S, min_real(S') known} min_real(S').
Also: Cabello-containing 7-subsets (Cabello's 5 Alice bases are in E57) must
have lb <= 9.  A violation would show the stored bound is invalid."""
import itertools, json, os, sys
import numpy as np
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    from common import LS, OS
    LS.init('e57')
    perms = OS.group_perms(LS.RAYS, LS.BASES, 6)
    six = {}
    for l in open(os.path.join(SURV, 'results', 'e57_six.jsonl')):
        r = json.loads(l)
        six[tuple(r['idx'])] = r
    def canon(S):
        imgs = np.sort(perms[:, list(S)], axis=1)
        return min(tuple(int(t) for t in row) for row in imgs)
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))]
    # Cabello's 5 bases (steered rays) as in search/povm_check.py --cabello
    w = np.exp(2j * np.pi / 3)
    F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]
    def flip(v, k):
        v = v.copy(); v[k] = -v[k]; return v
    cab = [list(np.eye(3)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    def same(a, b):
        a = a / np.linalg.norm(a); b = b / np.linalg.norm(b)
        return abs(abs(np.vdot(a, b)) - 1) < 1e-9
    cab_idx = []
    for B in cab:
        ri = sorted(next(i for i, r in enumerate(LS.RAYS) if same(r, v)) for v in B)
        cab_idx.append(LS.BASES.index(tuple(ri)))
    cab_images = set(tuple(sorted(int(t) for t in perms[g, cab_idx])) for g in range(len(perms)))
    out = {'cabello_bases': cab_idx, 'n_cabello_images': len(cab_images)}
    viol = []; rows = []
    n_known = 0
    for r in recs:
        S = tuple(r['idx'])
        ub = None; src = None
        for Sp in itertools.combinations(S, 6):
            c = canon(Sp)
            rr = six.get(c)
            if rr is None:
                continue
            if rr.get('min_real') is not None:
                if ub is None or rr['min_real'] < ub:
                    ub, src = rr['min_real'], c
        has_cab = any(set(ci) <= set(S) for ci in cab_images)
        if ub is not None:
            n_known += 1
        bad = (ub is not None and r['lb'] > ub + 1e-6) or (has_cab and r['lb'] > 9 + 1e-6)
        rows.append({'idx': list(S), 'lb': r['lb'], 'ub_from_six_min_real': ub, 'six_src': src, 'contains_cabello': has_cab})
        if bad:
            viol.append(rows[-1])
    out['n_records'] = len(recs)
    out['n_with_six_upper_bound'] = n_known
    out['n_containing_cabello'] = sum(1 for x in rows if x['contains_cabello'])
    out['violations'] = viol
    out['rows_with_ub'] = [x for x in rows if x['ub_from_six_min_real'] is not None or x['contains_cabello']]
    json.dump(out, open(os.path.join(HERE, 'results', 'monotone_check.json'), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'rows_with_ub'}, indent=1))
    for x in out['rows_with_ub'][:40]:
        print(x)

if __name__ == '__main__':
    main()
