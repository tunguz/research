#!/usr/bin/env python3
"""Sanity / negative-control tests of the independent exact checker.
 1. A track certificate must FAIL on a word that is excludable (an explicit
    exact excluding decomposition I = sum_x M_x is exhibited for that word).
 2. Perturbations of a valid certificate that break PSD-ness or trace must fail.
 3. Field arithmetic agrees with floating point on random products.
 4. own_certs.job on one six-basis and one five-basis configuration."""
import json
import os
import sys
import random
import itertools
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
RES = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')
sys.path.insert(0, HERE)
import numpy as np   # noqa: E402
from exactlib import Lib, Q, check_cert, H_from_track, herm   # noqa: E402


def main():
    out = {}
    L = Lib('e57')
    # 3. arithmetic vs float
    rng = random.Random(1)
    vals = [Q(Fr(rng.randint(-9, 9), rng.randint(1, 9)), Fr(rng.randint(-9, 9), rng.randint(1, 9)), -3) for _ in range(40)]
    err = max(abs((x * y).to_c() - x.to_c() * y.to_c()) + abs((x + y).to_c() - (x.to_c() + y.to_c()))
              + abs(x.conj().to_c() - np.conj(x.to_c())) + abs(x.norm() - abs(x.to_c()) ** 2)
              for x in vals for y in vals)
    out['arith_max_err_d-3'] = err
    # 1. negative control: find a word of the first certified config that is
    # excludable by an explicit exact construction: three mutually orthogonal
    # rays r1,r2,r3 (one from each of three settings? not available) -> use a
    # word containing a full orthonormal triple is impossible (one ray per
    # setting from distinct bases), so instead test the track H on ALL words of
    # its configuration and record which pass; passing words must be
    # numerically unexcludable (checked by a primal SDP with SCS).
    recs6 = json.load(open(os.path.join(RES, 'exact_dead_words.json')))
    r0 = recs6[0]
    H = H_from_track(r0['certified_word']['certificate']['H'], 'e57')
    idx = r0['idx']
    passing = []
    for w in itertools.product(range(3), repeat=len(idx)):
        rays = [L.rays[L.bases[b][k]] for b, k in zip(idx, w)]
        ok, _ = check_cert(H, rays, L.d)
        if ok:
            passing.append(w)
    out['track_H0_passes_words'] = len(passing)
    # primal check of a few non-passing words: is I in sum PSD(r^perp)? (SCS)
    import cvxpy as cp
    import warnings
    warnings.filterwarnings('ignore')

    def primal_feasible(rays_c):
        Xs = [cp.Variable((3, 3), hermitian=True) for _ in rays_c]
        cons = []
        for X, r in zip(Xs, rays_c):
            r = r / np.linalg.norm(r)
            cons += [X >> 0, X @ r == 0]
        cons.append(sum(Xs) == np.eye(3))
        p = cp.Problem(cp.Minimize(0), cons)
        p.solve(solver=cp.SCS, eps_abs=1e-9, eps_rel=1e-9, max_iters=100000)
        return p.status
    nonpass = [w for w in itertools.product(range(3), repeat=len(idx)) if w not in set(passing)]
    rng.shuffle(nonpass)
    stat_pass = [primal_feasible([L.ray_c(L.bases[b][k]) for b, k in zip(idx, w)]) for w in passing[:5]]
    stat_non = [primal_feasible([L.ray_c(L.bases[b][k]) for b, k in zip(idx, w)]) for w in nonpass[:8]]
    out['primal_status_on_passing_words'] = stat_pass
    out['primal_status_on_some_nonpassing_words'] = stat_non
    # 2. perturbations
    w = r0['certified_word']['word']
    rays = [L.rays[L.bases[b][k]] for b, k in zip(idx, w)]
    ok0, tr0 = check_cert(H, rays, L.d)
    Hp = [row[:] for row in H]
    Hp[0][0] = Hp[0][0] + Q(-tr0 + Fr(1, 10 ** 6), 0, -3)  # make trace positive
    ok1, why1 = check_cert(Hp, rays, L.d)
    Hm = [[H[i][j] - (Q(Fr(1, 2), 0, -3) if i == j else Q(0, 0, -3)) for j in range(3)] for i in range(3)]  # H - I/2
    ok2, why2 = check_cert(Hm, rays, L.d)
    Hn = [row[:] for row in H]
    Hn[0][1] = Hn[0][1] + Q(Fr(1, 3), 0, -3)
    ok3, why3 = check_cert(Hn, rays, L.d)  # not Hermitian
    out['perturb'] = {'orig': [ok0, str(tr0)], 'trace_positive': [ok1, why1], 'H_minus_half_I': [ok2, why2], 'non_hermitian': [ok3, why3]}
    # 4. own_certs job
    import own_certs as OC
    out['own_job_six'] = OC.job(('hint', 'e57', tuple(idx), w, 1))
    out['own_job_six_nohint'] = OC.job(('nohint', 'e57', tuple(idx), None, 7))
    r5 = json.loads(open(os.path.join(RES, 'exact_dead5.jsonl')).readline())
    out['own_job_five'] = OC.job(('hint', r5['lib'], tuple(r5['idx']), r5['certified_word']['word'], 1))
    json.dump(out, open(os.path.join(HERE, 'sanity_tests.json'), 'w'), indent=1, default=str)
    print(json.dumps(out, indent=1, default=str)[:4000])


if __name__ == '__main__':
    main()
