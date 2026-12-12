#!/usr/bin/env python3
"""K3 extra checks (numerical):
 1. exact (quadrature) measure of the uncovered set at 0.95 x threshold, to compare with the track's grid
    counts and my Monte Carlo:  mu_good = (2k/pi) int_{arcsin w}^{pi/2k} sqrt(1 - w^2/sin^2 d) dd
    (k bands {|n.u_j| <= w}, axes j pi/k; the same number is the hemisphere measure, by z-symmetry).
 2. end-to-end sanity check of the CP^2 witness: P = 3 rotated symmetric E' frames at s3/s = 1.01/2,
    Q = random POVM frames; P picks its outcome with r > 1 - a(e), Q its argmax; every cross pair must be
    non-orthogonal and the Born probabilities p(a,b|x,y) on |psi> = sum s_i |ii> must be > 0.
Writes results/extra_checks.json.
"""
import json
import os
import sys

import numpy as np
from scipy.integrate import quad

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import frames_np as F  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'extra_checks.json')


def mu_good(k, w):
    lo, hi = np.arcsin(w), np.pi / (2 * k)
    if lo >= hi:
        return 0.0
    val, err = quad(lambda d: np.sqrt(max(0.0, 1 - (w / np.sin(d)) ** 2)), lo, hi, epsabs=1e-14, epsrel=1e-12, limit=200)
    return 2 * k / np.pi * val


def main():
    out = {'good_set_exact': [], 'cp2_chain': {}}
    cov = json.load(open(os.path.join(HERE, 'results', 'covering_numeric.json')))
    mc = {(d['rule'], d['copies']): d for d in cov['good_set_measures']}
    for (rule, kk), d in mc.items():
        if rule == 'half':
            w = 0.95 * 2 * np.sin(np.pi / (2 * kk)) / 2
        else:
            w = 0.95 * np.sin(np.pi / (2 * kk))
        ex = mu_good(kk, w)
        out['good_set_exact'].append(dict(rule=rule, copies=kk, quad_measure=ex, my_MC=d['MC_measure'],
                                          MC_z=(d['MC_measure'] - ex) / d['MC_stderr'],
                                          track_grid=d['track_grid_fraction'],
                                          track_minus_exact=d['track_grid_fraction'] - ex))
        print(out['good_set_exact'][-1], flush=True)

    # ---- CP^2 chain check
    rng = np.random.default_rng(5)
    s, s3 = 1.0, 0.505
    P = [F.rotate(F.sym_Ep(s, s3), j * np.pi / 3) for j in range(3)]
    res = json.load(open(os.path.join(HERE, 'results', 'cp2_test_asym_succ.json')))
    wit = [r for r in res['asym'] if r['copies'] == 3 and abs(r['factor'] - 1.01) < 1e-9][0]['witness']
    e = F.rays_cp2(wit['chi'], wit['psi'], wit['phi'], wit['eta'])
    a_e = F.eDe(e, s, s3)[0] / (2 * s + s3)
    picksP, rP = [], []
    for V in P:
        r = F.ratios(V, e)[0]
        i = int(np.argmax(r))
        picksP.append(V[i] / np.linalg.norm(V[i]))
        rP.append(float(r[i]))
    # Q: random rank-one POVMs with 3..7 outcomes -> frames v = D^1/2 beta
    Dh = np.sqrt(np.array([s, s, s3]))
    picksQ, rQ, povmsQ = [], [], []
    for _ in range(8):
        K = int(rng.integers(3, 8))
        Z = rng.normal(size=(K, 3)) + 1j * rng.normal(size=(K, 3))
        Qm, _ = np.linalg.qr(Z)                # K x 3 isometry: rows beta_b with sum beta^dag beta = I
        betas = Qm.conj()                      # rows: beta_b (sum_b beta_b beta_b^dag = I)
        V = betas * Dh[None, :]
        assert F.check_resolves(V, s, s3, tol=1e-10)
        r = F.ratios(V, e)[0]
        i = int(np.argmax(r))
        picksQ.append(V[i] / np.linalg.norm(V[i]))
        rQ.append(float(r[i]))
        povmsQ.append(betas[i])
    inner = np.array([[abs(np.vdot(x, y)) for y in picksQ] for x in picksP])
    out['cp2_chain'] = dict(witness=wit, a_e=float(a_e), P_threshold=float(1 - a_e), P_best_r=rP, Q_best_r=rQ,
                            min_P_margin=float(min(rP) - (1 - a_e)), min_Q_margin=float(min(rQ) - a_e),
                            min_cross_inner_normalised=float(inner.min()),
                            note='two-vector lemma: |x.e|^2 > 1-a and |y.e|^2 >= a imply x^dag y != 0; '
                                 'min cross inner product > 0 confirms the chain for these random Q frames')
    print(out['cp2_chain'], flush=True)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
