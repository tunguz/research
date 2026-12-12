#!/usr/bin/env python3
"""Negative controls for verify_cuts_indep.py, a floating-point cross-check
(method C: eigenvalues of the compression of H to an orthonormal basis of
a^perp), and a numerical sanity test of the trigonometric step of the lemma.
Usage: python controls.py CUTS.json RAYTABLE.json OUT.json
"""
import json
import random
import sys
from fractions import Fraction as Fr

import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import verify_cuts_indep as V  # noqa: E402


def to_complex(x):
    return float(x[0]) + 1j * float(x[1]) * np.sqrt(3.0)


def cut_ok(H, w, tab):
    return all(V.psd_on_plane_A(H, tab[x][o])[0] and V.psd_on_plane_B(H, tab[x][o])[0] for x, o in enumerate(w))


def main():
    cuts = json.load(open(sys.argv[1]))['cuts']
    table = json.load(open(sys.argv[2]))['ray_table']
    tab = [[tuple(V.from_aw(z) for z in a) for a in B] for B in table]
    rng = random.Random(12345)
    out = {}

    Hs = [[[V.from_aw(c['H'][i][j]) for j in range(3)] for i in range(3)] for c in cuts]
    Ws = [tuple(int(x) for x in c['word']) for c in cuts]

    # ---- control 1: negated cuts must fail
    fail1 = sum(1 for H, w in zip(Hs, Ws) if not cut_ok([[V.qneg(x) for x in row] for row in H], w, tab))
    out['control_negated_rejected'] = fail1
    # ---- control 2: change one word entry (random basis, other ray) -> count rejections
    fail2 = 0
    for H, w in zip(Hs, Ws):
        x = rng.randrange(7)
        o = (w[x] + rng.choice([1, 2])) % 3
        w2 = list(w)
        w2[x] = o
        if not cut_ok(H, w2, tab):
            fail2 += 1
    out['control_word_mutated_rejected'] = fail2
    # ---- control 3: the six trace-zero cuts minus I/1000 must fail (they are tight at I)
    tz = [i for i, H in enumerate(Hs) if H[0][0][0] + H[1][1][0] + H[2][2][0] == 0]
    fail3 = 0
    for i in tz:
        H = [[(Hs[i][r][s][0] - (Fr(1, 1000) if r == s else 0), Hs[i][r][s][1]) for s in range(3)] for r in range(3)]
        if not cut_ok(H, Ws[i], tab):
            fail3 += 1
    out['control_tight_minus_eps_rejected'] = [fail3, len(tz)]
    # ---- control 4: perturb an off-diagonal entry by +1 (a Z[w] unit) keeping Hermitian
    fail4 = 0
    for H, w in zip(Hs, Ws):
        r, s = rng.choice([(0, 1), (0, 2), (1, 2)])
        Hp = [row[:] for row in H]
        Hp[r][s] = V.qa(Hp[r][s], V.Z1)
        Hp[s][r] = V.qc(Hp[r][s])
        if not cut_ok(Hp, w, tab):
            fail4 += 1
    out['control_offdiag_plus1_rejected'] = fail4

    # ---- method C (float): min eigenvalue of compression to orthonormal basis of a^perp, relative to ||H||
    worst = []
    for H, w in zip(Hs, Ws):
        Hc = np.array([[to_complex(H[i][j]) for j in range(3)] for i in range(3)])
        nrm = np.linalg.norm(Hc, 2)
        m = np.inf
        for x, o in enumerate(w):
            a = np.array([to_complex(z) for z in tab[x][o]])
            a = a / np.linalg.norm(a)
            # orthonormal basis of a^perp: null space of a^+
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            N = vh[1:].conj().T          # 3x2, columns orthonormal, orthogonal to a
            assert np.allclose(a.conj() @ N, 0, atol=1e-12)
            ev = np.linalg.eigvalsh(N.conj().T @ Hc @ N)
            m = min(m, ev[0] / nrm)
        worst.append(m)
    worst = np.array(worst)
    out['methodC_min_relative_eig'] = float(worst.min())
    out['methodC_count_below_minus_1e-12'] = int((worst < -1e-12).sum())
    out['methodC_count_below_1e-9_(near_tight)'] = int((worst < 1e-9).sum())

    # ---- lemma step: for z in {zeta, -1, conj zeta}: max_z (-2 Re(conj(z) g)) >= |g|, equality attained
    zs = [np.exp(1j * np.pi / 3), -1.0, np.exp(-1j * np.pi / 3)]
    nrng = np.random.default_rng(7)
    g = nrng.normal(size=200000) + 1j * nrng.normal(size=200000)
    lhs = np.max(np.stack([-2 * np.real(np.conj(z) * g) for z in zs]), axis=0)
    ratio = lhs / np.abs(g)
    out['lemma_trig_min_ratio_over_200000_samples'] = float(ratio.min())
    # equality phases: g = |g| e^{i theta} with theta = pi/3 + k*2pi/3 (between consecutive roots)
    th = np.pi / 3
    gg = np.exp(1j * th)
    out['lemma_trig_ratio_at_theta_pi_over_3'] = float(np.max([-2 * np.real(np.conj(z) * gg) for z in zs]))

    json.dump(out, open(sys.argv[3], 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
