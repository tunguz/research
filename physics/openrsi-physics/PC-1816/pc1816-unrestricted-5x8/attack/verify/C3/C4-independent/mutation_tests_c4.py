#!/usr/bin/env python3
"""Mutation tests for indep_verify_c4.py: corrupted certificates must FAIL.
Also a float cross-check: numerical eigenvalues of the plane compressions and
of -sum H_j (numpy) must agree in sign with the exact verdicts."""
import copy
import json
import os
import random
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_verify_c4 as IV  # noqa: E402


def run(name, cert, seeds):
    try:
        return IV.check_one(name, cert, seeds)['VERIFIED']
    except AssertionError:
        return False


def tau_val(eis):
    return np.exp(2j * np.pi / 3) if eis else 1j


def to_float_mat(M, eis):
    t = tau_val(eis)
    return np.array([[float(Fr(p)) + float(Fr(q)) * t for p, q in row] for row in M])


def main():
    certs = json.load(open(os.path.join(IV.DATA, 'wcert_complex.json')))
    seeds = {'eis': json.load(open(os.path.join(IV.DATA, 'seeds_eis21.json'))),
             'gauss': json.load(open(os.path.join(IV.DATA, 'seeds_gauss26.json')))}
    rnd = random.Random(7)
    names = sorted(certs)
    sample = rnd.sample(names, 12)
    tally = {'neg_H': [0, 0], 'drop_word': [0, 0], 'shift_H_plusI': [0, 0], 'conj_one_basis': [0, 0],
             'perturb_word_entry': [0, 0]}
    for name in sample:
        c = certs[name]
        eis = c['field'] == 'Q(omega)'
        assert run(name, c, seeds)
        # 1. negate one H_j (keeps Hermitian; must break plane-PSD unless H_j vanishes on the planes)
        m = copy.deepcopy(c)
        j = rnd.randrange(len(m['H']))
        m['H'][j] = [[[str(-Fr(p)), str(-Fr(q))] for p, q in row] for row in m['H'][j]]
        tally['neg_H'][0] += 1
        tally['neg_H'][1] += (not run(name, m, seeds))
        # 2. drop one word and its H (sum changes; may or may not still be PD - informative only)
        m = copy.deepcopy(c)
        j = rnd.randrange(len(m['H']))
        del m['H'][j]
        del m['words'][j]
        tally['drop_word'][0] += 1
        tally['drop_word'][1] += (not run(name, m, seeds))
        # 3. add t*I to one H_j with t large: plane-PSD survives, -sum must stop being PD
        m = copy.deepcopy(c)
        Hf = sum(to_float_mat(H, eis) for H in c['H'])
        t = Fr(int(np.max(np.abs(np.linalg.eigvalsh(-(Hf + Hf.conj().T) / 2)))) + 2)
        for i in range(3):
            p, q = m['H'][0][i][i]
            m['H'][0][i][i] = [str(Fr(p) + t), q]
        tally['shift_H_plusI'][0] += 1
        tally['shift_H_plusI'][1] += (not run(name, m, seeds))
        # 4. conjugate the rays of one non-standard ring basis: bijection must fail (unless it is real)
        m = copy.deepcopy(c)
        x = len(m['ring_bases']) - 1
        if eis:
            m['ring_bases'][x] = [[[str(Fr(p) - Fr(q)), str(-Fr(q))] for p, q in v] for v in m['ring_bases'][x]]
        else:
            m['ring_bases'][x] = [[[p, str(-Fr(q))] for p, q in v] for v in m['ring_bases'][x]]
        tally['conj_one_basis'][0] += 1
        tally['conj_one_basis'][1] += (not run(name, m, seeds))
        # 5. change one word entry
        m = copy.deepcopy(c)
        j = rnd.randrange(len(m['words']))
        x = rnd.randrange(len(m['words'][j]))
        m['words'][j][x] = (m['words'][j][x] + 1) % 3
        tally['perturb_word_entry'][0] += 1
        tally['perturb_word_entry'][1] += (not run(name, m, seeds))
    print('mutations: [tried, rejected]', tally)

    # float cross-check of exact verdicts on all 92
    worst_plane, worst_pd = np.inf, np.inf
    for name in names:
        c = certs[name]
        eis = c['field'] == 'Q(omega)'
        rb = [[np.array([float(Fr(p)) + float(Fr(q)) * tau_val(eis) for p, q in v]) for v in B] for B in c['ring_bases']]
        S = 0
        for w, H in zip(c['words'], c['H']):
            Hf = to_float_mat(H, eis)
            S = S - Hf
            for x, o in enumerate(w):
                a = rb[x][o] / np.linalg.norm(rb[x][o])
                _, _, vh = np.linalg.svd(a.conj()[None, :])
                U = np.array([vh[1].conj(), vh[2].conj()]).T      # orthonormal basis of a^perp
                assert np.allclose(a.conj() @ U, 0)
                ev = np.linalg.eigvalsh(U.conj().T @ Hf @ U)
                worst_plane = min(worst_plane, ev[0])
        worst_pd = min(worst_pd, np.linalg.eigvalsh((S + S.conj().T) / 2)[0])
    print('float check: min eigenvalue of plane compressions %.3e ; min eigenvalue of -sum H %.3e'
          % (worst_plane, worst_pd))


if __name__ == '__main__':
    main()
