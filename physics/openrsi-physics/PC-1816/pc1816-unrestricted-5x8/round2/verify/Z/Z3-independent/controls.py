#!/usr/bin/env python3
"""Negative/positive controls for z3check.py (tests the tester).
 1. psd_on_perp and posdef against numpy eigenvalues on random exact matrices;
 2. corrupted certificates must FAIL: (a) a word with one outcome changed,
    (b) sign flip of an off-diagonal entry pair, (c) dead certificate with
    trace pushed to >= 0, (d) a certificate checked against a different class.
"""
import copy
import glob
import json
import os
import random
import sys
from fractions import Fraction as Fr

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import z3check as Z  # noqa: E402

random.seed(12345)


def rnd_elem(r=3):
    return (Fr(random.randint(-r, r)), Fr(random.randint(-r, r)))


def rnd_herm(r=3):
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        H[i][i] = (Fr(random.randint(-r, r)), Fr(0))
        for j in range(i + 1, 3):
            x = rnd_elem(r)
            H[i][j] = x
            H[j][i] = Z.cj(x)
    return H


def tonp(H):
    return np.array([[Z.tofloat(x) for x in row] for row in H])


def main():
    out = {}
    # 1. random tests
    mism_perp = 0
    mism_pd = 0
    n = 3000
    nposperp = 0
    npd = 0
    for t in range(n):
        H = rnd_herm(3)
        # add a PSD shift sometimes so both outcomes occur
        s = random.randint(0, 8)
        H = [[Z.add(H[i][j], (Fr(s), Fr(0))) if i == j else H[i][j] for j in range(3)] for i in range(3)]
        a = [rnd_elem(2) for _ in range(3)]
        if all(Z.isz(x) for x in a):
            continue
        Hn = tonp(H)
        an = np.array([Z.tofloat(x) for x in a])
        # orthonormal basis of a^perp
        U, S, Vh = np.linalg.svd(an.conj().reshape(1, 3))
        Vp = Vh.conj().T[:, 1:]
        ev = np.linalg.eigvalsh(Vp.conj().T @ Hn @ Vp)
        exact = Z.psd_on_perp(H, a)
        if abs(ev.min()) > 1e-9:
            if exact != (ev.min() > 0):
                mism_perp += 1
        nposperp += exact
        ev3 = np.linalg.eigvalsh(Hn)
        pd, _ = Z.posdef(H)
        if abs(ev3.min()) > 1e-9:
            if pd != (ev3.min() > 0):
                mism_pd += 1
        npd += pd
    out['random_tests'] = {'n': n, 'psd_on_perp_true': nposperp, 'posdef_true': npd,
                           'mismatch_psd_on_perp': mism_perp, 'mismatch_posdef': mism_pd}
    print(out['random_tests'], flush=True)

    # 2. corrupted certificates
    seeds = json.load(open(os.path.join(Z.FAM, 'seeds_eis21.json')))
    exs = [Z.exact_seed(s)[0] for s in seeds]
    classes = json.load(open(os.path.join(Z.PC, 'data', 'z6c_classes.json')))
    bycls = {c['class']: c for c in classes}

    def build(rep):
        seed, a, b, o = Z.parse_name(rep)
        return Z.dedup(Z.full_config(exs[seed], a, b)[0])

    def check_wempty(bases, cert):
        Hs = [[[Z.parse(e) for e in row] for row in H] for H in cert['H']]
        for w, H in zip(cert['words'], Hs):
            if len(w) != len(bases):
                return False
            ok, _ = Z.check_word_H(bases, w, H)
            if not ok:
                return False
        S = [[Z.Z0] * 3 for _ in range(3)]
        for H in Hs:
            S = [[Z.sub(S[i][j], H[i][j]) for j in range(3)] for i in range(3)]
        return Z.posdef(S)[0]

    def check_dead(bases, cert):
        H = [[Z.parse(e) for e in row] for row in cert['H']]
        if len(cert['word']) != len(bases):
            return False
        ok, _ = Z.check_word_H(bases, cert['word'], H)
        tr = Z.realpart_if_real(Z.add(Z.add(H[0][0], H[1][1]), H[2][2]))
        return ok and tr < 0

    wf = sorted(glob.glob(os.path.join(Z.PC, 'certs', 'wempty_c*.json')))
    df = sorted(glob.glob(os.path.join(Z.PC, 'certs', 'dead_c*.json')))
    res = {'word_changed_rejected': 0, 'word_changed_total': 0,
           'offdiag_flip_rejected': 0, 'offdiag_flip_total': 0,
           'dead_trace_rejected': 0, 'dead_trace_total': 0,
           'dead_word_changed_rejected': 0, 'dead_word_changed_total': 0,
           'cross_class_rejected': 0, 'cross_class_total': 0,
           'original_accepted': 0, 'original_total': 0}
    sample_w = random.sample(wf, 40)
    for f in sample_w:
        cert = json.load(open(f))
        bases = build(cert['rep'])
        res['original_total'] += 1
        res['original_accepted'] += check_wempty(bases, cert)
        # (a) change one outcome of one word
        c2 = copy.deepcopy(cert)
        j = random.randrange(len(c2['words']))
        x = random.randrange(len(c2['words'][j]))
        c2['words'][j][x] = (c2['words'][j][x] + 1) % 3
        res['word_changed_total'] += 1
        res['word_changed_rejected'] += not check_wempty(bases, c2)
        # (b) negate the imaginary-ish part: replace H[0][1] by its conjugate pair swap
        c3 = copy.deepcopy(cert)
        H = c3['H'][j]
        H[0][1], H[1][0] = H[1][0], H[0][1]
        res['offdiag_flip_total'] += 1
        res['offdiag_flip_rejected'] += not check_wempty(bases, c3)
        # (d) cross class
        other = random.choice([g for g in wf if g != f])
        oc = json.load(open(other))
        ob = build(oc['rep'])
        if len(ob) == len(bases):
            res['cross_class_total'] += 1
            res['cross_class_rejected'] += not check_wempty(ob, cert)
    for f in random.sample(df, 40):
        cert = json.load(open(f))
        bases = build(cert['rep'])
        res['original_total'] += 1
        res['original_accepted'] += check_dead(bases, cert)
        c2 = copy.deepcopy(cert)
        H = [[Z.parse(e) for e in row] for row in c2['H']]
        tr = Z.realpart_if_real(Z.add(Z.add(H[0][0], H[1][1]), H[2][2]))
        newd = H[0][0][0] - tr  # makes trace 0
        c2['H'][0][0] = [str(newd), '0']
        res['dead_trace_total'] += 1
        res['dead_trace_rejected'] += not check_dead(bases, c2)
        c4 = copy.deepcopy(cert)
        x = random.randrange(len(c4['word']))
        c4['word'][x] = (c4['word'][x] + 1) % 3
        res['dead_word_changed_total'] += 1
        res['dead_word_changed_rejected'] += not check_dead(bases, c4)
    out['corruption_tests'] = res
    print(res, flush=True)
    json.dump(out, open(os.path.join(Z.OUT, 'controls_results.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
