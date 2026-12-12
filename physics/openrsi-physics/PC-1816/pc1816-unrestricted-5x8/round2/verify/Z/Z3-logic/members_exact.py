#!/usr/bin/env python3
"""Exact re-check of class membership for the classes carrying wempty/dead
certificates (claim Z3), plus a float re-check of the stored round-one
equivalences of the 'old' classes.

For each such class: every member has the same seed as the representative (the
member names encode seed and generator).  The member configuration is rebuilt
EXACTLY from the representative's certified seed columns and the member's own
generator, and compared exactly (parallel rays, as sets of bases) with
D P conj^c (rep config), where (perm, conj, phases) is the stored map and every
phase must be a multiple of pi/3 (then D has entries z^k in Z[omega]).
Uses the arithmetic of indep_check.py (same folder, written by this verifier).
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as IC  # noqa: E402


def apply_map(al, mp):
    if mp == 'identity':
        return al
    ks = []
    for p in mp['phases']:
        q = p / (np.pi / 3)
        k = int(round(q))
        assert abs(q - k) < 1e-9, 'phase not a multiple of pi/3'
        ks.append(k % 6)
    D = [IC.ZPOW[k] for k in ks]
    out = []
    for B in al:
        nb = []
        for v in B:
            w = [t.cj() for t in v] if mp['conj'] else list(v)
            w = [w[mp['perm'][i]] for i in range(3)]      # (P v)_i = v_{perm[i]}
            nb.append([D[i] * w[i] for i in range(3)])
        out.append(nb)
    return out


def same_bases_exact(A, B):
    if len(A) != len(B):
        return False
    used = [False] * len(B)
    for X in A:
        hit = False
        for j, Y in enumerate(B):
            if not used[j] and all(any(IC.parallel(u, v) for v in Y) for u in X):
                used[j] = True
                hit = True
                break
        if not hit:
            return False
    return True


def main():
    classes = json.load(open(os.path.join(IC.PC, 'data', 'z6c_classes.json')))
    certdir = os.path.join(IC.PC, 'certs')
    done = {}
    bad = []
    nmem = 0
    for f in sorted(os.listdir(certdir)):
        if not (f.startswith('wempty_c') or f.startswith('dead_c')):
            continue
        k = int(f.split('_c')[1].split('.')[0])
        if k in done:
            continue
        cert = json.load(open(os.path.join(certdir, f)))
        cl = classes[k]
        cols = [[IC.P(t) for t in col] for col in cert['seed_columns_Zomega']]
        rep = IC.exact_config(cols, cert['gen'])
        ok = True
        for mname in cl['members']:
            sname, var = mname.split(':')
            assert int(sname.split('_')[1]) == cert['seed'], 'member from another seed'
            ab = var.split('_')[1]
            mem = IC.exact_config(cols, [int(ab[0]), int(ab[1])])
            img = apply_map(rep, cl['maps'][mname])
            nmem += 1
            if not same_bases_exact(img, mem):
                ok = False
                bad.append((k, mname))
        done[k] = ok
        print('class', k, 'members', len(cl['members']), 'exact maps OK' if ok else 'FAIL', flush=True)

    # float re-check of stored round-one equivalences for 'old' classes
    FAMD = IC.FAMD
    cfgs = {}
    for fn in os.listdir(FAMD):
        if fn.startswith('cfg_') and fn.endswith('.json'):
            for c in json.load(open(os.path.join(FAMD, fn))):
                cfgs.setdefault(c['name'], c)
    z6 = {c['name']: c for c in json.load(open(os.path.join(FAMD, 'cfg_eis.json'))) if ':Z6c_' in c['name']}
    old_ok, old_bad = [], []
    for cl in classes:
        if not cl['evaluated_monomial_equiv'] and not cl['evaluated_unitary_equiv']:
            continue
        rep = IC.distinct_f(IC.stored_alice(z6[cl['rep']]))
        good = []
        for e in cl['evaluated_monomial_equiv']:
            ev = IC.distinct_f(IC.stored_alice(cfgs[e['name']]))
            mp = e['map']  # diag(e^{i phi}) P conj^c (ev) = rep
            Pm = np.eye(3)[mp['perm']]
            D = np.diag(np.exp(1j * np.array(mp['phases'])))
            img = [[D @ (Pm @ (np.conj(v) if mp['conj'] else v)) for v in B] for B in ev]
            if IC.bases_equal_f(img, rep, 1e-7):
                good.append(e['name'])
        for e in cl['evaluated_unitary_equiv']:
            ev = IC.distinct_f(IC.stored_alice(cfgs[e['name']]))
            mp = e['map']  # V = rows conj(beta_i), beta = ev basis std_image_basis; D P conj^c(rep) = V ev
            beta = ev[mp['std_image_basis']]
            V = np.array([np.conj(IC.nrm(v)) for v in beta])
            ev2 = [[V @ v for v in B] for B in ev]
            Pm = np.eye(3)[mp['perm']]
            D = np.diag(np.exp(1j * np.array(mp['phases'])))
            img = [[D @ (Pm @ (np.conj(v) if mp['conj'] else v)) for v in B] for B in rep]
            if IC.bases_equal_f(img, ev2, 1e-7):
                good.append(e['name'])
        (old_ok if good else old_bad).append((cl['class'], good[:3]))
    res = {'classes_checked_exact': len(done), 'members_checked_exact': nmem, 'bad_exact': bad,
           'old_classes_with_verified_round_one_equivalence': len(old_ok), 'old_classes_unverified': old_bad,
           'old_examples': old_ok[:10]}
    print(json.dumps(res), flush=True)
    json.dump(res, open(os.path.join(IC.OUT, 'members_exact.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
