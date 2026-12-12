#!/usr/bin/env python3
"""Positive controls for the pairwise-incompatible-set bound (skeptic C6-stress).

At G = I the true minimum number of Bob settings is known for:
  Cabello  mubF6_s4:000|003|012|015       : 9  (fractional cover 9)
  seven-basis mubF6_s6:000|001|002|003|004|005 : fractional cover 7 (round one)
so ANY valid pairwise-incompatible word set at G = I has size <= 9, resp. <= 7.
Mode 'mine': greedy sets built with the independent LP + shifted-certificate
pair test of pairverify.py (a word joins only if every pair is CERTIFIED).
Mode 'f3': greedy sets built with track F3's own code (cgpt.indep_bound with
the Cone SDP verdicts), imported read-only from F3's folder (run with -B).
Also: the same two greedy tests at a tested near-I point, to compare sizes.
"""
import itertools
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairverify as PV  # noqa: E402

F3 = PV.F3


def greedy_mine(name, G, tries, tmax, seed=0):
    al = PV.build_from_name(name)
    words = list(itertools.product(*[range(3) for _ in al]))
    nb = len(words)
    G = 3 * G / np.trace(G).real
    rng = np.random.default_rng(seed)
    cache = {}

    def incompatible(i, j):
        k = (min(i, j), max(i, j))
        if k not in cache:
            rw = [al[x][o] for x, o in enumerate(words[i])]
            rs = [al[x][o] for x, o in enumerate(words[j])]
            lines, planes = PV.pair_cone(rw, rs)
            st, _ = PV.separate(G, lines, planes)
            cache[k] = (st == 'certified')
        return cache[k]

    best = []
    t0 = time.time()
    sizes = []
    for t in range(tries):
        S = []
        for w in rng.permutation(nb):
            if all(incompatible(int(w), s) for s in S):
                S.append(int(w))
        sizes.append(len(S))
        if len(S) > len(best):
            best = S
        if time.time() - t0 > tmax:
            break
    return best, sizes, len(cache), round(time.time() - t0, 1)


def greedy_f3(name, G, tries, tmax, seed=0):
    sys.path.insert(0, os.path.join(F3, 'lib'))
    sys.path.insert(0, F3)
    import fam_common as FC
    import run_eval as RE
    import povm_check as PCk
    import cgpt
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(F3, 'data', f))):
            specs[c['name']] = c['alice']
    C = FC.Config(FC.distinct_bases(RE.to_alice(specs[name])))
    G = 3 * G / np.trace(G).real
    cone = PCk.Cone(C, G)
    el = cgpt.elig_table(C, cone)
    rng = np.random.default_rng(seed)
    t0 = time.time()
    S, nt = cgpt.indep_bound(cone, el, len(C.words), rng, tries=tries, tmax=tmax)
    return S, nt, len(cone.cache), round(time.time() - t0, 1)


def job(a):
    mode, name, G, tries, tmax, label = a
    G = np.array(G, dtype=complex)
    if mode == 'mine':
        S, sizes, npairs, tm = greedy_mine(name, G, tries, tmax)
        return {'mode': mode, 'name': name, 'G': label, 'best': len(S), 'set': S, 'sizes': sizes, 'pair_tests': npairs, 'time': tm}
    S, nt, nsdp, tm = greedy_f3(name, G, tries, tmax)
    return {'mode': mode, 'name': name, 'G': label, 'best': len(S), 'set': S, 'tries': nt, 'sdps': nsdp, 'time': tm}


if __name__ == '__main__':
    import multiprocessing as mp
    for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
        os.environ[k] = '1'
    os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
    which = sys.argv[1] if len(sys.argv) > 1 else 'cab'
    I = np.eye(3).tolist()
    jobs = []
    if which == 'cab':
        jobs = [('mine', 'mubF6_s4:000|003|012|015', I, 200, 120, 'I'),
                ('f3', 'mubF6_s4:000|003|012|015', I, 40, 120, 'I')]
    elif which == 'seven':
        jobs = [('mine', 'mubF6_s6:000|001|002|003|004|005', I, 50, 400, 'I'),
                ('f3', 'mubF6_s6:000|001|002|003|004|005', I, 5, 400, 'I')]
    out = []
    with mp.get_context('spawn').Pool(2) as pool:
        for o in pool.imap_unordered(job, jobs):
            print(json.dumps({k: v for k, v in o.items() if k != 'set'}), flush=True)
            out.append(o)
    json.dump(out, open(os.path.join(HERE, 'poscontrol_%s.json' % which), 'w'), indent=1)
