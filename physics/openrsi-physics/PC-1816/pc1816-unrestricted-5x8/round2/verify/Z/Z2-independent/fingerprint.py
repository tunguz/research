#!/usr/bin/env python3
"""Bookkeeping cross-check (numerical, invariant-based; necessary conditions only).

For the three class representatives of claim Z2, compute a fingerprint that is
invariant under unitaries, antiunitaries (complex conjugation) and relabelling
of bases/outcomes:
  F1 = sorted multiset of |<u,v>|^2 over ray pairs from different bases,
  F2 = sorted multiset of (Re B, |Im B|) of Bargmann invariants
       B = <u,v><v,w><w,u> over ray triples from three different bases.
Compare against every configuration stored in attack/povm/families/data/cfg_*.json
(after removing repeated bases).  A configuration with a different fingerprint
is certainly not unitarily/antiunitarily equivalent.  Reports
  * which cfg_eis Z6c configurations share the fingerprint (class completeness),
  * whether any non-Z6c stored configuration shares it ("new" check).
"""
import glob
import itertools
import json
import os

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
DATA = os.path.join(ROOT, 'attack', 'povm', 'families', 'data')
OUT = os.path.dirname(os.path.abspath(__file__))
REPS = {'c152': 'eis21_23:Z6c_13_o6', 'c157': 'eis21_23:Z6c_25_o6', 'c098': 'eis19_16:Z6c_15_o6'}
CLAIMED_MEMBERS = {'c152': ['eis21_23:Z6c_13_o6', 'eis21_23:Z6c_23_o6'],
                   'c157': ['eis21_23:Z6c_25_o6', 'eis21_23:Z6c_31_o6'],
                   'c098': ['eis19_16:Z6c_15_o6']}


def bases_of(entry):
    out = []
    for B in entry['alice']:
        M = np.array([[complex(*z) for z in u] for u in B])
        M = M / np.linalg.norm(M, axis=1, keepdims=True)
        dup = False
        for C in out:
            G = np.abs(M.conj() @ C.T)
            if np.allclose(np.sort(G.max(axis=1)), 1, atol=1e-8):
                dup = True
                break
        if not dup:
            out.append(M)
    return out


def fingerprint(bases, nd=6):
    R = np.vstack(bases)
    lab = np.repeat(np.arange(len(bases)), 3)
    Gm = R.conj() @ R.T  # Gm[i,j] = <u_i, u_j>
    n = len(R)
    f1 = []
    for i, j in itertools.combinations(range(n), 2):
        if lab[i] != lab[j]:
            f1.append(round(abs(Gm[i, j]) ** 2, nd))
    f2 = []
    for i, j, k in itertools.combinations(range(n), 3):
        if lab[i] != lab[j] and lab[j] != lab[k] and lab[i] != lab[k]:
            b = Gm[i, j] * Gm[j, k] * Gm[k, i]
            f2.append((round(b.real, nd) + 0.0, round(abs(b.imag), nd) + 0.0))
    return (len(bases), tuple(sorted(f1)), tuple(sorted(f2)))


def main():
    cfgs = {}
    src = {}
    for f in sorted(glob.glob(os.path.join(DATA, 'cfg_*.json'))):
        try:
            L = json.load(open(f))
        except Exception:
            continue
        for c in L:
            if isinstance(c, dict) and 'alice' in c and 'name' in c:
                if c['name'] not in cfgs:
                    cfgs[c['name']] = c
                    src[c['name']] = os.path.basename(f)
    reps_fp = {}
    for t, n in REPS.items():
        reps_fp[t] = fingerprint(bases_of(cfgs[n]))
    hits = {t: [] for t in REPS}
    n7 = 0
    for name, c in cfgs.items():
        b = bases_of(c)
        if len(b) != 7:
            continue
        n7 += 1
        fp = fingerprint(b)
        for t in REPS:
            if fp == reps_fp[t]:
                hits[t].append({'name': name, 'file': src[name]})
    res = {'n_configs_scanned': len(cfgs), 'n_seven_basis': n7, 'hits': hits}
    for t in REPS:
        names = sorted(h['name'] for h in hits[t])
        res[t] = {'same_fingerprint': names,
                  'claimed_members': CLAIMED_MEMBERS[t],
                  'members_complete_in_cfg_files': names == sorted(CLAIMED_MEMBERS[t]),
                  'non_Z6c_with_same_fingerprint': [h for h in hits[t] if ':Z6c_' not in h['name']]}
        print(t, res[t], flush=True)
    print('scanned', len(cfgs), 'configs,', n7, 'with 7 distinct bases')
    json.dump(res, open(os.path.join(OUT, 'fingerprint_results.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
