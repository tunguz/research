#!/usr/bin/env python3
"""N1 audit: scope and representation checks (read-only on other folders).

  1. Re-derive the 4,942 assigned configurations directly from the round-one
     source files named in make_jobs.py and compare with jobs.json.
  2. Compare verify_wempty's exact library with this audit's independent exact
     library (indep_check.build_library) ray by ray (proportionality) and basis
     by basis.
  3. Check that every H entry in wcerts.json is a JSON string (no binary floats)
     and every idx/word entry is an int.
  4. Numerical margins (float, informational only): for each certificate the
     smallest eigenvalue of -(sum H) and the smallest eigenvalue of H_j
     compressed to a^perp, over all (word, ray).
Output: audit_scope.json
"""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SV = os.path.join(ROOT, 'attack/povm/survivors/results')
SR = os.path.join(ROOT, 'search/results')
AN = os.path.join(ROOT, 'round2/anystate')

import verify_wempty_copy as VW  # noqa: E402
import indep_check as IC  # noqa: E402


def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    res = {}
    # 1. scope
    src = {}
    reps = json.load(open(os.path.join(SV, 'e57_six_reps.json')))['reps']
    src['e57_six'] = set(('e57', tuple(i)) for i in reps)
    src['five_untested'] = set((l, tuple(i)) for l, i in json.load(open(os.path.join(SV, 'jobs_5x8_cg.json'))))
    near = set()
    for p in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
        for r in jl(os.path.join(SR, p)):
            near.add((r[0], tuple(r[1])))
    src['near5'] = near
    for lib in ('u12', 'real2', 'gauss2'):
        src['ext6_' + lib] = set((l, tuple(i)) for l, i in json.load(open(os.path.join(SV, 'jobs_cg_ext6_%s.json' % lib))))
    res['source_sizes'] = {k: len(v) for k, v in src.items()}
    allsrc = set().union(*src.values())
    res['union_size'] = len(allsrc)
    res['pairwise_overlaps'] = {a + '&' + b: len(src[a] & src[b]) for a in src for b in src if a < b and src[a] & src[b]}
    jobs = json.load(open(os.path.join(AN, 'results/jobs.json')))
    jk = set((j['lib'], tuple(j['idx'])) for j in jobs)
    res['jobs_equal_union_of_sources'] = (jk == allsrc)
    res['jobs_minus_sources'] = len(jk - allsrc)
    res['sources_minus_jobs'] = len(allsrc - jk)
    # 2. library comparison verify_wempty vs independent build
    libcmp = {}
    for lib in ('e57', 'gauss2', 'real2', 'u12'):
        Rv, Bv = VW.library(lib)
        Ri, Bi = IC.build_library(lib)
        ok = len(Rv) == len(Ri) and list(map(tuple, Bv)) == list(Bi)
        if ok:
            for a, b in zip(Rv, Ri):
                av = np.array([complex(float(x.p) + (float(x.q) * np.exp(2j * np.pi / 3) if x.eis else float(x.q) * 1j))
                               if isinstance(x, VW.Q) else sum(float(cc) * np.exp(1j * np.pi / 6) ** k for k, cc in enumerate(x.c))
                               for x in a])
                bv = np.array([IC.tocomplex(x) for x in b])
                av, bv = av / np.linalg.norm(av), bv / np.linalg.norm(bv)
                if abs(abs(np.vdot(av, bv)) - 1) > 1e-12:
                    ok = False
                    break
        libcmp[lib] = {'rays': len(Rv), 'bases': len(Bv), 'equal_to_independent_build': bool(ok)}
    res['library_vw_vs_independent'] = libcmp
    # 3. representation types
    data = json.load(open(os.path.join(AN, 'results/wcerts.json')))
    certs = data['certificates']
    bad_types = 0
    for c in certs:
        if not all(isinstance(i, int) for i in c['idx']):
            bad_types += 1
        if not all(isinstance(o, int) for w in c['words'] for o in w):
            bad_types += 1
        if not all(isinstance(t, str) for H in c['H'] for row in H for e in row for t in e):
            bad_types += 1
    res['entries_with_nonstandard_types'] = bad_types
    # 4. numerical margins (informational)
    w3 = np.exp(2j * np.pi / 3)
    lib_rays = {}
    for lib in ('e57', 'gauss2', 'real2', 'u12'):
        Ri, Bi = IC.build_library(lib)
        lib_rays[lib] = ([np.array([IC.tocomplex(x) for x in r]) for r in Ri], Bi)
    min_S, min_plane = [], []
    for c in certs:
        R, B = lib_rays[c['lib']]
        S = np.zeros((3, 3), complex)
        worst = np.inf
        for w, Hs in zip(c['words'], c['H']):
            H = np.array([[float(eval_frac(p)) + (float(eval_frac(q)) * w3 if c['lib'] == 'e57' else float(eval_frac(q)) * 1j)
                           for p, q in row] for row in Hs])
            S -= H
            for x, b in enumerate(c['idx']):
                a = R[B[b][w[x]]]
                a = a / np.linalg.norm(a)
                _, _, vh = np.linalg.svd(a.conj()[None, :])
                U = np.array([vh[1].conj(), vh[2].conj()]).T
                worst = min(worst, np.linalg.eigvalsh(U.conj().T @ H @ U).min())
        min_S.append(np.linalg.eigvalsh((S + S.conj().T) / 2).min())
        min_plane.append(worst)
    res['float_min_eig_minus_sumH'] = [float(np.min(min_S)), float(np.median(min_S))]
    res['float_min_plane_eig_over_all'] = float(np.min(min_plane))
    res['n_certs_with_plane_eig_below_1e-9'] = int(np.sum(np.array(min_plane) < 1e-9))
    json.dump(res, open(os.path.join(HERE, 'audit_scope.json'), 'w'), indent=1)
    for k, v in res.items():
        print(k, ':', v)


def eval_frac(s):
    from fractions import Fraction
    return Fraction(s)


if __name__ == '__main__':
    main()
