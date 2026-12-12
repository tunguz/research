#!/usr/bin/env python3
"""Symmetrised column generation (all Bob POVMs, G = I) with Farley bounds.

Symmetries: monomial unitaries P diag(1, z2, z3) (z in 6th roots), optionally
composed with complex conjugation, that map the set of Alice bases onto
itself; they permute Alice rays and hence words, and map POVM-feasible word
sets to POVM-feasible word sets (G = I is invariant).  Every column found by
pricing is added together with all its images, so the restricted master LP is
group-invariant.  Farley bound sum(mu)/max(1, U) at each iteration is valid.
Usage: cg_sym.py CFGFILE NAME [minutes]
"""
import itertools
import json
import os
import sys
import time
import warnings

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
sys.path.insert(0, FAM)
OUT = os.path.dirname(os.path.abspath(__file__))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_farley as CF  # noqa: E402

warnings.filterwarnings('ignore')


def ray_index(C, v):
    for s, a in enumerate(C.rays):
        if abs(abs(np.vdot(a, v)) - 1) < 1e-8:
            return s
    return None


def symmetry_word_perms(C, G=None):
    z = [np.exp(2j * np.pi * k / 6) for k in range(6)]
    perms = []
    seen = set()
    nb = len(C.words)
    widx = {w: i for i, w in enumerate(C.words)}
    for P in itertools.permutations(range(3)):
        Pm = np.eye(3)[list(P)]
        for a in range(6):
            for b in range(6):
                U = Pm @ np.diag([1, z[a], z[b]])
                if G is not None:
                    Gc = G
                    if not (np.allclose(U @ G @ U.conj().T, G, atol=1e-9) and np.allclose(U @ G.conj() @ U.conj().T, G, atol=1e-9)):
                        continue
                for cj in (False, True):
                    # image of slot s: ray U a (or U conj(a))
                    img = []
                    ok = True
                    for s, r in enumerate(C.rays):
                        v = U @ (np.conj(r) if cj else r)
                        t = ray_index(C, v)
                        if t is None:
                            ok = False
                            break
                        img.append(t)
                    if not ok:
                        continue
                    # must map bases to bases (slot (x,o) -> (x',o'))
                    xmap = {}
                    for s, t in enumerate(img):
                        x, o = C.slot[s]
                        x2, o2 = C.slot[t]
                        if xmap.setdefault(x, x2) != x2:
                            ok = False
                            break
                    if not ok or len(set(xmap.values())) != C.m:
                        continue
                    # word permutation
                    wp = []
                    for w in C.words:
                        w2 = [None] * C.m
                        for x, o in enumerate(w):
                            s = C.slot.index((x, o))
                            x2, o2 = C.slot[img[s]]
                            w2[x2] = o2
                        wp.append(widx[tuple(w2)])
                    key = tuple(wp)
                    if key not in seen:
                        seen.add(key)
                        perms.append(wp)
    return perms


def apply_perm(mask, wp):
    out = 0
    x = mask
    while x:
        low = x & -x
        out |= 1 << wp[low.bit_length() - 1]
        x ^= low
    return out


def main():
    import povm_check as PC
    cfgfile, nm = sys.argv[1], sys.argv[2]
    minutes = float(sys.argv[3]) if len(sys.argv) > 3 else 15
    G = None
    if len(sys.argv) > 4:
        G = np.diag([float(x) for x in sys.argv[4].split(',')]).astype(complex)
        G = 3 * G / np.trace(G).real
    cfgs = {c['name']: c for c in json.load(open(cfgfile))}
    al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
    C = FC.Config(al)
    nb = len(C.words)
    t0 = time.time()
    perms = symmetry_word_perms(C, G)
    print('symmetries', len(perms), '%.0fs' % (time.time() - t0), flush=True)
    cone = PC.Cone(C, G)
    if G is not None:
        exc = RE.word_excludable(C, cone)
        print('unexcludable at G', nb - FC.popcount(exc), flush=True)
        if nb - FC.popcount(exc) > 0:
            print(json.dumps({'name': nm, 'G': sys.argv[4], 'verdict': 'some word not excludable at this G'}))
            return
    base = (list(C.candidate_masks(include_free=False)) if G is None else []) + [1 << i for i in range(nb)]
    cols = FC.maximal_masks(base)
    best_lb = 0.0
    tag = nm.replace(':', '_').replace('|', '-') + ('' if G is None else '_G' + sys.argv[4].replace(',', '-'))
    logp = os.path.join(OUT, 'repro_cgsym_%s.log' % tag)
    log = open(logp, 'w')
    res = None
    for it in range(100000):
        val, mu = PC.lp_dual(cols, nb)
        best, bestT, U, nodes, exact = CF.price_best_first(C, mu, cone, 5000)
        lb = float(mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'restricted_lp': float(val), 'price_best': float(best), 'price_upper': float(U),
               'exact': exact, 'farley_lb': lb, 'best_lb': best_lb, 'ncols': len(cols), 'time': round(time.time() - t0, 1)}
        print(json.dumps(rec), file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            res = {'lp': float(val), 'complete': True, 'best_lb': max(best_lb, float(val))}
            break
        if bestT is not None and best > 1 + 1e-7:
            c = RE.closure_of(cone, nb, bestT[1])
            cols = FC.maximal_masks(cols + [apply_perm(c, wp) for wp in perms])
        if time.time() - t0 > minutes * 60:
            res = {'lp_restricted': float(val), 'complete': False, 'best_lb': best_lb}
            break
    k, sol = FC.milp_min_cover(cols, nb, time_limit=120)
    res.update({'G_diag': None if G is None else sys.argv[4], 'name': nm, 'm': C.m, 'target': RE.target_for(C.m), 'symmetries': len(perms), 'iters': it + 1,
                'ncols': len(cols), 'int_upper': k,
                'int_sizes': None if sol is None else sorted((FC.popcount(x) for x in sol), reverse=True)})
    outp = os.path.join(OUT, 'repro_cgsym_%s.json' % tag)
    res['cover_masks_hex'] = None if sol is None else [hex(x) for x in sol]
    res['last_mu'] = [float(v) for v in mu]
    res['cols_hex'] = [hex(x) for x in cols]
    json.dump(res, open(outp, 'w'))
    print(json.dumps(res), flush=True)


if __name__ == '__main__':
    main()
