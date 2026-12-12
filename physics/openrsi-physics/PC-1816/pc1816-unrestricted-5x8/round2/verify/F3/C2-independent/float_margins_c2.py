#!/usr/bin/env python3
"""Floating-point cross-check (numpy, complex128) of the 69 W-emptiness
certificates: rays rebuilt in floating point from the configuration NAMES and
from the certificate labels; for each (H_j, ray a of w_j) the smallest
eigenvalue of H_j compressed to a^perp, and the smallest eigenvalue of
S = -(sum_j H_j).  Also checks numerically, for a random sample of PSD G,
that some certificate word has tr(G H_j) < 0 (as the certificate implies).
Run: python -B float_margins_c2.py <wcert_fourier.json> <out.json>
"""
import json
import sys
from fractions import Fraction as Fr

import numpy as np


def rays_from_name(name):
    fam, codes = name.split(':')
    N = int(fam.split('_')[0][4:])
    z = np.exp(2j * np.pi / N)
    w = np.exp(2j * np.pi / 3)
    F = np.array([[w ** (j * k) for k in range(3)] for j in range(3)]) / np.sqrt(3)
    bases = [np.eye(3, dtype=complex)]
    for c in codes.split('|'):
        e = [int(ch) for ch in c]
        bases.append(np.diag([z ** x for x in e]) @ F)
    return bases            # columns are rays


def ray_label(r):
    if r[0] == 'e':
        v = np.zeros(3, complex)
        v[r[1]] = 1
        return v
    z = np.exp(2j * np.pi / 12)
    return np.array([z ** n for n in r[1]]) / np.sqrt(3)


def main():
    certs = json.load(open(sys.argv[1]))
    rng = np.random.default_rng(12345)
    out = {}
    worst_plane = np.inf
    worst_S = np.inf
    for name in sorted(certs):
        c = certs[name]
        rays = [[ray_label(r) for r in B] for B in c['exact_rays']]
        nb = rays_from_name(name)
        # basis match (float, phase-insensitive)
        def basis_match(B, M):
            return all(any(abs(abs(np.vdot(u, M[:, k])) - 1) < 1e-12 for k in range(3)) for u in B)
        match = len(nb) == len(rays) and all(sum(basis_match(B, M) for M in nb) == 1 for B in rays)
        Hs = [np.array([[float(Fr(p)) + 1j * float(Fr(q)) for p, q in row] for row in H]) for H in c['H']]
        herm = max(np.abs(H - H.conj().T).max() for H in Hs)
        mins = []
        for H, wd in zip(Hs, c['words']):
            for x, o in enumerate(wd):
                a = rays[x][o]
                P = np.eye(3) - np.outer(a, a.conj()) / np.vdot(a, a).real
                ev = np.linalg.eigvalsh(P @ H @ P)
                # two eigenvalues belong to a^perp; the third (for a) is 0
                ev_perp = sorted(ev, key=lambda t: abs(t))[1:]
                mins.append(min(ev_perp) if len(ev_perp) else 0.0)
        S = -sum(Hs)
        lS = np.linalg.eigvalsh(S).min()
        # random PSD G (Haar-ish), certificate implies min_j tr(G H_j) < 0
        viol = 0
        for _ in range(2000):
            A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            k = rng.integers(1, 4)
            A[:, k:] = 0
            G = A @ A.conj().T
            G /= np.trace(G).real
            vals = [np.trace(G @ H).real for H in Hs]
            if min(vals) >= 0:
                viol += 1
        worst_plane = min(worst_plane, min(mins))
        worst_S = min(worst_S, lS)
        out[name] = {'basis_match_float': bool(match), 'max_herm_err': float(herm),
                     'min_plane_eig': float(min(mins)), 'min_eig_S': float(lS),
                     'random_G_without_negative_trace': viol}
        print(name, match, 'min plane eig %.3e' % min(mins), 'min eig S %.4f' % lS, 'viol', viol, flush=True)
    summ = {'n': len(out), 'all_match': all(v['basis_match_float'] for v in out.values()),
            'worst_min_plane_eig': worst_plane, 'worst_min_eig_S': worst_S,
            'total_random_G_violations': sum(v['random_G_without_negative_trace'] for v in out.values())}
    print('SUMMARY', summ)
    json.dump({'summary': summ, 'per_orbit': out}, open(sys.argv[2], 'w'), indent=1)


if __name__ == '__main__':
    main()
