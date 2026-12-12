#!/usr/bin/env python3
"""Generate Cabello-type Alice families (track C3).

A *seed* is a 3x3 unitary O (columns = one Alice basis).  A *configuration*
is the standard basis (optional) plus copies D O for D in a set S of diagonal
phase matrices (coordinate signs, 4th or 6th roots of unity) and optionally
extra bases.  Seeds are deduplicated up to left/right monomial unitaries and
complex conjugation, which preserve the full-group copy families.

Seed families
  real   : rational orthogonal matrices, quaternion parametrisation, n <= NMAX
  eis    : unitary matrices with columns in Z[omega]^3 / sqrt(k)
  gauss  : unitary matrices with columns in Z[i]^3 / sqrt(k)
Output: JSON list of seeds {family, n_or_k, matrix:[[re,im]...]}.
"""
import argparse
import itertools
import json
import sys

import numpy as np

PERMS = [list(p) for p in itertools.permutations(range(3))]


def quat_rot(a, b, c, d):
    return np.array([
        [a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)],
        [2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)],
        [2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d]], dtype=np.int64)


def inv_key(U, dec=6):
    """Key of U up to left/right monomial unitaries (perms + any phases) and
    complex conjugation: |U_ij|^2 and the 4-cycle Bargmann invariants."""
    U = np.asarray(U, dtype=complex)
    best = None
    for cj in (False, True):
        V0 = U.conj() if cj else U
        for p in PERMS:
            for q in PERMS:
                V = V0[np.ix_(p, q)]
                A = np.round(np.abs(V) ** 2, dec) + 0.0
                Bs = []
                for i, j in itertools.combinations(range(3), 2):
                    for k, l in itertools.combinations(range(3), 2):
                        b = V[i, k] * V[j, l] * np.conj(V[i, l]) * np.conj(V[j, k])
                        Bs += [round(b.real, dec) + 0.0, round(b.imag, dec) + 0.0]
                key = tuple(A.ravel().tolist()) + tuple(Bs)
                if best is None or key < best:
                    best = key
    return best


def real_seeds(nmax):
    seeds = {}
    lim = int(np.sqrt(nmax)) + 1
    for a in range(0, lim + 1):
        for b in range(-lim, lim + 1):
            for c in range(-lim, lim + 1):
                for d in range(-lim, lim + 1):
                    n = a * a + b * b + c * c + d * d
                    if n == 0 or n > nmax:
                        continue
                    M = quat_rot(a, b, c, d)
                    g = int(np.gcd.reduce(M.ravel()))
                    M = M // g
                    nn = n // g
                    if nn == 1:
                        continue          # signed permutation: copies are trivial
                    pre = (nn, tuple(sorted(np.abs(M).ravel().tolist())))
                    U = M / nn
                    key = inv_key(U)
                    if key not in seeds:
                        seeds[key] = {'family': 'real', 'n': int(nn), 'int_matrix': M.tolist(),
                                      'matrix': [[[float(x), 0.0] for x in row] for row in U]}
    return list(seeds.values())


# ----------------------------------------------------------------- rings
def eis_elements(maxnorm):
    """Eisenstein integers x + y*omega with norm x^2 - x y + y^2 <= maxnorm."""
    w = np.exp(2j * np.pi / 3)
    out = []
    L = int(2 * np.sqrt(maxnorm)) + 2
    for x in range(-L, L + 1):
        for y in range(-L, L + 1):
            n = x * x - x * y + y * y
            if n <= maxnorm:
                out.append((n, complex(x + y * w)))
    return out


def gauss_elements(maxnorm):
    out = []
    L = int(np.sqrt(maxnorm)) + 1
    for x in range(-L, L + 1):
        for y in range(-L, L + 1):
            n = x * x + y * y
            if n <= maxnorm:
                out.append((n, complex(x, y)))
    return out


def ring_vectors(elems, k):
    """All vectors in R^3 with squared norm k, modulo units (rays)."""
    bynorm = {}
    for n, z in elems:
        bynorm.setdefault(n, []).append(z)
    vecs = []
    norms = sorted(bynorm)
    for n1 in norms:
        for n2 in norms:
            n3 = k - n1 - n2
            if n3 < 0 or n3 not in bynorm:
                continue
            for z1 in bynorm[n1]:
                for z2 in bynorm[n2]:
                    for z3 in bynorm[n3]:
                        vecs.append(np.array([z1, z2, z3]))
    # rays: dedupe up to unit phase
    rays = []
    keys = set()
    for v in vecs:
        u = v / np.sqrt(k)
        i0 = int(np.argmax(np.abs(u) > 1e-9))
        u = u * np.conj(u[i0]) / abs(u[i0])
        key = tuple(np.round(np.concatenate([u.real, u.imag]), 7).tolist())
        if key not in keys:
            keys.add(key)
            rays.append(u)
    return rays


def unitary_seeds(family, kmax, kmin=2):
    elems = eis_elements(kmax) if family == 'eis' else gauss_elements(kmax)
    seeds = {}
    for k in range(kmin, kmax + 1):
        rays = ring_vectors(elems, k)
        if not rays:
            continue
        R = np.array(rays)
        G = np.abs(R.conj() @ R.T) < 1e-9
        n = len(rays)
        cnt = 0
        for i in range(n):
            js = np.nonzero(G[i, i + 1:])[0] + i + 1
            for j in js:
                ks = np.nonzero(G[i, j + 1:] & G[j, j + 1:])[0] + j + 1
                for kk in ks:
                    U = np.array([rays[i], rays[j], rays[kk]]).T
                    # skip monomial (trivial) seeds
                    if np.all((np.abs(U) < 1e-9) | (np.abs(np.abs(U) - 1) < 1e-9)):
                        continue
                    key = inv_key(U)
                    cnt += 1
                    if key not in seeds:
                        seeds[key] = {'family': family, 'k': k,
                                      'matrix': [[[float(x.real), float(x.imag)] for x in row] for row in U]}
        print(family, 'k', k, 'rays', n, 'bases', cnt, 'classes so far', len(seeds), file=sys.stderr, flush=True)
    return list(seeds.values())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('family', choices=['real', 'eis', 'gauss'])
    ap.add_argument('--nmax', type=int, default=50)
    ap.add_argument('--kmin', type=int, default=2)
    ap.add_argument('--out', required=True)
    args = ap.parse_args()
    if args.family == 'real':
        seeds = real_seeds(args.nmax)
    else:
        seeds = unitary_seeds(args.family, args.nmax, args.kmin)
    # drop seeds that are real (already in the real family) from complex lists? keep but flag
    for s in seeds:
        M = np.array([[complex(*z) for z in row] for row in s['matrix']])
        s['is_real_up_to_phases'] = None
        s['abs2'] = np.round(np.abs(M) ** 2, 6).tolist()
    json.dump(seeds, open(args.out, 'w'), indent=0)
    print('seeds', len(seeds))


if __name__ == '__main__':
    main()
