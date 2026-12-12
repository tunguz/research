#!/usr/bin/env python3
"""Independent re-check (verifier C5-independent) of track F3's pairwise-incompatible
word sets at points G of W.

Method (own code, no import of the track's libraries; inputs read from the track's
data/ folder only):
  * rays rebuilt from data/cfg_mubF6.json / cfg_mubF12_s3.json; duplicate bases removed
    (same set of rays up to phase), order of first appearance; words = itertools.product
    order (setting 0 most significant), as in the track's Config;
  * for a pair of words (w, s) the cone of PSD matrices realisable by one Bob setting that
    excludes both is K(w,s) = sum over slot pairs (x, x') of PSD({a_x(w), a_x'(s)}^perp):
    a rank-one line conj(a x b) if a, b are not parallel, the plane a^perp if a ~ b;
  * dist(G, K) is computed by Lawson-Hanson NNLS (scipy.optimize.nnls) in the isometric
    R^9 embedding of 3x3 Hermitian matrices; planes are handled by column generation
    (add u u^dag for the most negative eigenvector u of U^dag Z U);
  * certificate of incompatibility: Z = -(residual)/|residual| (KKT separator).  We
    recompute viol = max(0, -min over lines c^dag Z c, -min over planes lambda_min(U^dag Z U))
    and accept iff margin = -tr(Z G) - viol * tr(G) > tol (tr G = 1, |Z|_F = 1).  The
    shifted matrix Z + viol*I is then a valid separator (nonnegative on every generator
    of K(w,s), negative on G), which proves G not in K(w,s).
A different algorithm (active-set NNLS + cutting planes) from the track's Clarabel SDPs.
Label: numerical (floating point, margins reported).
"""
import itertools
import json
import math
import os
import sys
import time

import numpy as np
from scipy.optimize import nnls

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUT = os.path.dirname(os.path.abspath(__file__))
S2 = math.sqrt(2.0)


def hvec(M):
    """Isometric embedding of a Hermitian 3x3 matrix into R^9 (Frobenius inner product)."""
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     S2 * M[0, 1].real, S2 * M[0, 1].imag,
                     S2 * M[0, 2].real, S2 * M[0, 2].imag,
                     S2 * M[1, 2].real, S2 * M[1, 2].imag])


def hmat(v):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = v[0], v[1], v[2]
    M[0, 1] = (v[3] + 1j * v[4]) / S2
    M[0, 2] = (v[5] + 1j * v[6]) / S2
    M[1, 2] = (v[7] + 1j * v[8]) / S2
    M[1, 0], M[2, 0], M[2, 1] = M[0, 1].conjugate(), M[0, 2].conjugate(), M[1, 2].conjugate()
    return M


def rank1vec(c):
    """hvec(c c^dag) for a batch of vectors c (n x 3)."""
    c = np.atleast_2d(c)
    a = np.abs(c) ** 2
    p01 = c[:, 0] * c[:, 1].conj()
    p02 = c[:, 0] * c[:, 2].conj()
    p12 = c[:, 1] * c[:, 2].conj()
    return np.stack([a[:, 0], a[:, 1], a[:, 2], S2 * p01.real, S2 * p01.imag,
                     S2 * p02.real, S2 * p02.imag, S2 * p12.real, S2 * p12.imag], axis=1)


def load_specs():
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(FAM, 'data', f))):
            specs[c['name']] = c['alice']
    return specs


def bases_of(spec):
    out = []
    for B in spec:
        R = [np.array([complex(*z) for z in v]) for v in B]
        R = [r / np.linalg.norm(r) for r in R]
        dup = False
        for B2 in out:
            if all(max(abs(np.vdot(r, r2)) for r2 in B2) > 1 - 1e-9 for r in R):
                dup = True
                break
        if not dup:
            out.append(R)
    for B in out:  # orthonormality sanity
        for a, b in itertools.combinations(B, 2):
            assert abs(np.vdot(a, b)) < 1e-9
    return out


def word_of(i, m):
    w = []
    for x in range(m):
        w.append((i // 3 ** (m - 1 - x)) % 3)
    return w


def plane_basis(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :])
    return np.array([vh[1].conj(), vh[2].conj()]).T  # columns orthonormal, orthogonal to a


def pair_generators(bases, wi, wj):
    m = len(bases)
    lines = []
    planes = []
    for x in range(m):
        a = bases[x][wi[x]]
        for xp in range(m):
            b = bases[xp][wj[xp]]
            if abs(abs(np.vdot(a, b)) - 1) < 1e-9:
                if not any(abs(abs(np.vdot(a, p)) - 1) < 1e-9 for p in planes):
                    planes.append(a)
            else:
                c = np.conj(np.cross(a, b))
                lines.append(c / np.linalg.norm(c))
    return np.array(lines) if lines else np.zeros((0, 3), dtype=complex), planes


def dist_to_cone(g, lines, planes, maxit=400, tol=1e-13):
    """Distance from g (=hvec(G), tr G = 1) to K = cone(lines) + sum PSD(planes).
    Returns dict with dist, separator margin, viol, iterations."""
    cols = [rank1vec(lines)] if len(lines) else []
    Us = [plane_basis(a) for a in planes]
    init = []
    for U in Us:
        for v in ([1, 0], [0, 1], [1, 1], [1, -1], [1, 1j], [1, -1j]):
            u = U @ (np.array(v, dtype=complex) / np.linalg.norm(v))
            init.append(u)
    if init:
        cols.append(rank1vec(np.array(init)))
    A = np.concatenate(cols, axis=0).T if cols else np.zeros((9, 0))
    it = 0
    while True:
        it += 1
        if A.shape[1]:
            lam, rn = nnls(A, g, maxiter=2000)
            r = g - A @ lam
        else:
            r = g.copy()
        rn = float(np.linalg.norm(r))
        if rn < 1e-11:
            return {'dist': rn, 'margin': -1.0, 'viol': 0.0, 'it': it, 'inK': True}
        Z = hmat(-r / rn)
        # violations of the separator on the true generators
        vals = []
        if len(lines):
            vals.append(float(np.min(np.real(np.einsum('ni,ij,nj->n', lines.conj(), Z, lines)))))
        worst_u, worst_e = None, 0.0
        for U in Us:
            M = U.conj().T @ Z @ U
            M = (M + M.conj().T) / 2
            e, V = np.linalg.eigh(M)
            vals.append(float(e[0]))
            if e[0] < worst_e:
                worst_e = e[0]
                worst_u = U @ V[:, 0]
        viol = max(0.0, -min(vals)) if vals else 0.0
        trZG = float(-r @ g / rn)
        margin = -trZG - viol * 1.0
        if worst_u is None or worst_e > -tol or it >= maxit:
            return {'dist': rn, 'margin': margin, 'viol': viol, 'it': it, 'inK': False}
        # add the most violated generators of every plane
        new = []
        for U in Us:
            M = U.conj().T @ Z @ U
            e, V = np.linalg.eigh((M + M.conj().T) / 2)
            if e[0] < -tol:
                new.append(U @ V[:, 0])
        A = np.concatenate([A, rank1vec(np.array(new)).T], axis=1)


def lp_separator(g, lines, planes, maxit=200, tol=1e-12):
    """Fallback: HiGHS LP (dual simplex) with cutting planes for the 2x2 PSD plane
    conditions: minimise tr(Z G) s.t. c^dag Z c >= 0 (lines), u^dag Z u >= 0 (cuts),
    -1 <= z_k <= 1.  Returns the post-hoc verified margin as in dist_to_cone."""
    from scipy.optimize import linprog
    Us = [plane_basis(a) for a in planes]
    rows = [rank1vec(lines)] if len(lines) else []
    init = []
    angs = np.linspace(0, np.pi, 7)[:-1]
    for U in Us:
        for th in np.linspace(0, np.pi / 2, 5):
            for ph in angs:
                init.append(U @ np.array([np.cos(th), np.exp(1j * ph) * np.sin(th)]))
    if init:
        rows.append(rank1vec(np.array(init)))
    R = np.concatenate(rows, axis=0)
    it = 0
    while True:
        it += 1
        res = linprog(g, A_ub=-R, b_ub=np.zeros(R.shape[0]), bounds=[(-1, 1)] * 9, method='highs-ds')
        if res.status != 0:
            return {'dist': float('nan'), 'margin': -1.0, 'viol': float('nan'), 'it': it, 'inK': False, 'lp_status': int(res.status)}
        z = res.x
        nz = float(np.linalg.norm(z))
        if nz < 1e-14 or -g @ z <= 1e-14:
            return {'dist': 0.0, 'margin': -1.0, 'viol': 0.0, 'it': it, 'inK': True, 'lp': True}
        Z = hmat(z / nz)
        vals = []
        if len(lines):
            vals.append(float(np.min(np.real(np.einsum('ni,ij,nj->n', lines.conj(), Z, lines)))))
        new = []
        for U in Us:
            M = U.conj().T @ Z @ U
            e, V = np.linalg.eigh((M + M.conj().T) / 2)
            vals.append(float(e[0]))
            if e[0] < -tol:
                new.append(U @ V[:, 0])
        viol = max(0.0, -min(vals)) if vals else 0.0
        margin = float(-g @ z / nz) - viol
        if not new or it >= maxit:
            return {'dist': float(-g @ z / nz), 'margin': margin, 'viol': viol, 'it': it, 'inK': False, 'lp': True}
        R = np.concatenate([R, rank1vec(np.array(new))], axis=0)


def check_record(args):
    os.environ['OMP_NUM_THREADS'] = '1'
    rec, bases, tol_margin = args
    m = len(bases)
    G = np.array([[complex(*z) for z in row] for row in rec['G']])
    G = (G + G.conj().T) / 2
    G = G / np.trace(G).real
    g = hvec(G)
    S = rec['indep_set']
    words = {i: word_of(i, m) for i in S}
    res = []
    t0 = time.time()
    for i, j in itertools.combinations(S, 2):
        lines, planes = pair_generators(bases, words[i], words[j])
        d = dist_to_cone(g, lines, planes)
        used = 'nnls'
        if not d['margin'] > tol_margin:
            d2 = lp_separator(g, lines, planes)
            used = 'lp'
            if d2['margin'] > d['margin']:
                d = d2
        nshared = sum(1 for x in range(m) if words[i][x] == words[j][x])
        res.append((i, j, d['dist'], d['margin'], d['viol'], d['it'], nshared, len(planes), used, bool(d.get('inK'))))
    cert = [(r_[0], r_[1]) for r_ in res if r_[3] > tol_margin]
    bad = [r_ for r_ in res if not r_[3] > tol_margin]
    # largest clique of certified pairs inside S (exact branch and bound; S is small)
    clique = max_clique(S, set(cert) | {(j, i) for (i, j) in cert})
    margins = [r[3] for r in res]
    return {'name': rec['name'], 'point': rec['point'], 'file': rec['file'], 'm': m, 't': rec['t'],
            'target': rec['target'], 'claimed_indep_lb': rec['indep_lb'], 'size': len(S),
            'pairs': len(res), 'pairs_certified': len(cert),
            'min_margin': min(margins) if margins else None,
            'max_iter': max(r[5] for r in res) if res else 0,
            'failed': [[int(b[0]), int(b[1]), float(b[2]), float(b[3]), float(b[4]), int(b[5]), int(b[6]), int(b[7]), b[8], b[9]] for b in bad],
            'n_lp_fallback': sum(1 for r_ in res if r_[8] == 'lp'),
            'certified_clique': len(clique), 'clique': clique,
            'eig': sorted(np.linalg.eigvalsh(G).tolist(), reverse=True),
            'seconds': round(time.time() - t0, 2)}


def max_clique(V, E):
    V = list(V)
    adj = {v: {u for u in V if u != v and (v, u) in E} for v in V}
    best = []

    def expand(R, P):
        nonlocal best
        if not P:
            if len(R) > len(best):
                best = list(R)
            return
        if len(R) + len(P) <= len(best):
            return
        for v in sorted(P, key=lambda u: -len(adj[u] & P)):
            if len(R) + len(P) <= len(best):
                return
            expand(R + [v], P & adj[v])
            P = P - {v}
    expand([], set(V))
    return best


def load_records():
    recs = []
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for l in open(os.path.join(FAM, 'data', fn)):
            r = json.loads(l)
            r['file'] = fn
            recs.append(r)
    return recs


def main():
    procs = int(os.environ.get('PROCS', '2'))
    tol_margin = 1e-9
    specs = load_specs()
    recs = [r for r in load_records() if r['point'] != 'I3']
    only = [a for a in sys.argv[1:] if not a.startswith('--')]
    if '--limit' in ' '.join(sys.argv):
        lim = int([a for a in sys.argv if a.startswith('--limit=')][0].split('=')[1])
        recs = recs[:lim]
    if only:
        recs = [r for r in recs if r['name'] in only]
    cache = {}
    jobs = []
    for r in recs:
        if r['name'] not in cache:
            cache[r['name']] = bases_of(specs[r['name']])
            assert len(cache[r['name']]) == r['m'], (r['name'], len(cache[r['name']]), r['m'])
        jobs.append((r, cache[r['name']], tol_margin))
    # big sets first for load balance
    jobs.sort(key=lambda j: -len(j[0]['indep_set']))
    outfn = os.path.join(OUT, os.environ.get('OUTNAME', 'pair_results.jsonl'))
    t0 = time.time()
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    with ctx.Pool(procs) as P, open(outfn, 'w') as f:
        for k, res in enumerate(P.imap_unordered(check_record, jobs, chunksize=1)):
            f.write(json.dumps(res) + '\n')
            f.flush()
            print('%6.0fs %3d/%d %s %s |S|=%d cert %d/%d clique %d target %d minmargin %.2e' % (
                time.time() - t0, k + 1, len(jobs), res['name'], res['point'], res['size'],
                res['pairs_certified'], res['pairs'], res['certified_clique'], res['target'],
                res['min_margin'] if res['min_margin'] is not None else float('nan')), flush=True)


if __name__ == '__main__':
    os.environ['OMP_NUM_THREADS'] = '1'
    os.environ['OPENBLAS_NUM_THREADS'] = '1'
    os.environ['VECLIB_MAXIMUM_THREADS'] = '1'
    main()
