#!/usr/bin/env python3
"""Independent re-check (verifier C5-stress) of the pairwise-incompatible word
sets S stored by track F3 in round2/fourier/family/data/points2*.jsonl.

Nothing from the track's code is imported.  Rays are rebuilt EXACTLY from the
cfg JSON (each entry snapped to 0, 1 or zeta6^k/sqrt3 and checked), words are
indexed as itertools.product over the distinct bases (first occurrence kept).

For a pair of words (w, s) the set {w, s} is excludable by one Bob setting at
G iff G is in K(w,s) = cone{p p^dag : p = perp(a,b), a in w, b in s, a not
parallel to b} + sum_{a in w and s} PSD(a^perp).

(1) Numerical: the SOCP   min tr(Z G)  s.t.  Z in K(w,s)^*,  ||Z||_F <= 1
    (Clarabel native API) equals -dist_F(G, K(w,s)) (G scaled to trace 3).
(2) Exact: Z' = Z + eps*I with eps = dist/6 is rounded to a Hermitian matrix
    with entries in Q(omega) (off-diagonal x + y*i*sqrt3, x,y rational with
    denominator 10^12) and checked in exact integer arithmetic:
       p^dag Z' p > 0 for every line (an exact rational),
       U^dag Z' U PSD on every shared plane (exact 2x2 test),
       tr(Z' G) < 0 with G the stored floats taken as exact rationals
       (Hermitian part), sign test in Q(sqrt3).
    A pair passing (2) is not jointly excludable at that exact G.
Usage: pairdist.py OUT.jsonl [--exact] [--files=a,b] [--procs=2] [--only=NAME]
"""
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family/data'
S3 = math.sqrt(3.0)
SCALE = 10 ** 12


# ------------------------------------------------------------ exact Q(omega)
# element (x, y) of integers means x + y*s with s = i*sqrt(3), s^2 = -3
def qm(a, b):
    return (a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qa(a, b):
    return (a[0] + b[0], a[1] + b[1])


def qs(a, b):
    return (a[0] - b[0], a[1] - b[1])


def qc(a):
    return (a[0], -a[1])


Z0 = (0, 0)
# 2*zeta6^k in Q(omega): zeta6 = (1 + s)/2
TWO_ZETA6 = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]


def snap_entry(z):
    """Exact 2*sqrt3*z as an element of Z[s] (z = 0, 1 or zeta6^k/sqrt3)."""
    if abs(z) < 1e-9:
        return Z0
    if abs(z - 1) < 1e-9:
        return (2, 0)          # standard basis vector scaled by 2 (scale is irrelevant per ray)
    w = z * S3
    assert abs(abs(w) - 1) < 1e-9, z
    k = int(round(np.angle(w) / (np.pi / 3))) % 6
    assert abs(w - np.exp(1j * np.pi * k / 3)) < 1e-9, z
    return TWO_ZETA6[k]


def to_complex(e):
    return complex(e[0], e[1] * S3)


def cross_q(a, b):
    return (qs(qm(a[1], b[2]), qm(a[2], b[1])),
            qs(qm(a[2], b[0]), qm(a[0], b[2])),
            qs(qm(a[0], b[1]), qm(a[1], b[0])))


def is_zero_vec(v):
    return all(e == Z0 for e in v)


def conj_vec(v):
    return tuple(qc(e) for e in v)


def exact_rays(spec):
    """Distinct bases in order of first appearance; each ray exact (Z[s]^3)."""
    bases, keys = [], []
    for B in spec:
        R = [tuple(snap_entry(complex(*z)) for z in v) for v in B]
        # key: unordered set of rays up to phase -> canonical: normalise by first nonzero entry numerically
        fl = []
        for r in R:
            c = np.array([to_complex(e) for e in r])
            c = c / np.linalg.norm(c)
            k = int(np.argmax(np.abs(c) > 1e-9))
            c = c * np.conj(c[k]) / abs(c[k])
            fl.append(tuple(np.round(np.concatenate([c.real, c.imag]), 7).tolist()))
        key = tuple(sorted(fl))
        if key not in keys:
            keys.append(key)
            bases.append(R)
    # sanity: orthonormal bases exactly (a^dag b = 0)
    for R in bases:
        for a, b in itertools.combinations(R, 2):
            ip = Z0
            for i in range(3):
                ip = qa(ip, qm(qc(a[i]), b[i]))
            assert ip == Z0, 'basis not orthogonal exactly'
    return bases


# ------------------------------------------------------------ numerics
HB = []
for (j, k, kind) in [(0, 0, 'd'), (1, 1, 'd'), (2, 2, 'd'), (0, 1, 'r'), (0, 1, 'i'), (0, 2, 'r'), (0, 2, 'i'), (1, 2, 'r'), (1, 2, 'i')]:
    E = np.zeros((3, 3), dtype=complex)
    if kind == 'd':
        E[j, j] = 1
    elif kind == 'r':
        E[j, k] = 1
        E[k, j] = 1
    else:
        E[j, k] = 1j
        E[k, j] = -1j
    HB.append(E)
HB = np.array(HB)
FW = np.array([1, 1, 1] + [math.sqrt(2)] * 6)


def Zof(z):
    return np.tensordot(z, HB, axes=1)


def pair_structure(w, s, bases):
    """Exact lines p = conj(cross(a, b)) and shared rays for the word pair."""
    lines, shared = [], []
    for x, o in enumerate(w):
        a = bases[x][o]
        for y, q in enumerate(s):
            b = bases[y][q]
            c = cross_q(a, b)
            if is_zero_vec(c):
                if not any(is_zero_vec(cross_q(a, t)) for t in shared):
                    shared.append(a)
            else:
                lines.append(conj_vec(c))
    return lines, shared


def plane_basis_exact(a):
    """Two independent exact vectors spanning a^perp (conj(cross(a, e_j)))."""
    E = [((2, 0), Z0, Z0), (Z0, (2, 0), Z0), (Z0, Z0, (2, 0))]
    cand = [conj_vec(cross_q(a, e)) for e in E]
    cand = [c for c in cand if not is_zero_vec(c)]
    for u, v in itertools.combinations(cand, 2):
        if not is_zero_vec(cross_q(u, v)):
            return u, v
    raise AssertionError('no plane basis')


def solve_pair(G3, lines_c, planes_U):
    """min tr(ZG) over Z in K^*, ||Z||_F <= 1.  Returns (value, z, status)."""
    import clarabel
    import scipy.sparse as sp
    q = np.array([np.real(np.trace(E @ G3)) for E in HB])
    rows, b, cones = [], [], []
    if lines_c:
        L = np.array([[np.real(np.conj(p) @ E @ p) for E in HB] for p in lines_c])
        rows.append(-L)
        b.append(np.zeros(len(lines_c)))
        cones.append(clarabel.NonnegativeConeT(len(lines_c)))
    for U in planes_U:
        M = np.array([U.conj().T @ E @ U for E in HB])   # 9 x 2 x 2
        R = np.array([M[:, 0, 0].real + M[:, 1, 1].real, M[:, 0, 0].real - M[:, 1, 1].real,
                      2 * M[:, 0, 1].real, 2 * M[:, 0, 1].imag])
        rows.append(-R)
        b.append(np.zeros(4))
        cones.append(clarabel.SecondOrderConeT(4))
    R = np.vstack([np.zeros((1, 9)), -np.diag(FW)])
    rows.append(R)
    bb = np.zeros(10)
    bb[0] = 1.0
    b.append(bb)
    cones.append(clarabel.SecondOrderConeT(10))
    A = sp.csc_matrix(np.vstack(rows))
    bvec = np.concatenate(b)
    P = sp.csc_matrix((9, 9))
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-10
    st.tol_gap_rel = 1e-10
    st.tol_feas = 1e-10
    solver = clarabel.DefaultSolver(P, q, A, bvec, cones, st)
    sol = solver.solve()
    return float(sol.obj_val), np.array(sol.x), str(sol.status)


def exact_check(z, eps, lines_q, shared_q, Gq):
    """Round Z + eps I into Q(omega) entries and verify exactly.  Returns (ok, info)."""
    Zc = Zof(z) + eps * np.eye(3)
    D = [int(round(Zc[i, i].real * SCALE)) for i in range(3)]
    Off = {}
    for (j, k) in [(0, 1), (0, 2), (1, 2)]:
        v = Zc[j, k]
        Off[(j, k)] = (int(round(v.real * SCALE)), int(round(v.imag / S3 * SCALE)))
    # exact matrix (scaled by SCALE): entries in Z[s]
    Zq = [[None] * 3 for _ in range(3)]
    for i in range(3):
        Zq[i][i] = (D[i], 0)
    for (j, k), e in Off.items():
        Zq[j][k] = e
        Zq[k][j] = qc(e)

    def quad(u, v):          # u^dag Z v
        acc = Z0
        for j in range(3):
            if u[j] == Z0:
                continue
            cj = qc(u[j])
            for k in range(3):
                if v[k] == Z0:
                    continue
                acc = qa(acc, qm(cj, qm(Zq[j][k], v[k])))
        return acc
    minline = None
    for p in lines_q:
        val = quad(p, p)
        assert val[1] == 0
        if val[0] <= 0:
            return False, {'reason': 'line'}
        minline = val[0] if minline is None else min(minline, val[0])
    for a in shared_q:
        u, v = plane_basis_exact(a)
        m00, m11, m01 = quad(u, u), quad(v, v), quad(u, v)
        assert m00[1] == 0 and m11[1] == 0
        det = m00[0] * m11[0] - qm(m01, qc(m01))[0]
        if m00[0] < 0 or m11[0] < 0 or det < 0:
            return False, {'reason': 'plane'}
    # tr(Z G) = sum_jk Z_jk G_kj ; Z_jk = (X + Y s)/SCALE, G_kj = gr + i gi (exact rationals)
    A = Fraction(0)
    B = Fraction(0)
    for j in range(3):
        for k in range(3):
            X, Y = Zq[j][k]
            gr, gi = Gq[k][j]
            # (X + i sqrt3 Y)(gr + i gi): real part = X gr - sqrt3 Y gi
            A += X * gr
            B += -Y * gi
    # sign of A + B sqrt3 < 0 ?
    if A <= 0 and B <= 0:
        neg = (A < 0 or B < 0)
    elif A >= 0 and B >= 0:
        neg = False
    elif A < 0:      # B > 0: negative iff A^2 > 3 B^2
        neg = A * A > 3 * B * B
    else:            # A > 0, B < 0: negative iff 3 B^2 > A^2
        neg = 3 * B * B > A * A
    if not neg:
        return False, {'reason': 'trace'}
    return True, {'trZG': float(A + B * Fraction(S3))}


def load_specs():
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(FAM, f))):
            specs[c['name']] = c['alice']
    return specs


def check_record(args):
    rec, do_exact, thr = args
    os.environ['OMP_NUM_THREADS'] = '1'
    specs = load_specs()
    bases = exact_rays(specs[rec['name']])
    words = list(itertools.product(*[range(3) for _ in bases]))
    Gf = np.array([[complex(*z) for z in row] for row in rec['G']])
    Gh = (Gf + Gf.conj().T) / 2
    G3 = 3 * Gh / np.trace(Gh).real
    # exact Hermitian part of the stored G
    Gq = [[None] * 3 for _ in range(3)]
    for j in range(3):
        for k in range(3):
            gr = (Fraction(rec['G'][j][k][0]) + Fraction(rec['G'][k][j][0])) / 2
            gi = (Fraction(rec['G'][j][k][1]) - Fraction(rec['G'][k][j][1])) / 2
            Gq[j][k] = (gr, gi)
    S = rec['indep_set']
    t0 = time.time()
    failed_num, failed_exact, dists = [], [], []
    statuses = {}
    for i, j in itertools.combinations(S, 2):
        lines_q, shared_q = pair_structure(words[i], words[j], bases)
        lines_c = []
        for p in lines_q:
            c = np.array([to_complex(e) for e in p])
            lines_c.append(c / np.linalg.norm(c))
        planes_U = []
        for a in shared_q:
            c = np.array([to_complex(e) for e in a])
            c = c / np.linalg.norm(c)
            _, _, vh = np.linalg.svd(c.conj()[None, :])
            planes_U.append(np.array([vh[1].conj(), vh[2].conj()]).T)
        val, z, st = solve_pair(G3, lines_c, planes_U)
        statuses[st] = statuses.get(st, 0) + 1
        dist = -val
        dists.append(dist)
        if not (st.startswith('Solved') or st.startswith('AlmostSolved')) or dist < thr:
            failed_num.append([i, j, dist, st])
            failed_exact.append([i, j])
            continue
        if do_exact:
            ok, info = exact_check(z, dist / 6.0, lines_q, shared_q, Gq)
            if not ok:
                failed_exact.append([i, j])
    # certified bound: |S| minus a minimum vertex cover of the failed-pair graph
    def min_vc(edges):
        verts = sorted({v for e in edges for v in e[:2]})
        if not edges:
            return 0
        if len(verts) <= 20:
            for k in range(len(verts) + 1):
                for C in itertools.combinations(verts, k):
                    Cs = set(C)
                    if all(e[0] in Cs or e[1] in Cs for e in edges):
                        return k
        return len(edges)
    out = {'name': rec['name'], 'point': rec['point'], 'file': rec.get('file'), 'm': len(bases), 't': rec.get('t'),
           'size': len(S), 'pairs': len(S) * (len(S) - 1) // 2,
           'min_dist': min(dists) if dists else None, 'statuses': statuses,
           'failed_numeric': failed_num, 'numeric_bound': len(S) - min_vc(failed_num),
           'exact_checked': bool(do_exact), 'failed_exact': failed_exact,
           'exact_bound': (len(S) - min_vc(failed_exact)) if do_exact else None,
           'time': round(time.time() - t0, 2)}
    return out


def main():
    out = sys.argv[1]
    do_exact = '--exact' in sys.argv
    files = ['points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl']
    procs = 2
    only = None
    thr = 1e-7
    for a in sys.argv[2:]:
        if a.startswith('--files='):
            files = a.split('=', 1)[1].split(',')
        if a.startswith('--procs='):
            procs = int(a.split('=', 1)[1])
        if a.startswith('--only='):
            only = a.split('=', 1)[1]
    recs = []
    for fn in files:
        p = fn if os.path.isabs(fn) else os.path.join(FAM, fn)
        for l in open(p):
            r = json.loads(l)
            r['file'] = os.path.basename(fn)
            if only and r['name'] != only:
                continue
            if r.get('indep_set'):
                recs.append(r)
    done = set()
    if os.path.exists(out):
        for l in open(out):
            r = json.loads(l)
            done.add((r['name'], r['point'], r['file']))
    recs = [r for r in recs if (r['name'], r['point'], r['file']) not in done]
    # small records first so that partial results cover many points
    recs.sort(key=lambda r: len(r['indep_set']))
    print('records to check', len(recs), flush=True)
    import multiprocessing as mp
    ctx = mp.get_context('spawn')
    t0 = time.time()
    with ctx.Pool(procs) as P, open(out, 'a') as f:
        for r in P.imap_unordered(check_record, [(r, do_exact, thr) for r in recs], chunksize=1):
            f.write(json.dumps(r) + '\n')
            f.flush()
            print('%.0fs' % (time.time() - t0), r['name'], r['point'], r['file'], 'size', r['size'], 'num_bound', r['numeric_bound'],
                  'exact_bound', r['exact_bound'], 'min_dist %.2e' % (r['min_dist'] or 0), r['statuses'], '%.1fs' % r['time'], flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
