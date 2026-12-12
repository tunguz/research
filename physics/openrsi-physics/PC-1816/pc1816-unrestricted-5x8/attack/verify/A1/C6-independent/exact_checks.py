#!/usr/bin/env python3
"""Exact checks for claim C6 (independent of the track's code).

X1 (sympy, symbolic in s1,s2,s3 > 0): a 4-vector balanced frame resolving D with every
   vector at c = s1/trD; the pair (+e2, -e2) has normalised inner product exactly
   2 s1/trD - 1 and Born probability w^2 (2t-1)^2; the two-vector lemma floor
   g(c,d) = sqrt(cd) - sqrt((1-c)(1-d)) is increasing in c and d, g(t,t) = 2t-1.
   Specialised to the track's four spectra (exact rationals).
X2 (exact Gaussian-rational arithmetic): random tied families (s1 = s2+s3) built from
   sign orbits {(z, +-y2, +-y3)} with |z|^2 = |y2|^2 + |y3|^2, with adversarial copies;
   naive first-max rule vs. the functional tie-break (random integer functional, random
   positive vector).  Mixed families add strict frames (3-orbit mixtures with
   |z|^2 != |y|^2) resolving the same D.  All inner products are tested for exact zero;
   for every tied-tied cross pair, zero inner product <=> opposite transverse vectors.
Writes results/exact_checks.json.
"""
import json
import os
import random
import sys
import time
from fractions import Fraction as Fr
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))


# ------------------------------------------------------------------ X1 symbolic
def x1_symbolic():
    s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
    T = s1 + s2 + s3
    t = s1 / T
    D = sp.diag(s1, s2, s3)
    vecs = []
    for j, sj in ((1, s2), (2, s3)):
        w = sj / (2 * (1 - t))
        for e in (1, -1):
            v = [sp.sqrt(t), 0, 0]
            v[j] = e * sp.sqrt(1 - t)
            vecs.append((w, sp.Matrix(v)))
    S = sp.zeros(3, 3)
    for w, v in vecs:
        S += w * v * v.T
    resid = sp.simplify(S - D)
    cs = [sp.simplify(v[0] ** 2 / (v.T * v)[0]) for _, v in vecs]
    (w2, vp), (_, vm) = vecs[0], vecs[1]
    ip = sp.simplify((vp.T * vm)[0] / sp.sqrt((vp.T * vp)[0] * (vm.T * vm)[0]))
    floor = 2 * t - 1
    # Born probability of the pair with alpha = D^{-1/2} u (real), beta = D^{-1/2} u'
    ua, ub = sp.sqrt(w2) * vp, sp.sqrt(w2) * vm
    alpha = sp.Matrix([ua[i] / sp.sqrt([s1, s2, s3][i]) for i in range(3)])
    beta = sp.Matrix([ub[i] / sp.sqrt([s1, s2, s3][i]) for i in range(3)])
    amp = sum([s1, s2, s3][i] * alpha[i] * beta[i] for i in range(3))
    born = sp.simplify(amp ** 2 - (w2 * floor) ** 2)
    # POVM elements resolve the identity (Alice side)
    P = sp.zeros(3, 3)
    for w, v in vecs:
        u = sp.sqrt(w) * v
        a = sp.Matrix([u[i] / sp.sqrt([s1, s2, s3][i]) for i in range(3)])
        P += a * a.T
    povm_resid = sp.simplify(P - sp.eye(3))
    c, d = sp.symbols('c d', positive=True)
    g = sp.sqrt(c * d) - sp.sqrt((1 - c) * (1 - d))
    dgc = sp.simplify(sp.diff(g, c))
    g_tt = sp.simplify(g.subs({c: t, d: t}) - floor)
    out = dict(frame_resolves_D=bool(resid == sp.zeros(3, 3)),
               povm_resolves_identity=bool(povm_resid == sp.zeros(3, 3)),
               all_c_equal_t=all(sp.simplify(ci - t) == 0 for ci in cs),
               pair_inner_minus_floor=str(sp.simplify(ip - floor)),
               floor_expr=str(sp.simplify(floor)),
               born_minus_w2floor2=str(born),
               dg_dc=str(dgc), g_tt_minus_floor=str(g_tt))
    spec = {}
    for sr in ([sp.Rational(6, 5), sp.Rational(3, 5), sp.Rational(2, 5)], [3, 1, 1],
               [sp.Rational(1001, 1000), sp.Rational(1, 2), sp.Rational(1, 2)],
               [2, sp.Rational(9, 10), sp.Rational(1, 10)]):
        sub = dict(zip((s1, s2, s3), sr))
        spec[str(sr)] = dict(floor=str(sp.nsimplify(floor.subs(sub))),
                             floor_float=float(floor.subs(sub)),
                             pair_inner=str(sp.nsimplify(sp.simplify(ip.subs(sub)))))
    out['track_spectra'] = spec
    # tie-case example of the track (D = diag(2,1,1)) checked exactly
    V1 = [sp.Matrix([1, 1, 0]), sp.Matrix([1, -1, 0]), sp.Matrix([1, 0, 1]), sp.Matrix([1, 0, -1])]
    S = sum((v * v.T / 2 for v in V1), sp.zeros(3, 3))
    out['track_B1_example'] = dict(resolves_diag211=bool(S == sp.diag(2, 1, 1)),
                                   naive_pair_inner=int((V1[0].T * V1[1])[0]))
    return out


# ------------------------------------------------------------------ Gaussian rationals
class G:
    __slots__ = ('r', 'i')

    def __init__(self, r, i=0):
        self.r = Fr(r)
        self.i = Fr(i)

    def __add__(a, b):
        return G(a.r + b.r, a.i + b.i)

    def __sub__(a, b):
        return G(a.r - b.r, a.i - b.i)

    def __neg__(a):
        return G(-a.r, -a.i)

    def __mul__(a, b):
        return G(a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r)

    def conj(a):
        return G(a.r, -a.i)

    def n2(a):
        return a.r * a.r + a.i * a.i

    def div(a, b):
        n = b.n2()
        c = a * b.conj()
        return G(c.r / n, c.i / n)

    def zero(a):
        return a.r == 0 and a.i == 0

    def key(a):
        return (a.r, a.i)


def ip(u, v):          # <u, v> = sum conj(u_i) v_i
    acc = G(0)
    for a, b in zip(u, v):
        acc = acc + a.conj() * b
    return acc


def nrm2(v):
    return sum((a.n2() for a in v), Fr(0))


def cval(v):
    return v[0].n2() / nrm2(v)


def gaussian_pool(R=3, tied=True):
    vals = [G(a, b) for a in range(-R, R + 1) for b in range(-R, R + 1)]
    pool = []
    for z in vals:
        if z.zero():
            continue
        for y2 in vals:
            if y2.zero():
                continue
            for y3 in vals:
                nz, ny = z.n2(), y2.n2() + y3.n2()
                if (nz == ny) == tied:
                    pool.append((z, y2, y3))
    return pool


def orbit(gen):
    z, y2, y3 = gen
    pats = [(1, 1), (1, -1), (-1, 1), (-1, -1)] if not y3.zero() else [(1, 1), (-1, 1)]
    out = []
    for e2, e3 in pats:
        out.append([z, y2 if e2 == 1 else -y2, y3 if e3 == 1 else -y3])
    return out, len(pats)


def diag_of(gen):
    z, y2, y3 = gen
    return (z.n2(), y2.n2(), y3.n2())


def solve(M, rhs):
    """exact Gaussian elimination, square system; returns None if singular."""
    n = len(rhs)
    A = [list(map(Fr, M[i])) + [Fr(rhs[i])] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][n] / A[i][i] for i in range(n)]


def frame_from_gens(gens, wts):
    rows = []
    for g, w in zip(gens, wts):
        vs, k = orbit(g)
        for v in vs:
            rows.append((w, v))
    return rows


def check_resolves(rows, Dd):
    for a in range(3):
        for b in range(3):
            acc = G(0)
            for w, v in rows:
                acc = acc + G(w) * v[a] * v[b].conj()
            target = G(Dd[a] if a == b else 0)
            if not (acc - target).zero():
                return False
    return True


def tied_frame(rng, tpool, N2, N3):
    """2-orbit mixture of tied orbits resolving diag(N2+N3, N2, N3) exactly (N3 may be 0)."""
    for _ in range(100000):
        if N3 == 0:
            g = rng.choice([q for q in tpool if q[2].zero()])
            _, k = orbit(g)
            w = Fr(N2) / (k * g[1].n2())
            return frame_from_gens([g], [w])
        g1, g2 = rng.choice(tpool), rng.choice(tpool)
        p1, q1 = g1[1].n2(), g1[2].n2()
        p2, q2 = g2[1].n2(), g2[2].n2()
        k1, k2 = orbit(g1)[1], orbit(g2)[1]
        sol = solve([[k1 * p1, k2 * p2], [k1 * q1, k2 * q2]], [N2, N3])
        if sol is None or min(sol) <= 0:
            continue
        return frame_from_gens([g1, g2], sol)
    raise RuntimeError('no tied frame')


def strict_frame(rng, tpool, spool, N2, N3):
    """3-orbit mixture (at least one non-tied orbit) resolving diag(N2+N3, N2, N3) exactly."""
    Dd = (N2 + N3, N2, N3)
    for _ in range(200000):
        gens = [rng.choice(spool), rng.choice(spool), rng.choice(tpool + spool)]
        if N3 == 0:
            # Schmidt rank two: 2-orbit mixture in the first two coordinates
            gens = [(g[0], g[1], G(0)) for g in gens[:2]]
            ks = [orbit(g)[1] for g in gens]
            M = [[ks[j] * diag_of(gens[j])[i] for j in range(2)] for i in range(2)]
            sol = solve(M, list(Dd[:2]))
            if sol is None or min(sol) <= 0:
                continue
            rows = frame_from_gens(gens, sol)
            if max(cval(v) for _, v in rows) > Fr(1, 2):
                return rows
            continue
        ks = [orbit(g)[1] for g in gens]
        M = [[ks[j] * diag_of(gens[j])[i] for j in range(3)] for i in range(3)]
        sol = solve(M, list(Dd))
        if sol is None or min(sol) <= 0:
            continue
        rows = frame_from_gens(gens, sol)
        if max(cval(v) for _, v in rows) > Fr(1, 2):
            return rows
    raise RuntimeError('no strict frame')


def construct_exact(frames, rng):
    sel, kinds, tied = [], [], []
    for x, rows in enumerate(frames):
        cs = [cval(v) for _, v in rows]
        m = max(cs)
        if m > Fr(1, 2):
            sel.append(cs.index(m))
            kinds.append('strict')
        elif m == Fr(1, 2):
            sel.append(None)
            kinds.append('tied')
            tied.append(x)
        else:
            raise RuntimeError('max c < 1/2')
    if tied:
        Ts = {x: [(v[1].div(v[0]), v[2].div(v[0])) for _, v in frames[x]] for x in tied}
        while True:
            f = [rng.randint(-60, 60) for _ in range(4)]
            vals = {x: [f[0] * a.r + f[1] * a.i + f[2] * b.r + f[3] * b.i for a, b in Ts[x]] for x in tied}
            if all(v != 0 for x in tied for v in vals[x]):
                break
        for x in tied:
            pos = [k for k, v in enumerate(vals[x]) if v > 0]
            if not pos:
                raise RuntimeError('tied frame without positive functional value')
            sel[x] = rng.choice(pos)
    return sel, kinds


def x2_families(n_fam, seed, mixed):
    rng = random.Random(seed)
    tpool = gaussian_pool(3, tied=True)
    spool = gaussian_pool(2, tied=False)
    stats = dict(families=0, frames=0, naive_failures=0, tiebreak_failures=0,
                 min_sq_overlap_selected=None, resolve_failures=0,
                 tied_pairs_checked=0, zero_iff_opposite_violations=0, kinds={})
    best = None
    for it in range(n_fam):
        if it % 10 == 0:
            N2, N3 = rng.randint(1, 30), 0
        elif it % 10 == 1:
            N2 = N3 = rng.randint(1, 30)
        else:
            N2, N3 = sorted([rng.randint(1, 30), rng.randint(1, 30)], reverse=True)
        Dd = (N2 + N3, N2, N3)
        m = rng.randint(2, 12 if mixed else 16)
        frames = []
        for x in range(m):
            if mixed and x % 2 == 1:
                rows = strict_frame(rng, tpool, spool, N2, N3)
            else:
                rows = tied_frame(rng, tpool, N2, N3)
                rng.shuffle(rows)
                prev = x - (2 if mixed else 1)
                if prev >= 0 and x % 3 == 1 or (mixed and x >= 2 and x % 4 == 2):
                    P = list(frames[prev])
                    j = next(k for k in range(1, len(P)) if ip(P[0][1], P[k][1]).zero())
                    rows = [P[j]] + [P[k] for k in range(len(P)) if k != j]
            if not check_resolves(rows, Dd):
                stats['resolve_failures'] += 1
            frames.append(rows)
        # naive: first vector of maximal c
        nv = []
        for rows in frames:
            cs = [cval(v) for _, v in rows]
            nv.append(cs.index(max(cs)))
        if any(ip(frames[i][nv[i]][1], frames[j][nv[j]][1]).zero()
               for i in range(m) for j in range(i + 1, m)):
            stats['naive_failures'] += 1
        sel, kinds = construct_exact(frames, rng)
        for k in kinds:
            stats['kinds'][k] = stats['kinds'].get(k, 0) + 1
        bad = False
        for i in range(m):
            for j in range(i + 1, m):
                u, v = frames[i][sel[i]][1], frames[j][sel[j]][1]
                z = ip(u, v)
                if z.zero():
                    bad = True
                q = z.n2() / (nrm2(u) * nrm2(v))
                best = q if best is None else min(best, q)
        if bad:
            stats['tiebreak_failures'] += 1
        # exhaustive: zero inner product between tied vectors <=> opposite transverse vectors
        tiedx = [x for x in range(m) if kinds[x] == 'tied']
        for a in range(len(tiedx)):
            for b in range(a + 1, len(tiedx)):
                for _, u in frames[tiedx[a]]:
                    for _, v in frames[tiedx[b]]:
                        tu = (u[1].div(u[0]), u[2].div(u[0]))
                        tv = (v[1].div(v[0]), v[2].div(v[0]))
                        opp = (tu[0] + tv[0]).zero() and (tu[1] + tv[1]).zero()
                        if ip(u, v).zero() != opp:
                            stats['zero_iff_opposite_violations'] += 1
                        stats['tied_pairs_checked'] += 1
        stats['families'] += 1
        stats['frames'] += m
    stats['min_sq_overlap_selected'] = float(best) if best is not None else None
    return stats


def main():
    t0 = time.time()
    out = {}
    path = os.path.join(HERE, 'results', 'exact_checks.json')
    out['X1_symbolic'] = x1_symbolic()
    print('X1', json.dumps(out['X1_symbolic'], indent=1), flush=True)
    json.dump(out, open(path, 'w'), indent=1)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    out['X2_tied'] = x2_families(n, 11, mixed=False)
    print('X2 tied', out['X2_tied'], flush=True)
    json.dump(out, open(path, 'w'), indent=1)
    out['X2_mixed'] = x2_families(n // 2, 12, mixed=True)
    print('X2 mixed', out['X2_mixed'], flush=True)
    out['seconds'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1)
    print('done', out['seconds'], flush=True)


if __name__ == '__main__':
    main()
