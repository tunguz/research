#!/usr/bin/env python3
"""C3 stress check, part 2 (lower bound), independent of the track's code.

Dual weights: the stored best_mu, rounded to k/18 (checked), sum 12.
A word set T is excludable by one Bob POVM at G = I iff I lies in the cone of
the generators (special lines, planes a^perp) whose masks contain T.  Every
feasible T has the same generator set as its closure, so it suffices that every
closed set (intersection of generator masks, restricted to the 30 support words)
of weight > 1 is infeasible, and for that that every INCLUSION-MINIMAL heavy
closed set is infeasible (cones shrink as sets grow).

Infeasibility of each minimal heavy closed set H is certified by an exact
separator: a Hermitian Z with entries in Q(w), tr Z < 0, v^dag Z v >= 0 for every
line v containing H, Z restricted to a^perp PSD for every plane containing H.
Z is found by a margin-maximising SDP (Clarabel) and rounded to rationals; all
inequalities are then checked in exact rational arithmetic.  Rank-deficient
generator sets get the exact separator -n n^dag.

Control (mode 'control K'): add 1/18 to word K; the total exceeds 12, so by LP
duality (the exact 12-cover) some heavy closed set must be FEASIBLE; the script
must find one (exact rational POVM via LP vertex, or SDP).
Usage: check_lower.py [main|control K] [procs]
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_model as EM  # noqa: E402

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
TAG = 'mubF6_s5_000-001-002-004-010'
MO = None


def init():
    global MO
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    MO = EM.Model(EM.build_config())


def unit(u):
    v = EM.vc(u)
    return v / np.linalg.norm(v)


def qw_from_rs(r, s):
    """r + i sqrt3 s  ->  Q(w) pair (a, b) = a + b w  (i sqrt3 = 2w + 1)."""
    return (r + s, 2 * s)


def qform(Zq, u, v):
    """u^dag Z v in Q(w), Zq 3x3 of Q(w) pairs, u, v Eisenstein vectors."""
    acc = (Fr(0), Fr(0))
    for i in range(3):
        for j in range(3):
            acc = EM.eadd(acc, EM.emul(EM.emul(EM.econj(u[i]), Zq[i][j]), v[j]))
    return acc


def exact_separator_check(Zc, L, P, denom):
    """Round complex Hermitian Zc and check exactly. Returns (ok, details)."""
    s3 = np.sqrt(3.0)
    R = np.real(Zc)
    S = np.imag(Zc) / s3
    Zq = [[None] * 3 for _ in range(3)]
    for i in range(3):
        Zq[i][i] = qw_from_rs(Fr(R[i, i]).limit_denominator(denom), Fr(0))
        for j in range(i + 1, 3):
            r = Fr((R[i, j] + R[j, i]) / 2).limit_denominator(denom)
            s = Fr((S[i, j] - S[j, i]) / 2).limit_denominator(denom)
            Zq[i][j] = qw_from_rs(r, s)
            Zq[j][i] = EM.econj(Zq[i][j])
    tr = Zq[0][0][0] + Zq[1][1][0] + Zq[2][2][0]
    if not tr < 0:
        return False, 'trace'
    for i in L:
        v = MO.lines[i]
        q = qform(Zq, v, v)
        assert q[1] == 0
        if q[0] < 0:
            return False, 'line %d' % i
    for i in P:
        b, c = MO.plane_basis[i]
        m00 = qform(Zq, b, b)
        m11 = qform(Zq, c, c)
        m01 = qform(Zq, b, c)
        assert m00[1] == 0 and m11[1] == 0
        n01 = m01[0] * m01[0] - m01[0] * m01[1] + m01[1] * m01[1]
        if m00[0] < 0 or m11[0] < 0 or m00[0] * m11[0] - n01 < 0:
            return False, 'plane %d' % i
    return True, 'ok'


def span_rank(L, P):
    vecs = [unit(MO.lines[i]) for i in L]
    for i in P:
        vecs += [unit(u) for u in MO.plane_basis[i]]
    if not vecs:
        return 0
    return int(np.linalg.matrix_rank(np.array(vecs), tol=1e-9))


def sdp_margin(L, P):
    import cvxpy as cp
    Z = cp.Variable((3, 3), hermitian=True)
    s = cp.Variable()
    # scale fixed by -I <= Z <= I; tr Z <= -s (a first version fixed tr Z = -1 together with the
    # box, which wrongly excludes separators whose eigenvalue ratio exceeds the box: see
    # lower_main_buggy_normalisation.log)
    cons = [cp.real(cp.trace(Z)) <= -s, Z >> -np.eye(3), Z << np.eye(3)]
    for i in L:
        v = unit(MO.lines[i])
        cons.append(cp.real(v.conj() @ Z @ v) >= s)
    for i in P:
        U = np.array([unit(u) for u in MO.plane_basis[i]]).T
        cons.append(U.conj().T @ Z @ U - s * np.eye(2) >> 0)
    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.status, (None if s.value is None else float(s.value)), Z.value


def certify(job):
    """job = (index, mask over the 729 words). Returns a record."""
    idx, H = job
    L, P = MO.gens_containing(H)
    rec = {'i': idx, 'n_lines': len(L), 'n_planes': len(P)}
    if not L and not P:
        rec.update({'verdict': 'infeasible', 'cert': 'no generator'})
        return rec
    rk = span_rank(L, P)
    rec['rank'] = rk
    if rk < 3:
        # exact separator -n n^dag, n orthogonal to the span (exact)
        vecs = [MO.lines[i] for i in L] + [u for i in P for u in MO.plane_basis[i]]
        n = None
        for a, b in itertools.combinations(vecs, 2):
            if not EM.proportional(a, b):
                n = EM.perp(a, b)
                break
        if n is None:
            a = vecs[0]
            # any vector orthogonal to a
            for e in ((EM.ONE, EM.ZERO, EM.ZERO), (EM.ZERO, EM.ONE, EM.ZERO), (EM.ZERO, EM.ZERO, EM.ONE)):
                if not EM.proportional(a, e):
                    n = EM.perp(a, e)
                    break
        ok = all(EM.eiszero(EM.vdot(n, u)) for u in vecs)
        rec.update({'verdict': 'infeasible' if ok else 'UNCERTIFIED', 'cert': 'rank-deficient exact'})
        return rec
    st, sval, Zc = sdp_margin(L, P)
    rec.update({'sdp_status': st, 'margin': sval})
    if sval is not None and sval > 1e-9 and Zc is not None:
        for denom in (10 ** 4, 10 ** 6, 10 ** 9, 10 ** 12):
            ok, why = exact_separator_check(Zc, L, P, denom)
            if ok:
                rec.update({'verdict': 'infeasible', 'cert': 'exact separator', 'denom': denom})
                return rec
        rec.update({'verdict': 'UNCERTIFIED', 'cert': 'rounding failed: ' + why})
        return rec
    # no positive-margin separator: test the primal (numerical SDP) and the exact inner LP
    pst = primal_status(L, P)
    rec['primal_status'] = pst
    if exact_feasible_lp(H):
        rec.update({'verdict': 'feasible', 'cert': 'exact LP vertex'})
    else:
        rec.update({'verdict': 'feasible?' if pst in ('optimal', 'optimal_inaccurate') else 'UNCERTIFIED'})
    return rec


def primal_status(L, P):
    import cvxpy as cp
    expr = 0
    cons = []
    if L:
        c = cp.Variable(len(L), nonneg=True)
        for q, i in enumerate(L):
            v = unit(MO.lines[i])
            expr = expr + c[q] * np.outer(v, v.conj())
    for i in P:
        U = np.array([unit(u) for u in MO.plane_basis[i]]).T
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        expr = expr + U @ X @ U.conj().T
    cons.append(expr == np.eye(3))
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
        return prob.status
    except Exception as e:
        return 'error ' + repr(e)[:80]


def exact_feasible_lp(H):
    """Inner LP test (lines + 6 vectors per plane), exact rational vertex."""
    from scipy.optimize import linprog
    from check_upper import exact_solve
    L, P = MO.gens_containing(H)
    vecs = [MO.lines[i] for i in L]
    for i in P:
        b, c = MO.plane_basis[i]
        for lam in [EM.ONE, (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]:
            vecs.append(tuple(EM.eadd(b[k], EM.emul(lam, c[k])) for k in range(3)))
    if not vecs:
        return False
    A = [EM.herm9_outer(u) for u in vecs]
    Af = np.array([[float(a) for a in col] for col in A]).T
    bf = np.array([float(x) for x in EM.IDENT9])
    lp = linprog(np.zeros(len(vecs)), A_eq=Af, b_eq=bf, bounds=(0, None), method='highs-ds')
    if lp.status != 0:
        return False
    S = [j for j in range(len(vecs)) if lp.x[j] > 1e-9]
    x = exact_solve([A[j] for j in S], EM.IDENT9)
    return x is not None and all(v >= 0 for v in x)


def heavy_closed_sets(k18, thresh):
    nw = MO.nw
    supp = [i for i in range(nw) if k18[i] > 0]
    pos = {w: b for b, w in enumerate(supp)}
    wts = [int(k18[w]) for w in supp]
    nb = len(supp)
    chunks = [(c, min(c + 10, nb)) for c in range(0, nb, 10)]
    tables = []
    for lo, hi in chunks:
        t = [0] * (1 << (hi - lo))
        for x in range(1 << (hi - lo)):
            t[x] = sum(wts[lo + j] for j in range(hi - lo) if (x >> j) & 1)
        tables.append(t)

    def weight(m):
        tot = 0
        for (lo, hi), t in zip(chunks, tables):
            tot += t[(m >> lo) & ((1 << (hi - lo)) - 1)]
        return tot

    def restrict(mask):
        r = 0
        for w in supp:
            if (mask >> w) & 1:
                r |= 1 << pos[w]
        return r

    gens = sorted(set(restrict(mk) for mk in MO.line_mask + MO.plane_mask))
    seen = set()
    stack = []
    for g in gens:
        if weight(g) > thresh and g not in seen:
            seen.add(g)
            stack.append(g)
    while stack:
        m = stack.pop()
        for g in gens:
            m2 = m & g
            if m2 != m and m2 not in seen and weight(m2) > thresh:
                seen.add(m2)
                stack.append(m2)
    minimal = []
    for m in seen:
        if all((m & g) == m or weight(m & g) <= thresh for g in gens):
            minimal.append(m)

    def expand(r):
        out = 0
        for b in range(nb):
            if (r >> b) & 1:
                out |= 1 << supp[b]
        return out
    return seen, minimal, expand, weight, gens


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'main'
    procs = int(sys.argv[-1]) if len(sys.argv) > 2 and mode == 'main' else 2
    init()
    res = json.load(open(os.path.join(FAM, 'data', 't1cg_%s.json' % TAG)))
    mu = np.array(res['best_mu'])
    k18 = np.round(mu * 18).astype(int)
    assert np.max(np.abs(mu * 18 - k18)) < 1e-9
    t0 = time.time()
    if mode == 'main':
        assert k18.sum() == 216
        seen, minimal, expand, weight, gens = heavy_closed_sets(k18, 18)
        print('support', int((k18 > 0).sum()), 'distinct restricted generators', len(gens), 'heavy closed sets', len(seen),
              'minimal', len(minimal), '%.1fs' % (time.time() - t0), flush=True)
        jobs = [(i, expand(m)) for i, m in enumerate(sorted(minimal))]
        out = []
        with Pool(procs, initializer=init) as pool:
            for r in pool.imap_unordered(certify, jobs, chunksize=8):
                out.append(r)
                if len(out) % 200 == 0:
                    print(len(out), '%.0fs' % (time.time() - t0), flush=True)
        verdicts = {}
        for r in out:
            verdicts[r['verdict']] = verdicts.get(r['verdict'], 0) + 1
        certs = {}
        for r in out:
            certs[r.get('cert', '-')] = certs.get(r.get('cert', '-'), 0) + 1
        margins = [r['margin'] for r in out if r.get('margin') is not None]
        summ = {'mode': 'main', 'support': int((k18 > 0).sum()), 'sum_k': int(k18.sum()),
                'heavy_closed_sets': len(seen), 'minimal_heavy_closed_sets': len(minimal),
                'verdicts': verdicts, 'cert_kinds': certs,
                'min_margin': min(margins) if margins else None,
                'max_heavy_weight_over_18': max(weight(m) for m in seen) if seen else None,
                'time': round(time.time() - t0, 1)}
        json.dump({'summary': summ, 'records': sorted(out, key=lambda r: r['i'])},
                  open(os.path.join(HERE, 'lower_main.json'), 'w'), indent=0)
        print(json.dumps(summ, indent=1))
    else:
        K = int(sys.argv[2])
        k2 = k18.copy()
        k2[K] += 1
        seen, minimal, expand, weight, gens = heavy_closed_sets(k2, 18)
        print('control word', K, 'old k', int(k18[K]), 'support', int((k2 > 0).sum()), 'heavy', len(seen),
              'minimal', len(minimal), flush=True)
        found = None
        n_lp = 0
        for m in sorted(minimal, key=lambda m: -weight(m)):
            n_lp += 1
            H = expand(m)
            if exact_feasible_lp(H):
                found = (m, H, 'exact LP vertex')
                break
        if found is None:
            for i, m in enumerate(sorted(minimal)):
                r = certify((i, expand(m)))
                if r['verdict'] == 'feasible?':
                    found = (m, expand(m), 'SDP margin %.3g' % r['margin'])
                    break
        summ = {'mode': 'control', 'word': K, 'old_k': int(k18[K]), 'sum_k': int(k2.sum()),
                'heavy_closed_sets': len(seen), 'minimal': len(minimal),
                'feasible_heavy_found': found is not None,
                'how': None if found is None else found[2],
                'weight_over_18': None if found is None else weight(found[0]),
                'set_size_words': None if found is None else bin(found[1]).count('1'),
                'lp_tested': n_lp, 'time': round(time.time() - t0, 1)}
        print(json.dumps(summ))
        with open(os.path.join(HERE, 'lower_controls.jsonl'), 'a') as f:
            f.write(json.dumps(summ) + '\n')


if __name__ == '__main__':
    main()
