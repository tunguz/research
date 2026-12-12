#!/usr/bin/env python3
"""C5 stress test: re-run track C3's pipeline on real3_0:S5 (the real analogue),
extract (a) the final fractional primal of the all-POVM column generation and
(b) the integer cover (9 x 50 + 17 + 11), then certify EVERY used column with an
explicit POVM in exact rational arithmetic, independently of the pipeline's
floating-point SDP:

  certificate for a word set T = list of (integer vector v, Fraction c >= 0)
  with  sum c v v^T / (v.v) = I  exactly, and every v exactly orthogonal to some
  letter of every word in T.

Also re-checks exactly that the fractional weights cover every word with total
10.5 and that the integer cover hits all 243 words.
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
FAM = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'families'))
sys.path.insert(0, FAM)
import fam_common as FC          # noqa: E402  (also puts search/ on the path)
import povm_check as PC          # noqa: E402
from scipy.optimize import linprog   # noqa: E402

OUT = os.path.join(HERE, 'c5_cover_certs.json')


def int_rays(alice_spec):
    """Integer representatives (x3) of the real3_0:S5 rays in slot order."""
    out = []
    for B in alice_spec:
        for v in B:
            re = np.array([z[0] for z in v]) * 3
            iv = np.rint(re).astype(int)
            assert np.allclose(re, iv, atol=1e-9) and all(abs(z[1]) < 1e-12 for z in v)
            g = int(np.gcd.reduce(np.abs(iv)))
            out.append(tuple(int(t // g) for t in iv))
    return out


def prim(v):
    v = [Fr(t) for t in v]
    den = 1
    for t in v:
        den = den * t.denominator // np.gcd(den, t.denominator)
    iv = [int(t * den) for t in v]
    g = int(np.gcd.reduce([abs(t) for t in iv]))
    iv = [t // g for t in iv]
    for t in iv:
        if t != 0:
            if t < 0:
                iv = [-s for s in iv]
            break
    return tuple(iv)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def exact_excludes(v, word, R, m):
    """v (integer) orthogonal to some letter of word (exact)."""
    return any(dot(v, R[3 * x + word[x]]) == 0 for x in range(m))


def exact_sum_is_identity(terms):
    S = [[Fr(0)] * 3 for _ in range(3)]
    for v, c in terms:
        n = dot(v, v)
        for i in range(3):
            for j in range(3):
                S[i][j] += c * v[i] * v[j] / n
    return all(S[i][j] == (1 if i == j else 0) for i in range(3) for j in range(3))


def plane_basis(a):
    """Integer basis of a^perp (a integer, real)."""
    cands = [cross(a, e) for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    cands = [c for c in cands if any(c)]
    u = cands[0]
    w = cross(a, u)
    return prim(u), prim(w)


def certify_column(T_words, R, m, lines_int, planes_int, rng):
    """Find an exact POVM certificate for word set T (list of words)."""
    # eligible rational vectors
    elig_lines = [s for s in lines_int if all(exact_excludes(s, w, R, m) for w in T_words)]
    elig_planes = [a for a in planes_int if all(any(R[3 * x + w[x]] == a for x in range(m)) for w in T_words)]
    vecs = list(elig_lines)
    for a in elig_planes:
        u, w = plane_basis(a)
        for p in range(-4, 5):
            for q in range(-4, 5):
                if (p, q) == (0, 0) or np.gcd(p, q) != 1:
                    continue
                v = prim(tuple(p * u[i] + q * w[i] for i in range(3)))
                if v not in vecs:
                    vecs.append(v)
    # every candidate must be eligible (exact)
    vecs = [v for v in vecs if all(exact_excludes(v, w, R, m) for w in T_words)]
    if not vecs:
        return None, {'n_lines': len(elig_lines), 'n_planes': len(elig_planes)}
    # LP: sum c_k P_k = I, c >= 0 (6 equations, upper triangle); random objective -> vertex
    idx = [(i, j) for i in range(3) for j in range(i, 3)]
    A = np.array([[v[i] * v[j] / dot(v, v) for v in vecs] for (i, j) in idx], dtype=float)
    b = np.array([1.0 if i == j else 0.0 for (i, j) in idx])
    for trial in range(30):
        obj = rng.random(len(vecs)) if trial else np.ones(len(vecs))
        res = linprog(obj, A_eq=A, b_eq=b, bounds=(0, None), method='highs')
        if res.status != 0:
            return None, {'n_lines': len(elig_lines), 'n_planes': len(elig_planes), 'lp': 'infeasible'}
        supp = [k for k in range(len(vecs)) if res.x[k] > 1e-9]
        # exact solve on the support (least-squares system, square or overdetermined)
        import sympy
        M = sympy.Matrix([[sympy.Rational(vecs[k][i] * vecs[k][j], dot(vecs[k], vecs[k])) for k in supp] for (i, j) in idx])
        rhs = sympy.Matrix([1 if i == j else 0 for (i, j) in idx])
        try:
            sol, params = M.gauss_jordan_solve(rhs)
        except ValueError:
            continue
        if params.shape[0] > 0:
            # fix free parameters to the rationalised LP values
            subs = {}
            for pnum, p in enumerate(params):
                subs[p] = 0
            sol = sol.subs(subs)
            # fall back: try again with the free params set from LP values
        cs = [Fr(int(sympy.Rational(t).p), int(sympy.Rational(t).q)) for t in sol]
        if all(c >= 0 for c in cs):
            terms = [(vecs[k], c) for k, c in zip(supp, cs) if c != 0]
            if exact_sum_is_identity(terms) and all(all(exact_excludes(v, w, R, m) for w in T_words) for v, _ in terms):
                return terms, {'n_lines': len(elig_lines), 'n_planes': len(elig_planes), 'trial': trial}
    return None, {'n_lines': len(elig_lines), 'n_planes': len(elig_planes), 'lp': 'no exact vertex found'}


def main():
    rng = np.random.default_rng(12345)
    cfg = json.load(open(os.path.join(FAM, 'data', 'cfg_real_S5.json')))
    spec = [c for c in cfg if c['name'] == 'real3_0:S5'][0]['alice']
    R = int_rays(spec)
    m = 5
    al = FC.distinct_bases([[np.array([complex(*z) for z in v]) for v in B] for B in spec])
    C = FC.Config(al)
    nb = len(C.words)
    words = C.words
    assert nb == 243
    # exact special lines from integer rays
    lines_int = []
    for a, b in itertools.combinations(R, 2):
        c = cross(a, b)
        if any(c):
            p = prim(c)
            if p not in lines_int:
                lines_int.append(p)
    planes_int = []
    for a in R:
        p = prim(a)
        if p not in planes_int:
            planes_int.append(p)
    R = [prim(a) for a in R]
    print('exact special lines', len(lines_int), 'planes', len(planes_int), flush=True)

    # ---- pipeline: column generation (same call as run_eval)
    tstar, done, cols = PC.column_generation(al, G=None, verbose=False, node_limit=300_000, max_iter=200,
                                             return_cols=True)
    print('CG LP', tstar, 'complete', done, 'ncols', len(cols), flush=True)
    # final primal
    A = np.zeros((nb, len(cols)))
    for j, c in enumerate(cols):
        for w in range(nb):
            if (c >> w) & 1:
                A[w, j] = 1
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(nb), bounds=(0, None), method='highs')
    x = res.x
    used = [(j, x[j]) for j in range(len(cols)) if x[j] > 1e-9]
    print('primal value', res.fun, 'support', len(used), flush=True)
    frac_cols = []
    for j, xv in used:
        T = [words[w] for w in range(nb) if (cols[j] >> w) & 1]
        frac_cols.append((j, Fr(xv).limit_denominator(1000), T, cols[j]))
    # exact coverage check of the rationalised primal
    tot = sum(f[1] for f in frac_cols)
    cover_ok = all(sum(f[1] for f in frac_cols if (f[3] >> w) & 1) >= 1 for w in range(nb))
    print('rationalised primal total', tot, 'covers every word >= 1:', cover_ok, flush=True)
    frac_report = []
    for j, xv, T, mask in frac_cols:
        if len(T) <= 1:
            # singleton columns are allowed in the LP but must be realizable to count in a primal
            pass
        terms, info = certify_column(T, R, m, lines_int, planes_int, rng)
        frac_report.append({'col': j, 'weight': str(xv), 'size': len(T), 'certified': terms is not None,
                            'info': info,
                            'cert': None if terms is None else [[list(v), str(c)] for v, c in terms]})
        print('  frac col', j, 'w', xv, 'size', len(T), 'certified', terms is not None, info, flush=True)

    # ---- integer cover exactly as run_eval builds it
    ms = C.candidate_masks(include_free=True)
    nonfree = [mk for mk, (kind, v) in ms.items() if kind != 'v']
    cone = PC.Cone(C, None)

    def elig_of_set(T_mask):
        E = (1 << len(cone.masks)) - 1
        xx = T_mask
        while xx:
            low = xx & -xx
            w = low.bit_length() - 1
            e = 0
            for g, mk in enumerate(cone.masks):
                if (mk >> w) & 1:
                    e |= 1 << g
            E &= e
            xx ^= low
        return E

    def closure_of(E):
        clo = (1 << nb) - 1
        for g in range(len(cone.masks)):
            if (E >> g) & 1:
                clo &= cone.masks[g]
        return clo

    good = []
    for c in cols:
        if FC.popcount(c) <= 1:
            good.append(c)
            continue
        E = elig_of_set(c)
        if cone.feasible(E):
            good.append(closure_of(E))
    pool = FC.maximal_masks(nonfree + good)
    k_up, sol = FC.milp_min_cover(pool, nb, time_limit=30)
    print('integer cover', k_up, sorted(FC.popcount(s) for s in sol), flush=True)
    union = 0
    for s in sol:
        union |= s
    print('integer cover hits all words:', union == (1 << nb) - 1, flush=True)
    int_report = []
    for s in sol:
        T = [words[w] for w in range(nb) if (s >> w) & 1]
        kind = ms[s][0] if s in ms else 'povm-col'
        terms, info = certify_column(T, R, m, lines_int, planes_int, rng)
        rec = {'size': len(T), 'kind': kind, 'certified': terms is not None, 'info': info,
               'cert': None if terms is None else [[list(v), str(c)] for v, c in terms]}
        if terms is not None:
            rec['n_outcomes'] = len(terms)
        int_report.append(rec)
        print('  int col size', len(T), 'kind', kind, 'certified', terms is not None,
              'outcomes', None if terms is None else len(terms), info, flush=True)
    # exact union check using the certified columns only: recompute the excluded set of each
    # certificate from scratch (all words every certificate vector hits) and check coverage.
    cov = set()
    for rec in int_report:
        if rec['cert'] is None:
            continue
        vs = [tuple(v) for v, _ in rec['cert']]
        for w in words:
            if all(exact_excludes(v, w, R, m) for v in vs):
                cov.add(w)
    print('exact coverage by certified integer columns:', len(cov), 'of', nb, flush=True)
    json.dump({'cg_lp': tstar, 'cg_complete': bool(done), 'primal_value': res.fun,
               'rationalised_primal_total': str(tot), 'primal_covers_all': cover_ok,
               'frac_columns': frac_report, 'int_cover_size': k_up,
               'int_columns': int_report, 'exact_cover_count': len(cov)}, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
