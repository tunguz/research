#!/usr/bin/env python3
"""Exact certificates that a G-adjacency core is unrealizable (track B1).

Model (nonmax/README.md, section 1-3).  K is a Hermitian positive-definite 3x3
matrix (K = G^{-1}); every Alice setting x is a K-orthonormal basis
X_0, X_1, X_2 of C^3 (steered vectors); an edge (u, v) means u^* v = 0.
A certificate proves that no such configuration exists.  Two kinds:

  * 'combinatorial': a derivation with metric-power relations
        REL(a, b, m):  a^* K^m b = 0,       PROP(a, b, k):  a = c K^k b (c != 0)
    ending in a^* K^n a = 0 for a nonzero a (impossible since K^n > 0), or, if the
    certificate is flagged distinct_rays, in two different vertices being
    proportional.
  * 'algebraic': coordinates in the K-orthonormal basis of a reference setting R
    (K acts as the Hermitian PD matrix B, and a^* K^m b = a_vec^* B^(m-1) b_vec);
    vertex expressions V(v) with V(v) = lambda_v * v_vec for some scalar lambda_v
    (possibly 0); residual polynomials r = V(v)^* B^(m-1) V(w) that must vanish;
    and a Positivstellensatz identity
        sum_k (alpha_k Re r_k + beta_k Im r_k) = sum_j c_j t_j ,   c_j >= 0,
    where every t_j is a product of atoms that are positive (d_i = B_ii,
    principal 2x2 minors, det B) or nonnegative (squares of real coordinates),
    and some c_j > 0 multiplies a product of positive atoms only.  The right side
    is then > 0 for every PD B, while the left side vanishes: contradiction.

certify(P, edges) -> certificate dict or None.   (Used by track B2.)
"""
import itertools
import json
import sys
from fractions import Fraction

import numpy as np

import gpoly as G
from gpoly import Poly

POWER_LIMIT = 4


# ============================================================ combinatorial closure
class Closure:
    """Saturate metric-power relations with recorded justifications."""

    def __init__(self, P, edges, distinct_rays=False, power_limit=POWER_LIMIT):
        self.P = P
        self.V = [(x, i) for x in range(P) for i in range(3)]
        self.L = power_limit
        self.distinct = distinct_rays
        self.facts = []          # list of dicts
        self.rel = {}            # (a, b, m) -> id   (stored for both orders)
        self.prop = {}           # (a, b, k) -> id   (a = c K^k b; both orders, -k)
        self.contra = None
        for x in range(P):
            for i, j in itertools.combinations(range(3), 2):
                self.add_rel((x, i), (x, j), 1, 'setting', [])
        for u, v in edges:
            self.add_rel(tuple(u), tuple(v), 0, 'edge', [])

    def _new(self, f):
        f['id'] = len(self.facts)
        self.facts.append(f)
        return f['id']

    def add_rel(self, a, b, m, rule, prem, extra=None):
        if abs(m) > self.L:
            return False
        if (a, b, m) in self.rel:
            return False
        f = {'type': 'REL', 'a': a, 'b': b, 'm': m, 'rule': rule, 'premises': prem}
        if extra:
            f.update(extra)
        i = self._new(f)
        self.rel[(a, b, m)] = i
        self.rel[(b, a, m)] = i
        if a == b and self.contra is None:
            self.contra = {'rule': 'self_orthogonal', 'fact': i}
        return True

    def add_prop(self, a, b, k, rule, prem, extra=None):
        if abs(k) > self.L:
            return False
        if a == b and k == 0:
            return False
        if (a, b, k) in self.prop:
            return False
        f = {'type': 'PROP', 'a': a, 'b': b, 'k': k, 'rule': rule, 'premises': prem}
        if extra:
            f.update(extra)
        i = self._new(f)
        self.prop[(a, b, k)] = i
        self.prop[(b, a, -k)] = i
        if self.distinct and a != b and k == 0 and self.contra is None:
            self.contra = {'rule': 'distinct_rays', 'fact': i}
        return True

    def rel_of(self, a):
        return [(b, m) for (x, b, m) in self.rel if x == a]

    def check_contra(self):
        if self.contra is not None:
            return True
        for (a, b, k), pid in self.prop.items():
            for (x, c, m), rid in self.rel.items():
                if x == a and c == b:
                    # a = cK^k b and a^* K^m b = 0  ->  b^* K^(m+k) b = 0
                    self.contra = {'rule': 'positivity', 'prop': pid, 'rel': rid}
                    return True
        return False

    def indep(self, b, c, j):
        """Return a justification that b and K^j c are linearly independent, or None."""
        for (x, y, r), rid in self.rel.items():
            if x == b and y == c:
                return {'kind': 'rel', 'fact': rid}
        if self.distinct and j == 0 and b != c:
            return {'kind': 'distinct_rays'}
        return None

    def saturate(self, max_rounds=60):
        for _ in range(max_rounds):
            if self.check_contra():
                return self.contra
            n0 = len(self.facts)
            # transfer and chain
            for (a, b, k), pid in list(self.prop.items()):
                for (x, c, q), rid in list(self.rel.items()):
                    if x == b:
                        self.add_rel(a, c, q - k, 'transfer', [pid, rid])
                for (x, c, l), qid in list(self.prop.items()):
                    if x == b and not (a == c and k + l == 0):
                        self.add_prop(a, c, k + l, 'chain', [pid, qid])
                if a == b and k != 0:
                    self.add_prop(a, a, 1, 'eigen', [pid])
            # common perpendicular
            for b, c in itertools.permutations(self.V, 2):
                groups = {}
                for a in self.V:
                    for (x, y, m), r1 in self.rel.items():
                        if x != a or y != b:
                            continue
                        for (x2, y2, n), r2 in self.rel.items():
                            if x2 != a or y2 != c:
                                continue
                            groups.setdefault(n - m, []).append((a, m, r1, r2))
                for j, hits in groups.items():
                    if len(hits) < 2:
                        continue
                    ind = self.indep(b, c, j)
                    if ind is None:
                        continue
                    for (a, m, r1, r2), (d, p, r3, r4) in itertools.combinations(hits, 2):
                        if a == d and m == p:
                            continue
                        self.add_prop(a, d, p - m, 'perp', [r1, r2, r3, r4],
                                      {'pair': [b, c], 'j': j, 'indep': ind})
            if len(self.facts) == n0:
                break
        self.check_contra()
        return self.contra

    def needed(self, roots):
        """Indices of facts needed for the given fact ids (transitive premises)."""
        need = set()
        stack = list(roots)
        while stack:
            i = stack.pop()
            if i in need:
                continue
            need.add(i)
            f = self.facts[i]
            stack.extend(f['premises'])
            ind = f.get('indep')
            if ind and ind.get('kind') == 'rel':
                stack.append(ind['fact'])
        return sorted(need)


def facts_json(cl, ids):
    out = []
    for i in ids:
        f = dict(cl.facts[i])
        for key in ('a', 'b'):
            f[key] = list(f[key])
        if 'pair' in f:
            f['pair'] = [list(p) for p in f['pair']]
        out.append(f)
    return out


def contra_roots(contra):
    if contra['rule'] == 'positivity':
        return [contra['prop'], contra['rel']]
    return [contra['fact']]


# ============================================================ algebraic reduction
ALGS = {}
MODE = ['B']


def alg():
    m = MODE[0]
    if m not in ALGS:
        ALGS[m] = G.Algebra(m)
    return ALGS[m]


ATOM_ORDER = ['det', 'm01', 'm02', 'm12', 'd0', 'd1', 'd2']


import random as _random
_RNG = _random.Random(12345)


_PRIME = (1 << 61) - 1


def _modc(c):
    if isinstance(c, Fraction):
        return c.numerator % _PRIME * pow(c.denominator % _PRIME, -1, _PRIME) % _PRIME
    return c % _PRIME


def _evaluate(p, pt):
    """Value of p at an integer point modulo a prime (real and imaginary parts)."""
    re = 0
    im = 0
    pw = [[1] * 40 for _ in range(len(pt))]
    for k, x in enumerate(pt):
        for e in range(1, 40):
            pw[k][e] = pw[k][e - 1] * x % _PRIME
    for m, (a, b) in p.t.items():
        v = 1
        for k, ex in enumerate(m):
            if ex:
                v = v * pw[k][ex] % _PRIME
        re = (re + _modc(a) * v) % _PRIME
        im = (im + _modc(b) * v) % _PRIME
    return re, im


def _zero_point(nm):
    """A random point (mod p) on the zero set of a positive atom (polynomial identity pretest)."""
    P_ = _PRIME
    while True:
        pt = [_RNG.randrange(1, P_) for _ in range(9)]
        d0, d1, d2, a01, b01, a02, b02, a12, b12 = pt
        inv = lambda x: pow(x % P_, -1, P_)
        if nm == 'm01':
            pt[0] = (a01 * a01 + b01 * b01) * inv(d1) % P_
        elif nm == 'm02':
            pt[0] = (a02 * a02 + b02 * b02) * inv(d2) % P_
        elif nm == 'm12':
            pt[1] = (a12 * a12 + b12 * b12) * inv(d2) % P_
        elif nm == 'det':
            m12 = (d1 * d2 - a12 * a12 - b12 * b12) % P_
            if m12 == 0:
                continue
            re_prod = (a01 * a12 - b01 * b12) * a02 + (a01 * b12 + b01 * a12) * b02
            R = d1 * (a02 * a02 + b02 * b02) + d2 * (a01 * a01 + b01 * b01) - 2 * re_prod
            pt[0] = R % P_ * inv(m12) % P_
        return pt


_ZP = {}


def maybe_divisible(p, nm):
    if nm in ('d0', 'd1', 'd2'):
        k = int(nm[1])
        return all(m[k] >= 1 for m in p.t)
    if nm not in _ZP:
        _ZP[nm] = [_zero_point(nm) for _ in range(2)]
    for pt in _ZP[nm]:
        if _evaluate(p, pt) != (0, 0):
            return False
    return True


def strip_positive(polys):
    """Divide polynomials by common positive-atom factors. Returns (polys, [atom names])."""
    A = alg()
    removed = []
    polys = list(polys)
    if all(p.is_zero() for p in polys):
        return polys, removed
    changed = True
    while changed:
        changed = False
        for nm in ATOM_ORDER:
            at = A.atoms[nm]
            nz = [p for p in polys if not p.is_zero()]
            if any(p.degree() < at.degree() for p in nz):
                continue
            if not all(maybe_divisible(p, nm) for p in nz):
                continue
            qs = []
            ok = True
            for p in polys:
                if p.is_zero():
                    qs.append(p)
                    continue
                q = p.divexact(at)
                if q is None:
                    ok = False
                    break
                qs.append(q)
            if ok:
                polys = qs
                removed.append(nm)
                changed = True
                break
    return polys, removed


def vec_degree(v):
    return max(p.degree() for p in v)


def mvec(n, v):
    return alg().apply(n, v)


def mdeg(n):
    """Degree of the coordinate matrix M(n)."""
    if n == 0:
        return 0
    if MODE[0] == 'A':
        n = -n
    return n if n > 0 else -2 * n


NO_SAME_SOURCE = [False]


def reduce_with_reference(cl, ref, max_deg=8, max_res_deg=12):
    """Assign vertex expressions starting from setting `ref`. Returns (exprs, steps, residuals)."""
    expr = {}
    steps = []
    for i in range(3):
        expr[(ref, i)] = G.unit(i)
        steps.append({'v': [ref, i], 'rule': 'REF', 'expr': None, 'removed': []})
    verts = cl.V
    cache = {}
    while True:
        best = None
        for v in verts:
            if v in expr:
                continue
            for (a, w, k), pid in cl.prop.items():
                if a == v and w in expr:
                    key = ('P', v, w, k)
                    if key not in cache:
                        cand = mvec(k, expr[w])
                        cand, removed = strip_positive(cand)
                        cache[key] = None if all(p.is_zero() for p in cand) else (cand, removed, vec_degree(cand))
                    if cache[key] is None:
                        continue
                    cand, removed, deg = cache[key]
                    kk = (deg, 0)
                    if best is None or kk < best[0]:
                        best = (kk, v, {'rule': 'PROPX', 'prop': pid, 'w': list(w), 'k': k}, cand, removed)
            rels = sorted([(w, m, rid) for (a, w, m), rid in cl.rel.items() if a == v and w in expr and w != v])
            for (w1, m1, r1), (w2, m2, r2) in itertools.combinations(rels, 2):
                if NO_SAME_SOURCE[0] and w1 == w2:
                    continue
                key = ('C', v, w1, m1, w2, m2)
                if key not in cache:
                    c1 = mvec(m1 - 1, expr[w1])
                    c2 = mvec(m2 - 1, expr[w2])
                    if vec_degree(c1) + vec_degree(c2) > max_deg + 3:
                        cache[key] = None
                        continue
                    cand = G.conjv(G.cross(c1, c2))
                    if all(p.is_zero() for p in cand):
                        cache[key] = None
                    else:
                        cand, removed = strip_positive(cand)
                        cache[key] = (cand, removed, vec_degree(cand))
                if cache[key] is None:
                    continue
                cand, removed, deg = cache[key]
                kk = (deg, 1)
                if best is None or kk < best[0]:
                    best = (kk, v, {'rule': 'CROSS', 'rels': [r1, r2], 'w': [list(w1), list(w2)],
                                    'm': [m1, m2]}, cand, removed)
        if best is None or best[0][0] > max_deg:
            break
        key, v, info, cand, removed = best
        expr[v] = cand
        info['v'] = list(v)
        info['removed'] = removed
        steps.append(info)
    residuals = []
    for (a, b, m), rid in cl.rel.items():
        if a < b and a in expr and b in expr:
            if vec_degree(expr[a]) + vec_degree(expr[b]) + mdeg(m - 1) > max_res_deg:
                continue
            r = G.herm(expr[a], mvec(m - 1, expr[b]))
            if r.is_zero():
                continue
            rr, removed = strip_positive([r])
            rr = rr[0]
            residuals.append({'rel': rid, 'a': list(a), 'b': list(b), 'm': m, 'removed': removed, 'poly': rr})
    return expr, steps, residuals


# ============================================================ LP positivity certificate
def monomials(deg, nv=G.NV):
    if nv == 1:
        yield (deg,)
        return
    for k in range(deg, -1, -1):
        for rest in monomials(deg - k, nv - 1):
            yield (k,) + rest


PHASE_FIX = [False]
PF_VARS = (4, 8)   # b01, b12: WLOG zero (diagonal unitary conjugation makes X_01, X_12 real)


def pf(p):
    if not PHASE_FIX[0]:
        return p
    q = Poly()
    q.t = {m: c for m, c in p.t.items() if all(m[k] == 0 for k in PF_VARS)}
    return q


def pf_monomials(deg):
    for m in monomials(deg):
        if not PHASE_FIX[0] or all(m[k] == 0 for k in PF_VARS):
            yield m


STRICT_ATOMS = [('d0', 1), ('d1', 1), ('d2', 1), ('m01', 2), ('m02', 2), ('m12', 2), ('det', 3),
                ('q0', 2), ('q1', 2), ('q2', 2), ('n01', 4), ('n02', 4), ('n12', 4), ('p0', 4), ('p1', 4), ('p2', 4)]
SQUARE_VARS = [3, 4, 5, 6, 7, 8]


def term_dictionary(D):
    """Products of positive atoms and squares of real coordinates, homogeneous of degree D."""
    atoms = [(nm, dg, 'strict') for nm, dg in STRICT_ATOMS] + [(f'sq{k}', 2, 'sq') for k in SQUARE_VARS]
    out = []

    def rec(i, left, chosen):
        if left == 0:
            out.append(list(chosen))
            return
        if i == len(atoms):
            return
        nm, dg, kind = atoms[i]
        # use atom i zero or more times
        rec(i + 1, left, chosen)
        c = 0
        while (c + 1) * dg <= left:
            c += 1
            rec(i + 1, left - c * dg, chosen + [nm] * c)

    rec(0, D, [])
    return out


def term_poly(names):
    A = alg()
    p = Poly.const(1)
    for nm in names:
        if nm.startswith('sq'):
            k = int(nm[2:])
            x = Poly.var(k)
            p = p * x * x
        else:
            p = p * A.atoms[nm]
    return p


_TERM_CACHE = {}


def terms_for(D):
    key = (D, PHASE_FIX[0])
    if key not in _TERM_CACHE:
        names = term_dictionary(D)
        if PHASE_FIX[0]:
            names = [n for n in names if not any(x in ('sq4', 'sq8') for x in n)]
        _TERM_CACHE[key] = [(n, pf(term_poly(n)), all(not x.startswith('sq') for x in n)) for n in names]
    return _TERM_CACHE[key]


def real_coeffs(p):
    """dict monomial -> float (real polynomial)."""
    return {m: float(a) for m, (a, b) in p.t.items()}


def lp_certificate(residuals, D, time_limit=120.0):
    """Search sum_k (alpha_k Re r_k + beta_k Im r_k) = sum c_j t_j with c >= 0, strict sum = 1."""
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    rows = {}

    def row(m):
        if m not in rows:
            rows[m] = len(rows)
        return rows[m]

    for m in pf_monomials(D):
        row(m)
    cols = []        # descriptors
    data_r, data_c, data_v = [], [], []
    for k, res in enumerate(residuals):
        p = res['poly']
        dk = p.degree()
        if dk > D or not p.is_homogeneous():
            continue
        for part, comp in (('re', pf(p.re())), ('im', pf(p.im()))):
            if comp.is_zero():
                continue
            for mu in pf_monomials(D - dk):
                j = len(cols)
                cols.append(('mult', k, part, mu))
                for m, (a, b) in comp.t.items():
                    mm = tuple(x + y for x, y in zip(m, mu))
                    data_r.append(row(mm))
                    data_c.append(j)
                    data_v.append(float(a))
    nmult = len(cols)
    terms = terms_for(D)
    strict_cols = []
    for ti, (names, tp, strict) in enumerate(terms):
        j = len(cols)
        cols.append(('term', ti))
        if strict:
            strict_cols.append(j)
        for m, (a, b) in tp.t.items():
            data_r.append(row(m))
            data_c.append(j)
            data_v.append(-float(a))
    nrows = len(rows)
    ncols = len(cols)
    # normalisation row
    norm_row = nrows
    for j in strict_cols:
        data_r.append(norm_row)
        data_c.append(j)
        data_v.append(1.0)
    Aeq = coo_matrix((data_v, (data_r, data_c)), shape=(nrows + 1, ncols)).tocsr()
    beq = np.zeros(nrows + 1)
    beq[norm_row] = 1.0
    bounds = [(None, None)] * nmult + [(0, None)] * (ncols - nmult)
    c = np.zeros(ncols)
    c[nmult:] = 1.0
    res = linprog(c, A_eq=Aeq, b_eq=beq, bounds=bounds, method='highs-ds',
                  options={'time_limit': time_limit, 'presolve': True})
    if res.status != 0:
        return None
    x = res.x
    return exactify(residuals, D, cols, x, terms, rows)


def exactify(residuals, D, cols, x, terms, rows, tol=1e-9):
    """Recover an exact rational certificate from the LP vertex solution."""
    import sympy as sp
    from sympy.polys.matrices import DomainMatrix
    supp = [j for j in range(len(cols)) if abs(x[j]) > tol]
    # exact column polynomials (as dict monomial -> Fraction)
    colpolys = []
    for j in supp:
        d = cols[j]
        if d[0] == 'mult':
            _, k, part, mu = d
            p = residuals[k]['poly']
            comp = pf(p.re() if part == 're' else p.im())
            cp = {}
            for m, (a, b) in comp.t.items():
                mm = tuple(xx + yy for xx, yy in zip(m, mu))
                cp[mm] = Fraction(a)
            colpolys.append(cp)
        else:
            tp = terms[d[1]][1]
            colpolys.append({m: -Fraction(a) for m, (a, b) in tp.t.items()})
    mons = sorted({m for cp in colpolys for m in cp})
    mi = {m: i for i, m in enumerate(mons)}
    nr = len(mons) + 1
    nc = len(supp)
    M = [[sp.Rational(0)] * nc for _ in range(nr)]
    for j, cp in enumerate(colpolys):
        for m, v in cp.items():
            M[mi[m]][j] = sp.Rational(v.numerator, v.denominator)
    rhs = [sp.Rational(0)] * nr
    for j, jj in enumerate(supp):
        d = cols[jj]
        if d[0] == 'term' and terms[d[1]][2]:
            M[nr - 1][j] = sp.Rational(1)
    rhs[nr - 1] = sp.Rational(1)
    Mat = sp.Matrix(M)
    bvec = sp.Matrix(rhs)
    try:
        sol, params = Mat.gauss_jordan_solve(bvec)
    except ValueError:
        return None
    if params.shape[0] > 0:
        # fix free parameters to rounded LP values
        subs = {}
        for pidx, prm in enumerate(params):
            subs[prm] = 0
        # choose: set free params to nearest rationals of the float solution where possible
        sol = sol.subs(subs)
    sol = [sp.Rational(s) for s in sol]   # exact (never nsimplify: it rewrites large rationals)
    # assemble and verify nonnegativity
    mult = {}
    tcoef = []
    for j, jj in enumerate(supp):
        d = cols[jj]
        val = Fraction(int(sp.numer(sol[j])), int(sp.denom(sol[j])))
        if d[0] == 'mult':
            _, k, part, mu = d
            mult.setdefault((k, part), {})[mu] = val
        else:
            if val < 0:
                return None
            if val != 0:
                tcoef.append((terms[d[1]][0], val, terms[d[1]][2]))
    if not any(v > 0 and s for _, v, s in tcoef):
        return None
    return {'D': D, 'mult': mult, 'terms': tcoef}


# ============================================================ certificate assembly
def poly_from_monodict(dct):
    p = Poly()
    for mu, v in dct.items():
        p = p + Poly({mu: (v, 0)})
    return p


def verify_identity(residuals, cert):
    lhs = Poly()
    for (k, part), dct in cert['mult'].items():
        p = residuals[k]['poly']
        comp = pf(p.re() if part == 're' else p.im())
        lhs = lhs + poly_from_monodict(dct) * comp
    rhs = Poly()
    for names, v, strict in cert['terms']:
        rhs = rhs + pf(term_poly(names)) * v
    return pf(lhs - rhs).is_zero()


def certify_combinatorial(P, edges, distinct_rays, power_limit=POWER_LIMIT):
    cl = Closure(P, edges, distinct_rays, power_limit)
    contra = cl.saturate()
    if contra is None:
        return None, cl
    ids = cl.needed(contra_roots(contra))
    cert = {'method': 'combinatorial', 'P': P, 'edges': [[list(u), list(v)] for u, v in edges],
            'assumptions': {'distinct_rays': distinct_rays, 'schmidt_rank': 3},
            'power_limit': power_limit, 'facts': facts_json(cl, ids), 'contradiction': contra}
    return cert, cl


def dedupe_residuals(residuals):
    uniq = []
    for r in sorted(residuals, key=lambda r: (r['poly'].degree(), len(r['poly'].t))):
        p = r['poly']
        dup = False
        for u in uniq:
            q = u['poly']
            if len(q.t) != len(p.t) or q.degree() != p.degree():
                continue
            # p = c q for a Gaussian-rational c ?
            m0 = next(iter(q.t))
            if m0 not in p.t:
                continue
            a, b = q.t[m0]
            c, d = p.t[m0]
            den = Fraction(a * a + b * b)
            cr, ci = (c * a + d * b) / den, (d * a - c * b) / den
            if (p - q * Poly.const(cr, ci)).is_zero():
                dup = True
                break
        if not dup:
            uniq.append(r)
    return uniq


def certify_algebraic(P, edges, cl, refs=None, modes=('B', 'A'), max_D=8, verbose=False, time_limit=120.0,
                      deadline=None, phase_fix=False):
    import time as _t
    PHASE_FIX[0] = phase_fix
    parts = sorted({u[0] for e in edges for u in e})
    refs = refs if refs is not None else parts
    reds = []
    seen = set()
    for nss in (True, False):
        NO_SAME_SOURCE[0] = nss
        for mode in modes:
            MODE[0] = mode
            for ref in refs:
                expr, steps, residuals = reduce_with_reference(cl, ref)
                residuals = dedupe_residuals(residuals)
                if not residuals:
                    continue
                sig = (mode, ref, tuple(sorted(str(sorted(r['poly'].t.items())) for r in residuals)))
                if sig in seen:
                    continue
                seen.add(sig)
                reds.append((mode, ref, expr, steps, residuals))
                if verbose:
                    print(f'   nss {nss} mode {mode} ref {ref}: {len(residuals)} residuals, degrees '
                          f'{[r["poly"].degree() for r in residuals]}', flush=True)
    NO_SAME_SOURCE[0] = False
    if not reds:
        return None
    lo = min(r[4][0]['poly'].degree() for r in reds)
    for D in range(lo, max_D + 1):
        for mode, ref, expr, steps, residuals in reds:
            if deadline is not None and _t.time() > deadline:
                return None
            MODE[0] = mode
            use = [r for r in residuals if r['poly'].degree() <= D]
            if not use:
                continue
            cert = lp_certificate(use, D, time_limit=time_limit)
            if verbose:
                print(f'      mode {mode} ref {ref} D={D}: {"found" if cert else "none"}', flush=True)
            if cert is not None and verify_identity(use, cert):
                out = assemble_algebraic(P, edges, cl, ref, steps, expr, use, cert)
                out['mode'] = mode
                if PHASE_FIX[0]:
                    out['phase_fix'] = True
                return out
    return None


def assemble_algebraic(P, edges, cl, ref, steps, expr, residuals, cert):
    # collect needed facts
    roots = []
    for s in steps:
        if s['rule'] == 'PROPX':
            roots.append(s['prop'])
        elif s['rule'] == 'CROSS':
            roots.extend(s['rels'])
    for r in residuals:
        roots.append(r['rel'])
    ids = cl.needed(roots)
    exprs = []
    for s in steps:
        e = dict(s)
        v = tuple(s['v'])
        e['expr'] = [p.to_json() for p in expr[v]]
        exprs.append(e)
    res = []
    for r in residuals:
        res.append({'rel': r['rel'], 'a': r['a'], 'b': r['b'], 'm': r['m'], 'removed': r['removed'],
                    'poly': r['poly'].to_json()})
    idx = {id(r): i for i, r in enumerate(residuals)}
    mult = []
    for (k, part), dct in cert['mult'].items():
        mult.append({'residual': k, 'part': part,
                     'poly': [[list(mu), str(v)] for mu, v in sorted(dct.items())]})
    terms = [{'atoms': names, 'coef': str(v)} for names, v, strict in cert['terms']]
    uses_distinct = any(cl.facts[i].get('indep', {}).get('kind') == 'distinct_rays' for i in ids)
    return {'method': 'algebraic', 'P': P, 'edges': [[list(u), list(v)] for u, v in edges],
            'assumptions': {'distinct_rays': uses_distinct, 'schmidt_rank': 3},
            'power_limit': cl.L, 'facts': facts_json(cl, ids), 'reference': ref,
            'expressions': exprs, 'residuals': res,
            'positivstellensatz': {'degree': cert['D'], 'multipliers': mult, 'terms': terms}}


def certify(P, edges, allow_distinct=False, max_D=8, verbose=False, time_limit=60.0, budget=180.0,
            pf_max_D=10):
    """Return an exact certificate (dict) that the edge set is unrealizable, or None.

    P: number of Alice settings; edges: [((x, i), (y, j)), ...] (G-adjacencies, x != y).
    Order of attempts: combinatorial closure; algebraic search (modes B/A, every reference
    setting, with and without same-source cross products) for degrees up to max_D; then the
    same with the phase normalisation (X_01, X_12 real) up to pf_max_D (None/0 to skip).
    allow_distinct: if True, repeat everything assuming all 3P rays pairwise distinct (the
    assumption of the original SAT model); such certificates carry assumptions.distinct_rays.
    budget: wall-time budget (s) per algebraic search; time_limit: per LP call.
    The returned dict is self-contained and is verified by check_certificates.py (pass it
    through json.dump; add 'source' if it should be matched against a saved core file).
    Uses module-level state (MODE, PHASE_FIX, NO_SAME_SOURCE): call from one thread per process.
    """
    import time as _t
    edges = [tuple(map(tuple, e)) for e in edges]
    assumption_sets = [False, True] if allow_distinct else [False]
    for distinct in assumption_sets:
        cert, cl = certify_combinatorial(P, edges, distinct)
        if cert is not None:
            return cert
        dl = None if budget is None else _t.time() + budget
        cert = certify_algebraic(P, edges, cl, max_D=max_D, verbose=verbose, time_limit=time_limit, deadline=dl)
        if cert is not None:
            return cert
        if pf_max_D:
            dl = None if budget is None else _t.time() + budget
            cert = certify_algebraic(P, edges, cl, max_D=pf_max_D, verbose=verbose, time_limit=time_limit,
                                     deadline=dl, phase_fix=True)
            PHASE_FIX[0] = False
            if cert is not None:
                return cert
    return None


if __name__ == '__main__':
    f = sys.argv[1]
    P = int(sys.argv[2])
    idx = [int(a) for a in sys.argv[3:]]
    st = json.load(open(f))
    for k in idx:
        C = st['cores'][k]
        print('core', k, len(C), 'edges', flush=True)
        c = certify(P, C, verbose=True)
        print('  ->', None if c is None else (c['method'], c.get('positivstellensatz', {}).get('degree')), flush=True)
