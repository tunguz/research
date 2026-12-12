"""Independent exact re-derivation of projective-Bob exclusion masks for Alice
configurations drawn from E57 (maximally entangled state, G = I).

Bob basis {b1,b2,b3} excludes Alice word w iff every b_j is orthogonal to some
Alice ray used by w.  Case split on the number of 'special' outcomes (vectors
orthogonal to >= 2 non-parallel Alice rays):
  3 or 2 special : {s, t, conj(s x t)} for orthogonal special lines s, t
  1 special s    : {s, conj(s x a), conj(s x conj(s x a))} for an Alice ray a not || s,
                   or (s = Alice ray r, other two outcomes single-incidence in r^perp):
                   mask = contains(r) & hit(r)  (realisable: any b2,b3 in r^perp do at least this)
  0 special      : each outcome has exactly one incidence direction; directions distinct;
                   mask = contains(a1)&contains(a2)&contains(a3) (CONSERVATIVE: all triples)
Everything with exact Eisenstein-integer arithmetic.
"""
import itertools
from fractions import Fraction

import numpy as np

import eis

NW_CACHE = {}


def word_fix(m):
    """fix[x][o] = bool array over the 3^m words (itertools.product order)."""
    if m in NW_CACHE:
        return NW_CACHE[m]
    W = np.array(list(itertools.product(range(3), repeat=m)), dtype=np.int8)
    FIX = np.zeros((3 * m, len(W)), dtype=bool)
    for x in range(m):
        for o in range(3):
            FIX[3 * x + o] = W[:, x] == o
    NW_CACHE[m] = (W, FIX)
    return W, FIX


def to_int(boolrow):
    return int.from_bytes(np.packbits(boolrow, bitorder='little').tobytes(), 'little')


def popcount(x):
    return bin(x).count('1')


def maximal(masks):
    ms = sorted(set(m for m in masks if m), key=popcount, reverse=True)
    out = []
    for m in ms:
        if not any((m | o) == o for o in out):
            out.append(m)
    return out


def config_masks(R, bases, idx, conservative_free=True, return_kinds=False):
    m = len(idx)
    W, FIX = word_fix(m)
    slots = np.array([R[i] for b in idx for i in bases[b]])         # (3m, 3, 2)
    # distinct directions
    dkeys, dirs, dir_of = {}, [], []
    for s in slots:
        k = eis.key(s)
        if k not in dkeys:
            dkeys[k] = len(dirs)
            dirs.append(s)
        dir_of.append(dkeys[k])
    dirs = np.array(dirs)
    nd = len(dirs)
    contains = np.zeros((nd, FIX.shape[1]), dtype=bool)
    for s, d in enumerate(dir_of):
        contains[d] |= FIX[s]

    def hit(V):
        """V (n,3,2) -> (n, nwords) bool: words containing an Alice ray orthogonal to V[i]."""
        Z = np.all(eis.inner(slots[None, :], V[:, None]) == 0, axis=-1)   # (n, 3m)
        return (Z.astype(np.int32) @ FIX.astype(np.int32)) > 0

    # special lines
    S, skeys = [], set()
    for i, j in itertools.combinations(range(len(slots)), 2):
        if dir_of[i] == dir_of[j]:
            continue
        p = eis.perp(slots[i], slots[j])
        k = eis.key(p)
        if k not in skeys:
            skeys.add(k)
            S.append(p)
    S = np.array(S)
    nS = len(S)
    hS = hit(S)
    masks = {}

    def add(row, kind, vecs=None):
        v = to_int(row)
        if v and v not in masks:
            masks[v] = (kind, vecs)

    # two (or three) special: orthogonal special pairs
    OS_ = np.all(eis.inner(S[:, None], S[None, :]) == 0, axis=-1)
    I, J = np.nonzero(np.triu(OS_, 1))
    if len(I):
        T = eis.perp(S[I], S[J])
        hT = hit(T)
        rows = hS[I] & hS[J] & hT
        for q, r in enumerate(rows):
            add(r, 'ii', (S[I[q]], S[J[q]], T[q]))
    # one special s, Alice direction a not parallel to s
    pairs = [(i, d) for i in range(nS) for d in range(nd) if not eis.parallel(S[i], dirs[d])]
    if pairs:
        Pi = np.array([p[0] for p in pairs]); Pd = np.array([p[1] for p in pairs])
        V2 = eis.perp(S[Pi], dirs[Pd])
        V3 = eis.perp(S[Pi], V2)
        rows = hS[Pi] & hit(V2) & hit(V3)
        for q, r in enumerate(rows):
            add(r, 'iii', (S[Pi[q]], V2[q], V3[q]))
    # s = Alice ray r, other two outcomes free in r^perp
    hD = hit(dirs)
    for d in range(nd):
        add(contains[d] & hD[d], 'iv', (dirs[d],))
    # no special outcome (conservative: all triples of distinct directions)
    if conservative_free:
        for a, b, c in itertools.combinations(range(nd), 3):
            add(contains[a] & contains[b] & contains[c], 'v', (dirs[a], dirs[b], dirs[c]))
    mm = maximal(list(masks))
    if return_kinds:
        return mm, masks, S, dirs, slots
    return mm


def incidence(mm, nbits):
    from scipy.sparse import lil_matrix
    A = lil_matrix((nbits, len(mm)), dtype=float)
    for j, m in enumerate(mm):
        x = m
        while x:
            low = x & -x
            A[low.bit_length() - 1, j] = 1.0
            x ^= low
    return A.tocsr()


def lp_dual_certificate(mm, nbits, denom=2000):
    """Packing LP max sum y s.t. sum_{w in m} y_w <= 1 for every candidate mask m.
    Returns (float LP value, exact Fraction lower bound on the cover number from a
    rationalised, rescaled dual y)."""
    from scipy.optimize import linprog
    A = incidence(mm, nbits)                      # nbits x n
    res = linprog(-np.ones(nbits), A_ub=A.T.tocsr(), b_ub=np.ones(len(mm)), bounds=(0, None),
                  method='highs')
    assert res.status == 0, res.message
    y = np.maximum(res.x, 0)
    Y = np.array([Fraction(float(t)).limit_denominator(denom) for t in y])
    import math
    D = 1
    for f in Y:
        D = math.lcm(D, f.denominator)
    Yi = [f * D for f in Y]
    assert all(t.denominator == 1 and t >= 0 for t in Yi)
    Yi = np.array([int(t) for t in Yi], dtype=object)
    # exact column sums
    best = 0
    Acsc = A.tocsc()
    for j in range(len(mm)):
        rows = Acsc.indices[Acsc.indptr[j]:Acsc.indptr[j + 1]]
        s = sum(Yi[r] for r in rows)
        if s > best:
            best = s
    tot = sum(Yi)
    return -res.fun, (Fraction(int(tot), int(best)) if best else None)


def sat_cover(mm, nbits, k, time_budget=None):
    """Exact: is there a cover of all nbits words by <= k of the masks?  CaDiCaL.
    Returns (True, chosen) / (False, None)."""
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    n = len(mm)
    cnf = []
    cover_lists = [[] for _ in range(nbits)]
    for j, m in enumerate(mm):
        x = m
        while x:
            low = x & -x
            cover_lists[low.bit_length() - 1].append(j + 1)
            x ^= low
    for w in range(nbits):
        if not cover_lists[w]:
            return False, None
        cnf.append(cover_lists[w])
    card = CardEnc.atmost(lits=list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.seqcounter)
    with Solver(name='cadical195', bootstrap_with=cnf + card.clauses) as s:
        ok = s.solve()
        if ok:
            model = s.get_model()
            chosen = [j for j in range(n) if model[j] > 0]
            return True, chosen
        return False, None


def milp_maxcov(mm, nbits, k, time_limit=300):
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import hstack, eye, csr_matrix
    A = incidence(mm, nbits)
    n = len(mm)
    c = np.concatenate([np.zeros(n), -np.ones(nbits)])
    cons = [LinearConstraint(hstack([-A, eye(nbits)]).tocsr(), -np.inf, 0),
            LinearConstraint(csr_matrix(np.concatenate([np.ones(n), np.zeros(nbits)])[None, :]), k, k)]
    integ = np.concatenate([np.ones(n), np.zeros(nbits)])
    res = milp(c=c, constraints=cons, integrality=integ, bounds=Bounds(0, 1),
               options={'time_limit': time_limit, 'presolve': True, 'mip_rel_gap': 0.0})
    if res.x is None:
        return None, None, res.status
    chosen = [j for j in range(n) if res.x[j] > 0.5]
    cov = 0
    for j in chosen:
        cov |= mm[j]
    return popcount(cov), chosen, res.status
