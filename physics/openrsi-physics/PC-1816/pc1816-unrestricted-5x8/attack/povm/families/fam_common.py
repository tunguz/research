"""Shared helpers for track C3: Cabello-type Alice families
(standard basis + coordinate-sign / phase copies of one orthogonal/unitary O).

All evaluation is at the maximally entangled state unless stated otherwise.
Alice configurations are given by their steered rays (the convention of
search/evaluator.py).  The families below are closed under complex
conjugation (real O) or are enumerated together with their conjugates, so
the steered-ray convention loses nothing.
"""
import itertools
import os
import sys
import time
import warnings

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SEARCH = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'search'))
sys.path.insert(0, SEARCH)

from evaluator import Config, same_ray, is_orth, normalize, perp   # noqa: E402
from cover import maximal_masks, popcount, milp_min_cover, lp_cover_bound   # noqa: E402

warnings.filterwarnings('ignore')

W3 = np.exp(2j * np.pi / 3)


# ---------------------------------------------------------------- matrices
def quat_rot(a, b, c, d):
    """Integer matrix n*R for the rotation of quaternion (a,b,c,d), n = norm."""
    return np.array([
        [a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)],
        [2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)],
        [2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d]], dtype=np.int64)


def canon_abs(M):
    """Canonical key of |M| (integer matrix) under row and column permutations."""
    A = np.abs(np.asarray(M))
    best = None
    for p in itertools.permutations(range(3)):
        for q in itertools.permutations(range(3)):
            key = tuple(A[np.ix_(p, q)].ravel().tolist())
            if best is None or key < best:
                best = key
    return best


def real_rational_orthogonals(nmax):
    """Representatives of rational orthogonal 3x3 matrices n*O (integer, n<=nmax)
    up to left/right signed permutations (row signs, column signs, row and
    column permutations).  For a real matrix this double coset determines the
    Cabello-type configuration {I} u {diag(1,+-1,+-1) O} up to a monomial
    unitary (row permutations conjugate the standard basis to itself, row
    signs permute the four copies, column operations relabel rays).  Returns
    list of (n, M) with M integer and M M^T = n^2 I."""
    reps = {}
    lim = int(np.sqrt(nmax)) + 1
    for a in range(0, lim + 1):
        for b in range(-lim, lim + 1):
            for c in range(-lim, lim + 1):
                for d in range(-lim, lim + 1):
                    n = a * a + b * b + c * c + d * d
                    if n == 0 or n > nmax:
                        continue
                    if np.gcd.reduce([a, b, c, d]) != 1:
                        continue
                    M = quat_rot(a, b, c, d)
                    g = int(np.gcd.reduce(M.ravel()))
                    if g == 0:
                        continue
                    M = M // g
                    nn = n // g
                    assert (M @ M.T == nn * nn * np.eye(3, dtype=np.int64)).all()
                    # sign pattern matters only through the absolute pattern for
                    # matrices with full row/column sign freedom: for an orthogonal
                    # matrix |M| plus orthogonality fixes the signs up to row/col
                    # signs EXCEPT for possible inequivalent sign solutions; keep
                    # the key on (|M|, sign-class).
                    key = (nn, canon_abs(M), sign_class(M))
                    if key not in reps:
                        reps[key] = (nn, M)
    return sorted(reps.values(), key=lambda t: (t[0], tuple(np.abs(t[1]).ravel())))


def sign_class(M):
    """Invariant of the sign pattern of M under row/col sign flips and
    simultaneous permutations: multiset of products over 2x2 minors' corner
    signs (zero entries give 0)."""
    S = np.sign(np.asarray(M))
    best = None
    for p in itertools.permutations(range(3)):
        for q in itertools.permutations(range(3)):
            T = S[np.ix_(p, q)]
            # normalise: make first nonzero of each row positive then each column
            T = T.copy()
            for i in range(3):
                nz = [x for x in T[i] if x != 0]
                if nz and nz[0] < 0:
                    T[i] = -T[i]
            for j in range(3):
                nz = [x for x in T[:, j] if x != 0]
                if nz and nz[0] < 0:
                    T[:, j] = -T[:, j]
            A = np.abs(np.asarray(M))[np.ix_(p, q)]
            key = (tuple(A.ravel().tolist()), tuple(T.ravel().tolist()))
            if best is None or key < best:
                best = key
    return best[1]


# ---------------------------------------------------------------- configurations
def cols(M):
    """Columns of a 3x3 matrix as a list of normalised rays."""
    M = np.asarray(M, dtype=complex)
    return [normalize(M[:, j]) for j in range(3)]


def std_basis():
    return [np.eye(3, dtype=complex)[k] for k in range(3)]


def diag_copy(M, d):
    return np.diag(np.asarray(d, dtype=complex)) @ np.asarray(M, dtype=complex)


SIGN4 = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]


def sign_family(M, which=None, with_std=True):
    which = SIGN4 if which is None else which
    al = [std_basis()] if with_std else []
    for d in which:
        al.append(cols(diag_copy(M, d)))
    return al


def basis_key(B):
    """Hashable key of an orthonormal basis as an unordered set of rays."""
    keys = []
    for v in B:
        v = np.asarray(v, dtype=complex)
        k = int(np.argmax(np.abs(v) > 1e-9))
        v = v * np.conj(v[k]) / abs(v[k])
        keys.append(tuple(np.round(np.concatenate([v.real, v.imag]), 7).tolist()))
    return tuple(sorted(keys))


def distinct_bases(al):
    seen = set(); out = []
    for B in al:
        k = basis_key(B)
        if k not in seen:
            seen.add(k); out.append(B)
    return out


def orthonormal_ok(al, tol=1e-9):
    for B in al:
        for a, b in itertools.combinations(B, 2):
            if abs(np.vdot(a, b)) > tol:
                return False
    return True


# ---------------------------------------------------------------- evaluation
def projective_eval(alice, target=None, realize=True, milp_time=60):
    """Projective Bob bases with continuous orientations (evaluator case split).
    Returns dict with conservative LP, conservative MILP, realizable MILP."""
    C = Config(alice)
    t = time.time()
    ms = C.candidate_masks(include_free=True)
    allm = list(ms)
    nb = len(C.words)
    out = {'m': C.m, 'words': nb, 'special_lines': len(C.S),
           'inc_hist': {}, 'n_masks': len(allm)}
    for s in C.S:
        k = len(C.incidence(s))
        out['inc_hist'][k] = out['inc_hist'].get(k, 0) + 1
    big = max((popcount(m) for m, (k, v) in ms.items() if k != 'v'), default=0)
    bigv = max((popcount(m) for m in allm), default=0)
    out['max_mask_nonfree'] = big
    out['max_mask_all'] = bigv
    lp = lp_cover_bound(allm, nb)
    out['lp_conservative'] = lp
    if lp == float('inf'):
        out['milp_conservative'] = None
        out['milp_realizable'] = None
        out['time'] = time.time() - t
        return out
    k, _ = milp_min_cover(allm, nb, time_limit=milp_time)
    out['milp_conservative'] = k
    if realize:
        msr = C.candidate_masks(include_free='realizable')
        lpr = lp_cover_bound(list(msr), nb)
        out['lp_realizable'] = lpr
        if lpr < float('inf'):
            kr, solr = milp_min_cover(list(msr), nb, time_limit=milp_time)
        else:
            kr, solr = None, None
        out['milp_realizable'] = kr
        if solr is not None:
            out['realizable_solution_kinds'] = [msr[mk][0] for mk in solr]
    out['time'] = time.time() - t
    return out


def povm_cg(alice, G=None, node_limit=300_000, max_iter=200):
    import povm_check as PC
    t = time.time()
    try:
        tstar, done, cols_ = PC.column_generation(alice, G=G, verbose=False, node_limit=node_limit,
                                                  max_iter=max_iter, return_cols=True)
        return {'cg_lp': tstar, 'cg_complete': bool(done), 'cg_cols': len(cols_), 'cg_time': time.time() - t,
                'cols': cols_}
    except Exception as e:
        return {'cg_lp': None, 'cg_complete': False, 'cg_error': repr(e), 'cg_time': time.time() - t}
