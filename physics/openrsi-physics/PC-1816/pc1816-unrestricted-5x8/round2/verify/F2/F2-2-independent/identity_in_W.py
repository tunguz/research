#!/usr/bin/env python3
"""Exact check that I/3 lies in W for the seven-basis Fourier configuration:
for every one of the 3^7 = 2187 words w, exhibit an exact decomposition
    I = sum_k lam_k v_k v_k^+ / (v_k^+ v_k),   lam_k >= 0 rational,
with every v_k orthogonal to some ray of w (so v_k v_k^+ in PSD(a^perp)).
Candidate vectors for a ray a: the common perpendiculars conj(a x b) of a with
every other ray b of the configuration.  A float LP (HiGHS) proposes a support;
the coefficients are then solved and checked in exact arithmetic (Q(sqrt(-3))).
Usage: python identity_in_W.py OUT.json
"""
import itertools
import json
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import verify_cuts_indep as V  # noqa: E402


def cross_perp(a, b):
    c = (V.qs(V.qm(a[1], b[2]), V.qm(a[2], b[1])),
         V.qs(V.qm(a[2], b[0]), V.qm(a[0], b[2])),
         V.qs(V.qm(a[0], b[1]), V.qm(a[1], b[0])))
    return V.vconj(c)          # orthogonal to a and b w.r.t. u^+ v


def coords(v):
    """9 rational coordinates of v v^+ / (v^+ v): diag(3), Re/sqrt(-3)-parts of (0,1),(0,2),(1,2)"""
    n = V.vdot(v, v)[0]
    out = []
    for i in range(3):
        out.append(V.qn(v[i]) / n)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        e = V.qm(v[i], V.qc(v[j]))
        out.append(e[0] / n)
        out.append(e[1] / n)
    return out


TARGET = [Fr(1), Fr(1), Fr(1), Fr(0), Fr(0), Fr(0), Fr(0), Fr(0), Fr(0)]


def exact_solve(cols, support):
    """solve sum_{k in support} lam_k cols[k] = TARGET exactly (Gauss-Jordan); free vars = 0"""
    m = len(TARGET)
    n = len(support)
    A = [[cols[support[j]][i] for j in range(n)] + [TARGET[i]] for i in range(m)]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if A[i][n] != 0:
            return None
    lam = [Fr(0)] * n
    for i, c in enumerate(piv):
        lam[c] = A[i][n]
    return lam


def main():
    bases = V.configuration(False)
    rays = [a for B in bases for a in B]
    # candidate perpendicular vectors per ray (deduplicated as lines)
    cand = []
    for i, a in enumerate(rays):
        seen = {}
        for j, b in enumerate(rays):
            if j == i:
                continue
            p = cross_perp(a, b)
            assert any(x != V.Z0 for x in p)
            assert V.vdot(a, p) == V.Z0
            seen.setdefault(V.line_key(p), p)
        cand.append(list(seen.values()))
    out = {'n_words': 0, 'n_certified': 0, 'failed_words': [], 'max_support': 0}
    cert_examples = {}
    rng = np.random.default_rng(1)
    for w in itertools.product(range(3), repeat=7):
        out['n_words'] += 1
        word_rays = [3 * x + o for x, o in enumerate(w)]
        vecs = {}
        for r in word_rays:
            for v in cand[r]:
                vecs.setdefault(V.line_key(v), v)
        vecs = list(vecs.values())
        cols = [coords(v) for v in vecs]
        A = np.array([[float(c[i]) for c in cols] for i in range(9)])
        b = np.array([float(t) for t in TARGET])
        ok = False
        for attempt in range(6):
            cost = np.zeros(len(vecs)) if attempt == 0 else rng.random(len(vecs))
            res = linprog(cost, A_eq=A, b_eq=b, bounds=(0, None), method='highs-ds')
            if res.status != 0:
                break
            support = [k for k in range(len(vecs)) if res.x[k] > 1e-10]
            lam = exact_solve(cols, support)
            if lam is None or any(x < 0 for x in lam):
                continue
            # exact verification of the decomposition
            S = [[V.Z0] * 3 for _ in range(3)]
            for k, l in zip(support, lam):
                v = vecs[k]
                n = V.vdot(v, v)[0]
                assert any(V.vdot(rays[r], v) == V.Z0 for r in word_rays)
                for i in range(3):
                    for j in range(3):
                        S[i][j] = V.qa(S[i][j], V.qscal(l / n, V.qm(v[i], V.qc(v[j]))))
            if all(S[i][j] == (V.Z1 if i == j else V.Z0) for i in range(3) for j in range(3)):
                ok = True
                out['max_support'] = max(out['max_support'], sum(1 for x in lam if x > 0))
                if w in ((0, 1, 1, 1, 1, 1, 1), (0, 0, 0, 0, 0, 0, 0), (2, 2, 2, 2, 2, 2, 2)):
                    cert_examples[str(w)] = [{'v': [[str(t) for t in z] for z in vecs[k]], 'lam': str(l)}
                                             for k, l in zip(support, lam) if l != 0]
                break
        if ok:
            out['n_certified'] += 1
        else:
            out['failed_words'].append(list(w))
    out['examples'] = cert_examples
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'examples'}, indent=1))


if __name__ == '__main__':
    main()
