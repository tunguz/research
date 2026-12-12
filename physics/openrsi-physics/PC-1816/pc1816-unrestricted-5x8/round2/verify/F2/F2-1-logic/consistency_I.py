#!/usr/bin/env python3
"""Semantic cross-check at G = I/3 (a point of ball n W'):
every word set the track's column generation found excludable at I/3 (data/fixed_I.json 'cols')
must be UNSEPARATED by the certificate's masks (computed by indep_verify.py, auditor's own
geometry), and its weighted-word weight must be <= CAP = 212.  In addition, a sample of
columns (largest weight first) is re-tested for membership I/3 in C(T) with the auditor's
own SDP (cvxpy/Clarabel), using the auditor's own generator set.
Usage: python consistency_I.py CERT.json MASKS.json FIXED_I.json [n_sdp]"""
import itertools
import json
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import indep_verify as iv  # noqa: E402  (auditor's own code)


def main():
    cert = json.load(open(sys.argv[1]))
    md = json.load(open(sys.argv[2]))
    fx = json.load(open(sys.argv[3]))
    nsdp = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    masks = [int(x) for x in md['masks']]
    # rebuild auditor geometry (same as indep_verify) to get elig of ALL words
    bases = iv.build_configuration()
    rays = [r for B in bases for r in B]
    basis_of = [x for x, B in enumerate(bases) for _ in B]
    keys = [iv.key(r) for r in rays]
    lines = {}
    for i, j in itertools.combinations(range(21), 2):
        v = iv.nullvec(tuple(iv.fcj(x) for x in rays[i]), tuple(iv.fcj(x) for x in rays[j]))
        lines.setdefault(iv.key(v), v)
    lines = list(lines.values())
    inc = [frozenset(s for s in range(21) if iv.finner(rays[s], v) == iv.FZ) for v in lines]
    nl = len(lines)
    ng = nl + 21
    tab = []
    for B in cert['ray_table']:
        row = []
        for r in B:
            v = tuple((iv.Fr(iv.zw_to_s2(e)[0], 2), iv.Fr(iv.zw_to_s2(e)[1], 2)) for e in r)
            row.append(keys.index(iv.key(v)))
        tab.append(row)
    words = list(itertools.product(range(3), repeat=7))      # track's word indexing (geom.py)

    def elig_spec(spec):
        S = {tab[x][o] for x, o in enumerate(spec)}
        e = 0
        for l in range(nl):
            if inc[l] & S:
                e |= 1 << l
        for s in S:
            e |= 1 << (nl + s)
        return e

    welig = [elig_spec(w) for w in words]
    wt = {}
    for spec, w in cert['weighted_words']:
        wt[int(''.join(map(str, spec)), 3)] = int(w)
    # check that the dumped eligibility (indep_verify) agrees
    assert [welig[int(''.join(map(str, s)), 3)] for s, _ in cert['weighted_words']] == [int(x) for x in md['elig']]
    full = (1 << ng) - 1

    def separated(E):
        return any(E & ~mk == 0 for mk in masks)

    cols = [int(h, 16) for h in fx['cols']]
    res = []
    for ci, c in enumerate(cols):
        sel = [w for w in wt if (c >> w) & 1]
        E = full
        for w in sel:
            E &= welig[w]
        res.append((sum(wt[w] for w in sel), separated(E), bin(c).count('1'), ci))
    out = {'n_cols': len(cols), 'max_weighted_weight': max(r[0] for r in res),
           'n_separated_cols': sum(1 for r in res if r[1]),
           'size_hist_top': sorted({r[2] for r in res})[-5:],
           'weights_of_size_1080_or_722': sorted({(r[2], r[0]) for r in res if r[2] in (1080, 722)})}
    # auditor SDP: is I/3 in C(T) for the FULL column T (all its words)?
    import cvxpy as cp
    Lf = []
    for v in lines:
        z = np.array([complex(float(x[0]), float(x[1]) * 3 ** 0.5) for x in v])
        Lf.append(z / np.linalg.norm(z))
    Rf = []
    for v in rays:
        z = np.array([complex(float(x[0]), float(x[1]) * 3 ** 0.5) for x in v])
        Rf.append(z / np.linalg.norm(z))
    Pf = []
    for s in range(21):
        o = [t for t in range(21) if basis_of[t] == basis_of[s] and t != s]
        Pf.append(np.array([Rf[o[0]], Rf[o[1]]]).T)

    def in_cone(E, G):
        Ls = [l for l in range(nl) if (E >> l) & 1]
        Ps = [s for s in range(21) if (E >> (nl + s)) & 1]
        lam = cp.Variable(len(Ls), nonneg=True) if Ls else None
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        expr = 0
        if Ls:
            expr = expr + sum(lam[i] * np.outer(Lf[l], Lf[l].conj()) for i, l in enumerate(Ls))
        for X, s in zip(Xs, Ps):
            expr = expr + Pf[s] @ X @ Pf[s].conj().T
        t = cp.Variable()
        cons = [X >> 0 for X in Xs] + [cp.norm(expr - G, 'fro') <= t]
        prob = cp.Problem(cp.Minimize(t), cons)
        prob.solve(solver=cp.CLARABEL)
        return float(t.value)

    G = np.eye(3) / 3
    order = sorted(range(len(res)), key=lambda i: -res[i][0])[:nsdp]
    sdp = []
    for i in order:
        c = cols[i]
        E = full
        x = c
        while x:
            low = x & -x
            E &= welig[low.bit_length() - 1]
            x ^= low
        resid = in_cone(E, G)
        sdp.append({'col': i, 'weight': res[i][0], 'size': res[i][2], 'separated': res[i][1],
                    'sdp_residual_I3': resid})
    out['sdp_checks'] = sdp
    out['sdp_max_residual'] = max(d['sdp_residual_I3'] for d in sdp)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
