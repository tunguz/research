#!/usr/bin/env python3
"""Independent W_A-meeting test (own formulation, cvxpy, complex Hermitian
variables) for selected closed-set representatives.

For a closed word set T it computes
  d(T) = min || G - H ||_F  s.t.  G in C(T), Tr G = 1,  H in W_A, Tr H = 1
(W_A = intersection of the word cones K(w) of the track's 108 active words;
W is contained in W_A for ANY choice of words), and
  e(T) = min || I/3 - X ||_F  s.t. X in C(T)  (distance of I/3 to the cone).
Generators and eligibility are rebuilt from scratch (not from fl_common).

Usage: indep_wtest.py sel.json out.jsonl part nparts [solver]
sel.json: list of {"i": index into closed_600.npz, ...}
"""
import itertools
import json
import os
import sys
import time

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np

LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'
sys.path.insert(0, LAND)


def build():
    from fl_common import Setup
    S = Setup()       # used only for ray order / word indexing
    C = S.C
    rays = [np.asarray(a, dtype=complex) for a in C.rays]
    words = C.words
    slot = C.slot

    def same(a, b, tol=1e-9):
        return abs(abs(np.vdot(a, b)) - 1) < tol
    distinct = []
    for a in rays:
        if not any(same(a, c) for c in distinct):
            distinct.append(a)
    cands = []
    for i, j in itertools.combinations(range(len(rays)), 2):
        if same(rays[i], rays[j]):
            continue
        v = np.conj(np.cross(rays[i], rays[j]))
        cands.append(v / np.linalg.norm(v))
    lines = []
    for v in cands:
        if not any(same(v, w) for w in lines):
            lines.append(v)
    NWb = len(words)
    W = np.array(words)            # NW x 7
    # ray slot index for each (x, o)
    sidx = {so: s for s, so in enumerate(slot)}
    # word x slot membership
    ortho = lambda a, v: abs(np.vdot(a, v)) < 1e-9
    def hitbool(v):
        out = np.zeros(NWb, dtype=bool)
        for s, a in enumerate(rays):
            if ortho(a, v):
                x, o = slot[s]
                out |= (W[:, x] == o)
        return out
    def contbool(a):
        out = np.zeros(NWb, dtype=bool)
        for s, b in enumerate(rays):
            if same(a, b):
                x, o = slot[s]
                out |= (W[:, x] == o)
        return out
    gens = [('L', v, hitbool(v)) for v in lines] + [('P', a, contbool(a)) for a in distinct]

    def perp_basis(a):
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        U = np.array([vh[1].conj(), vh[2].conj()]).T
        assert np.allclose(a.conj() @ U, 0, atol=1e-12)
        return U
    return S, rays, words, slot, sidx, gens, perp_basis


def main():
    import cvxpy as cp
    sel = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    part, nparts = int(sys.argv[3]), int(sys.argv[4])
    solver = sys.argv[5] if len(sys.argv) > 5 else 'CLARABEL'
    S, rays, words, slot, sidx, gens, perp_basis = build()
    A = json.load(open(os.path.join(LAND, 'w_map.jsonl.active.json')))
    d = np.load(os.path.join(LAND, 'closed_600.npz'))
    packed, sizes = d['packed'], d['sizes']
    NWb = len(words)
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(json.loads(l)['i'])
    f = open(out, 'a')
    t0 = time.time()
    # W_A blocks (fixed): for each active word, the 7 ray planes
    WA_U = [[perp_basis(rays[sidx[(x, o)]]) for x, o in enumerate(words[w])] for w in A]
    for c, rec_in in enumerate(sel):
        if c % nparts != part or rec_in['i'] in done:
            continue
        i = rec_in['i']
        T = np.unpackbits(packed[i])[:NWb].astype(bool)
        assert T.sum() == sizes[i]
        elig = [g for g in gens if np.all(g[2][T])]
        # closure check: T equals the intersection of eligible masks
        inter = np.ones(NWb, dtype=bool)
        for g in elig:
            inter &= g[2]
        rec = {'i': int(i), 'size': int(sizes[i]), 'n_elig': len(elig),
               'closed': bool(np.array_equal(inter, T)) if elig else False,
               'nL': sum(1 for g in elig if g[0] == 'L'), 'nP': sum(1 for g in elig if g[0] == 'P')}
        vecs = [g[1] for g in elig if g[0] == 'L'] + [u for g in elig if g[0] == 'P' for u in perp_basis(g[1]).T]
        rec['vec_rank'] = int(np.linalg.matrix_rank(np.array(vecs), tol=1e-8)) if vecs else 0
        # generator matrix span dimension (real)
        mats = []
        for g in elig:
            if g[0] == 'L':
                mats.append(np.outer(g[1], g[1].conj()))
            else:
                U = perp_basis(g[1])
                u1, u2 = U[:, 0], U[:, 1]
                mats += [np.outer(u1, u1.conj()), np.outer(u2, u2.conj()),
                         np.outer(u1, u2.conj()) + np.outer(u2, u1.conj()),
                         1j * (np.outer(u1, u2.conj()) - np.outer(u2, u1.conj()))]
        if mats:
            R = np.array([np.concatenate([M.real.ravel(), M.imag.ravel()]) for M in mats])
            rec['span_dim'] = int(np.linalg.matrix_rank(R, tol=1e-9))
        if not elig:
            rec['dW'] = None
            f.write(json.dumps(rec) + '\n'); f.flush(); continue

        def cone_expr():
            Ls = [g for g in elig if g[0] == 'L']
            Ps = [g for g in elig if g[0] == 'P']
            cons = []
            expr = 0
            if Ls:
                cc = cp.Variable(len(Ls), nonneg=True)
                expr = expr + sum(cc[q] * np.outer(g[1], g[1].conj()) for q, g in enumerate(Ls))
            for g in Ps:
                X = cp.Variable((2, 2), hermitian=True)
                cons.append(X >> 0)
                U = perp_basis(g[1])
                expr = expr + U @ X @ U.conj().T
            return expr, cons
        # distance of I/3 to C(T)
        expr, cons = cone_expr()
        pr = cp.Problem(cp.Minimize(cp.norm(expr - np.eye(3) / 3, 'fro')), cons)
        try:
            pr.solve(solver=solver)
            rec['dI3'] = float(pr.value) if pr.value is not None else None
            rec['stI3'] = pr.status
        except Exception as e:
            rec['dI3'] = None; rec['stI3'] = 'error %s' % e
        # distance between C(T) cap {Tr=1} and W_A cap {Tr=1}
        expr, cons = cone_expr()
        G = cp.Variable((3, 3), hermitian=True)
        H = cp.Variable((3, 3), hermitian=True)
        cons += [G == expr, cp.real(cp.trace(G)) == 1, cp.real(cp.trace(H)) == 1]
        for Us in WA_U:
            acc = 0
            for U in Us:
                Y = cp.Variable((2, 2), hermitian=True)
                cons.append(Y >> 0)
                acc = acc + U @ Y @ U.conj().T
            cons.append(H == acc)
        pr = cp.Problem(cp.Minimize(cp.norm(G - H, 'fro')), cons)
        try:
            pr.solve(solver=solver)
            rec['dW'] = float(pr.value) if pr.value is not None else None
            rec['stW'] = pr.status
            if G.value is not None:
                Gv = G.value
                rec['G'] = [[[float(z.real), float(z.imag)] for z in row] for row in Gv]
                rec['eigG'] = [float(e) for e in np.linalg.eigvalsh(Gv)]
        except Exception as e:
            rec['dW'] = None; rec['stW'] = 'error %s' % e
        rec['t'] = time.time() - t0
        f.write(json.dumps(rec) + '\n'); f.flush()
        print(c, rec['size'], rec.get('dI3'), rec.get('dW'), rec.get('stW'), '%.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
