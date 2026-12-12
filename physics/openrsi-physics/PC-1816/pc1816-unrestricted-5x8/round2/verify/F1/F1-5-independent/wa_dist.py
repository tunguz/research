#!/usr/bin/env python3
"""Independent W_A-meeting test (F1-5 check), different method from the track:
for each closed-set orbit representative T (closed_reps_600.npz, this folder) solve
the DISTANCE problem

    d(T) = min || G1 - G2 ||_F   s.t.  G1 in cone(elig T), Tr G1 = 1,
                                       G2 in K(w) for every w in A, Tr G2 = 1,

where A = the track's 108 active words (w_map.jsonl.active.json, read-only input)
and K(w) = sum_x PSD(a_{w,x}-perp).  d(T) = 0 iff R(T) meets W_A.  The problem is
always feasible, so the solver returns a number (a margin) instead of a status.
Own conic model (Clarabel, SOC representation of 2x2 Hermitian PSD blocks, own
orthonormal complements); generator data from cfg_exact.npz (exact rebuild).
Usage: wa_dist.py out.jsonl part nparts
"""
import json
import os
import sys
import time

import numpy as np
from scipy import sparse

HERE = os.path.dirname(os.path.abspath(__file__))
TR = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')


def hvec(M):
    r2 = np.sqrt(2.0)
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real,
                     r2 * M[0, 1].real, r2 * M[0, 2].real, r2 * M[1, 2].real,
                     r2 * M[0, 1].imag, r2 * M[0, 2].imag, r2 * M[1, 2].imag])


def perp_basis(a):
    """Orthonormal basis (3x2) of the orthogonal complement of a (Gram-Schmidt on
    the coordinate vectors)."""
    a = a / np.linalg.norm(a)
    out = []
    for k in np.argsort(np.abs(a)):           # start with coordinates where a is small
        e = np.zeros(3, complex); e[k] = 1
        v = e - a * np.vdot(a, e)
        for u in out:
            v = v - u * np.vdot(u, v)
        n = np.linalg.norm(v)
        if n > 1e-8:
            out.append(v / n)
        if len(out) == 2:
            break
    U = np.array(out).T
    assert np.allclose(U.conj().T @ a, 0) and np.allclose(U.conj().T @ U, np.eye(2))
    return U


def plane_block(U):
    u1, u2 = U[:, 0], U[:, 1]
    return np.array([hvec(np.outer(u1, u1.conj())), hvec(np.outer(u2, u2.conj())),
                     hvec(np.outer(u1, u2.conj()) + np.outer(u2, u1.conj())),
                     hvec(1j * (np.outer(u1, u2.conj()) - np.outer(u2, u1.conj())))]).T   # 9x4 (p,s,q,r)


class Model:
    def __init__(self):
        d = np.load(os.path.join(HERE, 'cfg_exact.npz'))
        self.M = d['masks']
        self.lines = d['line_vecs']
        self.rays = d['ray_vecs']
        self.distinct = d['distinct_vecs']
        self.nl = len(self.lines)
        self.ng = self.M.shape[0]
        self.Lv = np.array([hvec(np.outer(v, v.conj())) for v in self.lines])      # nl x 9
        self.Pb = [plane_block(perp_basis(a)) for a in self.distinct]               # 9x4 each
        self.slot_plane = [int(np.argmax([abs(abs(np.vdot(a, r)) - 1) < 1e-9 for a in self.distinct])) for r in self.rays]
        self.A = json.load(open(os.path.join(TR, 'w_map.jsonl.active.json')))
        self.words = np.array(np.unravel_index(np.arange(3 ** 7), (3,) * 7)).T

    def word_planes(self, w):
        return [self.slot_plane[3 * x + int(o)] for x, o in enumerate(self.words[w])]

    def dist(self, E, words=None, G2fixed=None, tol=1e-10):
        """E: bool array over generators.  words: list of word indices for W_A
        (default self.A).  G2fixed: if given, G2 is this fixed matrix (trace 1)."""
        import clarabel
        words = self.A if words is None else words
        gl = np.nonzero(E)[0]
        Ls = [g for g in gl if g < self.nl]
        Ps = [g - self.nl for g in gl if g >= self.nl]
        nL, nP = len(Ls), len(Ps)
        # variable layout: [t | c (nL) | X (4 nP) | g2 (9) | Y (len(words)*7*4)]
        nW = 0 if G2fixed is not None else len(words)
        ix_t = 0
        ix_c = 1
        ix_X = ix_c + nL
        ix_g2 = ix_X + 4 * nP
        ix_Y = ix_g2 + 9
        n = ix_Y + 28 * nW
        rowsZ, bZ = [], []
        # g1 = Lc + Pb X ; build 9 x n matrix B1 with g1 = B1 x
        B1 = sparse.lil_matrix((9, n))
        for q, g in enumerate(Ls):
            B1[:, ix_c + q] = self.Lv[g][:, None]
        for q, p in enumerate(Ps):
            B1[:, ix_X + 4 * q: ix_X + 4 * q + 4] = self.Pb[p]
        B1 = B1.tocsr()
        tr = np.zeros(9); tr[:3] = 1.0
        Zrows = [sparse.csr_matrix(tr @ B1)]          # Tr G1 = 1
        Zb = [np.array([1.0])]
        if G2fixed is None:
            r = sparse.lil_matrix((1, n)); r[0, ix_g2:ix_g2 + 3] = 1.0
            Zrows.append(r.tocsr()); Zb.append(np.array([1.0]))
            for k, w in enumerate(words):
                R = sparse.lil_matrix((9, n))
                R[:, ix_g2:ix_g2 + 9] = np.eye(9)
                for x, p in enumerate(self.word_planes(w)):
                    o = ix_Y + 28 * k + 4 * x
                    R[:, o:o + 4] = -self.Pb[p]
                Zrows.append(R.tocsr()); Zb.append(np.zeros(9))
            g2part = sparse.lil_matrix((9, n)); g2part[:, ix_g2:ix_g2 + 9] = np.eye(9)
            g2part = g2part.tocsr(); g2const = np.zeros(9)
        else:
            g2part = sparse.csr_matrix((9, n)); g2const = hvec(G2fixed)
        Arows = [sparse.vstack(Zrows)]
        b = [np.concatenate(Zb)]
        cones = [clarabel.ZeroConeT(Arows[0].shape[0])]
        # SOC(10): (t, g1 - g2)   s = b - A x  -> A = -[e_t; B1 - g2part], b = [0; -g2const]
        Asoc = sparse.vstack([sparse.csr_matrix(([-1.0], ([0], [ix_t])), shape=(1, n)), -(B1 - g2part)])
        Arows.append(Asoc); b.append(np.concatenate([[0.0], -g2const])); cones.append(clarabel.SecondOrderConeT(10))
        if nL:
            An = sparse.csr_matrix((-np.ones(nL), (np.arange(nL), ix_c + np.arange(nL))), shape=(nL, n))
            Arows.append(An); b.append(np.zeros(nL)); cones.append(clarabel.NonnegativeConeT(nL))
        blocks = [ix_X + 4 * q for q in range(nP)] + [ix_Y + 4 * j for j in range(7 * nW)]
        if blocks:
            data, ri, ci = [], [], []
            for k, o in enumerate(blocks):
                base = 4 * k
                # (p+s, p-s, 2q, 2r)
                for (rr, cc, vv) in [(0, 0, -1), (0, 1, -1), (1, 0, -1), (1, 1, 1), (2, 2, -2), (3, 3, -2)]:
                    data.append(vv); ri.append(base + rr); ci.append(o + cc)
            Ab = sparse.csr_matrix((data, (ri, ci)), shape=(4 * len(blocks), n))
            Arows.append(Ab); b.append(np.zeros(4 * len(blocks)))
            cones += [clarabel.SecondOrderConeT(4)] * len(blocks)
        A = sparse.vstack(Arows).tocsc()
        bb = np.concatenate(b)
        P = sparse.csc_matrix((n, n))
        qv = np.zeros(n); qv[ix_t] = 1.0
        st = clarabel.DefaultSettings()
        st.verbose = False
        st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
        st.max_iter = 400
        sol = clarabel.DefaultSolver(P, qv, A, bb, cones, st).solve()
        x = np.array(sol.x)
        g1 = B1 @ x
        return float(x[ix_t]) if len(x) else float('nan'), str(sol.status), g1, (x[ix_g2:ix_g2 + 9] if G2fixed is None else hvec(G2fixed))


def main():
    out = sys.argv[1]
    part = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    nparts = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    Mo = Model()
    R = np.load(os.path.join(HERE, 'closed_reps_600.npz'))
    Es, sizes = R['E'], R['sizes']
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(json.loads(l)['k'])
    f = open(out, 'a')
    t0 = time.time()
    for k in range(len(Es)):
        if k % nparts != part or k in done:
            continue
        E = Es[k]
        gl = np.nonzero(E)[0]
        span = [Mo.lines[g] for g in gl if g < Mo.nl] + [v for g in gl if g >= Mo.nl for v in perp_basis(Mo.distinct[g - Mo.nl]).T]
        rk = int(np.linalg.matrix_rank(np.array(span), tol=1e-8)) if span else 0
        rec = {'k': int(k), 'size': int(sizes[k]), 'nlines': int(sum(1 for g in gl if g < Mo.nl)),
               'nplanes': int(sum(1 for g in gl if g >= Mo.nl)), 'rank': rk}
        d, st, g1, g2 = Mo.dist(E)
        rec['dist'] = d
        rec['status'] = st
        rec['G1diag'] = [float(z) for z in g1[:3]]
        f.write(json.dumps(rec) + '\n'); f.flush()
        if k % 250 == 0:
            print(k, rec['size'], rk, d, st, '%.0fs' % (time.time() - t0), flush=True)
    print('done %.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
