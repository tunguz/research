"""Independent geometry + cone-membership oracle for the seven-basis Fourier
configuration (standard basis + diag(1,1,zeta^b) F, b = 0..5), written for the
adversarial verification of claim F2-4.  Does not import the track's code.

Rays are built from the definition: setting 0 = standard basis e_o;
setting 1+b, outcome o: (1, w^o, w^(2o) zeta^b)/sqrt3, w = e^{2 pi i/3},
zeta = e^{i pi/3}.  They are checked against the round-one cfg file so that
word indices agree with the track's (words = itertools.product(range(3), repeat=7)).

Cone C(T) = cone{v v^+ : v special line hitting every word of T}
          + sum{PSD(a^perp) : a a ray common to every word of T}
Special lines = conj(a x b) for all pairs of distinct rays (any settings).
dist(G, C(T)) is computed with CVXPY (complex Hermitian PSD blocks); a
separating functional H = X* - G is then checked in numpy:
   delta = max(0, -min_v v^+ H v, -min_a lambda_min(U_a^+ H U_a));
   certified margin = -Tr(H G) - delta  (> 0 proves G not in C(T), since
   H + delta I is nonnegative on every generator and Tr G = 1).
Numerical (floating point), but the margin test is robust to solver tolerance.
"""
import itertools
import json
import os

import numpy as np
import cvxpy as cp

ROOT5 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CFG = os.path.join(ROOT5, 'attack', 'povm', 'families', 'data', 'cfg_queue1.json')
NAME = 'mubF6_s6:000|001|002|003|004|005'
w3 = np.exp(2j * np.pi / 3)
zeta = np.exp(1j * np.pi / 3)


def build_rays():
    R = [[np.eye(3, dtype=complex)[o] for o in range(3)]]
    for b in range(6):
        B = []
        for o in range(3):
            B.append(np.array([1, w3 ** o, w3 ** (2 * o) * zeta ** b], dtype=complex) / np.sqrt(3))
        R.append(B)
    return R


def check_against_cfg(R):
    cfgs = {c['name']: c for c in json.load(open(CFG))}
    spec = cfgs[NAME]['alice']
    for x, B in enumerate(spec):
        for o, v in enumerate(B):
            u = np.array([complex(*z) for z in v])
            ov = abs(np.vdot(u, R[x][o])) / (np.linalg.norm(u) * np.linalg.norm(R[x][o]))
            assert abs(ov - 1) < 1e-9, (x, o, ov)
    return True


class Geo:
    def __init__(self):
        self.R = build_rays()
        check_against_cfg(self.R)
        self.m = 7
        self.rays = [self.R[x][o] for x in range(7) for o in range(3)]
        self.slot = [(x, o) for x in range(7) for o in range(3)]
        # orthonormality within bases
        for B in self.R:
            M = np.array(B)
            assert np.allclose(M @ M.conj().T, np.eye(3), atol=1e-12)
        lines = []
        for i, j in itertools.combinations(range(21), 2):
            v = np.conj(np.cross(self.rays[i], self.rays[j]))
            n = np.linalg.norm(v)
            assert n > 1e-9
            v = v / n
            if not any(abs(np.vdot(u, v)) > 1 - 1e-9 for u in lines):
                lines.append(v)
        self.lines = lines
        # incidence: line v is orthogonal to ray (x, o)
        self.inc = [set((x, o) for x in range(7) for o in range(3) if abs(np.vdot(self.R[x][o], v)) < 1e-9)
                    for v in lines]
        self.words = list(itertools.product(range(3), repeat=7))
        self.planes = {}
        for x in range(7):
            for o in range(3):
                a = self.R[x][o]
                _, _, vh = np.linalg.svd(a.conj()[None, :])
                U = np.array([vh[1].conj(), vh[2].conj()]).T     # columns orthogonal to a
                assert np.allclose(a.conj() @ U, 0, atol=1e-12)
                self.planes[(x, o)] = U

    def line_hits(self, li, word):
        return any((x, word[x]) in self.inc[li] for x in range(7))

    def gens(self, wordidx_list):
        ws = [self.words[i] for i in wordidx_list]
        L = [li for li in range(len(self.lines)) if all(self.line_hits(li, w) for w in ws)]
        P = [(x, ws[0][x]) for x in range(7) if all(w[x] == ws[0][x] for w in ws)]
        return L, P

    def dist(self, wordidx_list, G, solver='CLARABEL'):
        """returns dict(d, margin, delta, status)."""
        L, P = self.gens(wordidx_list)
        G = np.asarray(G, dtype=complex)
        if not L and not P:
            # cone = {0}: H = -G works (H = 0 on generators vacuously); margin = Tr(G G)
            return {'d': float(np.linalg.norm(G)), 'margin': float(np.real(np.trace(G @ G))), 'delta': 0.0,
                    'status': 'empty', 'nL': 0, 'nP': 0}
        expr = 0
        c = None
        if L:
            c = cp.Variable(len(L), nonneg=True)
            Lm = [np.outer(self.lines[li], self.lines[li].conj()) for li in L]
            expr = expr + sum(c[q] * Lm[q] for q in range(len(L)))
        Ys = []
        for p in P:
            Y = cp.Variable((2, 2), hermitian=True)
            Ys.append(Y)
            U = self.planes[p]
            expr = expr + U @ Y @ U.conj().T
        obj = cp.Minimize(cp.norm(G - expr, 'fro'))
        prob = cp.Problem(obj, [Y >> 0 for Y in Ys])
        try:
            prob.solve(solver=solver)
        except Exception as e:  # pragma: no cover
            return {'d': np.nan, 'margin': np.nan, 'delta': np.nan, 'status': 'error ' + repr(e)[:80],
                    'nL': len(L), 'nP': len(P)}
        X = np.zeros((3, 3), dtype=complex)
        if L:
            cv = np.maximum(c.value, 0)
            for q, li in enumerate(L):
                X += cv[q] * np.outer(self.lines[li], self.lines[li].conj())
        for Y, p in zip(Ys, P):
            Yv = Y.value
            Yv = (Yv + Yv.conj().T) / 2
            ev, evec = np.linalg.eigh(Yv)
            Yv = (evec * np.maximum(ev, 0)) @ evec.conj().T
            U = self.planes[p]
            X += U @ Yv @ U.conj().T
        H = X - G
        d = float(np.linalg.norm(H))
        viol = 0.0
        for li in L:
            v = self.lines[li]
            viol = max(viol, -float(np.real(v.conj() @ H @ v)))
        for p in P:
            U = self.planes[p]
            viol = max(viol, -float(np.linalg.eigvalsh(U.conj().T @ H @ U)[0]))
        trHG = float(np.real(np.trace(H @ G)))
        margin = -trHG - viol * float(np.real(np.trace(G)))
        return {'d': d, 'margin': margin, 'delta': viol, 'status': prob.status, 'nL': len(L), 'nP': len(P)}


def hmat(x):
    x = np.asarray(x, dtype=float)
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0], M[1, 1], M[2, 2] = x[0], x[1], x[2]
    M[0, 1] = x[3] + 1j * x[4]
    M[0, 2] = x[5] + 1j * x[6]
    M[1, 2] = x[7] + 1j * x[8]
    M[1, 0], M[2, 0], M[2, 1] = np.conj(M[0, 1]), np.conj(M[0, 2]), np.conj(M[1, 2])
    return M


if __name__ == '__main__':
    import time
    g = Geo()
    print('rays', len(g.rays), 'lines', len(g.lines), 'words', len(g.words))
    from collections import Counter
    print('incidence hist', Counter(len(s) for s in g.inc))
    G = np.eye(3) / 3
    t = time.time()
    print('single word 0 at I/3', g.dist([0], G))
    print('pair 0,1 at I/3', g.dist([0, 1], G))
    print('time', time.time() - t)
