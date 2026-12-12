"""W-emptiness of the 4- and 3-basis sub-configurations of the real analogue
(independent code).  W = {G > 0 : every word w has G in K_w = sum_x PSD(a_{x,w_x}^perp)}.
Real G suffice (real configuration: Re G in W if G in W).
Exact certificate: rational symmetric Z_w with Z_w|a^perp PSD for every ray a
of w, and Y = -sum_w Z_w positive definite  =>  W empty (even W cap PSD = {0}).
Also reports, at G = I, how many words are not excludable."""
import itertools, json, sys
from fractions import Fraction as Fr
import numpy as np
import cvxpy as cp
import c5lib as L

def onb(a):
    u, v = L.plane_basis(a)
    Q, _ = np.linalg.qr(np.array([u, v], float).T)
    return Q

def word_rays(bases, w):
    return [bases[x][w[x]] for x in range(len(bases))]

def excludable_at_I(bases, w):
    Qs = [cp.Variable((2, 2), PSD=True) for _ in bases]
    S = 0
    for Q, a in zip(Qs, word_rays(bases, w)):
        V = onb(a); S = S + V @ Q @ V.T
    pr = cp.Problem(cp.Minimize(0), [S == np.eye(3)])
    pr.solve(solver=cp.CLARABEL)
    return pr.status == 'optimal'

def cert(bases):
    m = len(bases)
    words = list(itertools.product(range(3), repeat=m))
    Z = [cp.Variable((3, 3), symmetric=True) for _ in words]
    d = cp.Variable()
    cons = []
    for Zw, w in zip(Z, words):
        cons.append(cp.abs(Zw) <= 1)
        for a in word_rays(bases, w):
            V = onb(a); M = V.T @ Zw @ V
            cons.append((M + M.T) / 2 - d * np.eye(2) >> 0)
    S = sum(Z)
    cons.append(-(S + S.T) / 2 - d * np.eye(3) >> 0)
    pr = cp.Problem(cp.Maximize(d), cons)
    pr.solve(solver=cp.CLARABEL)
    out = {'status': pr.status, 'delta': float(d.value) if d.value is not None else None}
    if d.value is None or d.value <= 1e-7:
        out['exact'] = False
        return out
    for den in (10**4, 10**6, 10**8):
        Zq = []
        for Zw in Z:
            M = [[Fr(round(Zw.value[i][j] * den), den) for j in range(3)] for i in range(3)]
            for i in range(3):
                for j in range(i):
                    M[i][j] = M[j][i]
            Zq.append(M)
        ok = True
        for M, w in zip(Zq, words):
            for a in word_rays(bases, w):
                u, v = L.plane_basis(a)
                qf = lambda p, q: sum(p[i] * M[i][j] * q[j] for i in range(3) for j in range(3))
                A, B, C = qf(u, u), qf(u, v), qf(v, v)
                if A < 0 or C < 0 or A * C - B * B < 0:
                    ok = False; break
            if not ok:
                break
        Y = [[-sum(M[i][j] for M in Zq) for j in range(3)] for i in range(3)]
        m1 = Y[0][0]; m2 = Y[0][0] * Y[1][1] - Y[0][1] ** 2
        m3 = (Y[0][0] * (Y[1][1] * Y[2][2] - Y[1][2] ** 2) - Y[0][1] * (Y[1][0] * Y[2][2] - Y[1][2] * Y[2][0])
              + Y[0][2] * (Y[1][0] * Y[2][1] - Y[1][1] * Y[2][0]))
        pd = m1 > 0 and m2 > 0 and m3 > 0
        if ok and pd:
            out['exact'] = True
            out['den'] = den
            out['nonzero_Z'] = sum(1 for M in Zq if any(M[i][j] != 0 for i in range(3) for j in range(3)))
            out['Y'] = [[str(e) for e in r] for r in Y]
            return out
    out['exact'] = False
    return out

if __name__ == '__main__':
    full = L.real_analogue()
    names = ['std', 'c(1,-1,-1)', 'c(1,-1,1)', 'c(1,1,-1)', 'c(1,1,1)']
    res = []
    for k in (4, 3):
        for sub in itertools.combinations(range(5), k):
            bases = [full[i] for i in sub]
            words = list(itertools.product(range(3), repeat=k))
            nonexc = sum(1 for w in words if not excludable_at_I(bases, w))
            c = cert(bases)
            r = {'subset': [names[i] for i in sub], 'nonexcludable_words_at_I': nonexc, **c}
            res.append(r)
            print({kk: vv for kk, vv in r.items() if kk != 'Y'}, flush=True)
            json.dump(res, open('wempty_results.json', 'w'), indent=1)
