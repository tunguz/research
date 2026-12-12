"""EXACT lower bound on the fractional POVM cover at G = I from (a rescaled
rationalisation of) the track's final dual mu.  Branch and bound over word sets
in exact rational weights; every pruning by infeasibility carries an exact
separating matrix H (entries in Q(w)): tr H < 0, v^dag H v >= 0 for every
special line in E, H PSD on a^perp for every plane in E (exact checks).
Candidates H = X* - I + tau I from the distance SOCP (X* ~ projection of I on
cone(E)), tau = d^2/6.  Sets with d <= 1e-6 are explored (no proof needed).
If the search ends with every explored set of weight <= 1, then
sum(mu') is an exact lower bound.  Certificates saved to step13_certs.json."""
import os, sys, json, time
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np
import n3lib as L
import verify_exact_n3 as VX
om = np.exp(2j*np.pi/3)
DEN = 10**8

class DistX(L.Dist):
    def dx(self, E):
        dv, st, _ = self.d(E)
        return dv
    def proj(self, E):
        # recompute and return X* (as 3x3 complex) -- duplicate of Dist.d internals
        idx = [g for g in range(len(self.gen.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.gen.nl]; Ps = [g - self.gen.nl for g in idx if g >= self.gen.nl]
        self.cache.pop(E, None)
        self._capture = True
        return Ls, Ps

def solve_proj(D, E):
    """distance SOCP returning X* explicitly"""
    import scipy.sparse as sp, clarabel
    gen = D.gen
    idx = [g for g in range(len(gen.masks)) if (E >> g) & 1]
    Ls = [g for g in idx if g < gen.nl]; Ps = [g - gen.nl for g in idx if g >= gen.nl]
    nL, nP = len(Ls), len(Ps); nvar = 1 + nL + 4*nP
    rows, cols, vals, b = [0], [0], [-1.0], [0.0]
    for q, g in enumerate(Ls):
        for i in range(9):
            if D.Lv[g][i] != 0: rows.append(1+i); cols.append(1+q); vals.append(D.Lv[g][i])
    for q, p in enumerate(Ps):
        M = D.Pv[p]
        for i in range(9):
            for j in range(4):
                if M[i, j] != 0: rows.append(1+i); cols.append(1+nL+4*q+j); vals.append(M[i, j])
    b.extend(list(D.gv)); r = 10; cones = [clarabel.SecondOrderConeT(10)]
    if nL:
        for q in range(nL): rows.append(r+q); cols.append(1+q); vals.append(-1.0); b.append(0.0)
        r += nL; cones.append(clarabel.NonnegativeConeT(nL))
    Mq = [[1,1,0,0],[1,-1,0,0],[0,0,2,0],[0,0,0,2]]
    for q in range(nP):
        c0 = 1 + nL + 4*q
        for i in range(4):
            for j in range(4):
                if Mq[i][j]: rows.append(r+i); cols.append(c0+j); vals.append(-float(Mq[i][j]))
            b.append(0.0)
        r += 4; cones.append(clarabel.SecondOrderConeT(4))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)); qv = np.zeros(nvar); qv[0] = 1
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 400
    st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), qv, A, np.array(b), cones, st).solve()
    x = np.array(sol.x)
    X = np.zeros((3, 3), complex)
    for q, g in enumerate(Ls):
        v = gen.lines[g]; X += max(x[1+q], 0) * np.outer(v, v.conj())
    for q, p in enumerate(Ps):
        y = x[1+nL+4*q:1+nL+4*q+4]; U = gen.planes[p]
        Y = np.array([[y[0], y[2]+1j*y[3]], [y[2]-1j*y[3], y[1]]])
        ev, V = np.linalg.eigh(Y); Y = (V*np.maximum(ev, 0)) @ V.conj().T
        X += U @ Y @ U.conj().T
    return X, Ls, Ps

def ratq(z):
    qq = z.imag / om.imag; p = z.real - qq*om.real
    return (Fr(round(p*DEN), DEN), Fr(round(qq*DEN), DEN))

def exact_cert(gen, H, Ls, Ps, pb, lines_ex):
    Hq = [[None]*3 for _ in range(3)]
    for i in range(3):
        Hq[i][i] = (Fr(round(H[i, i].real*DEN), DEN), Fr(0))
        for j in range(i+1, 3):
            Hq[i][j] = ratq(H[i, j]); Hq[j][i] = VX.cj(Hq[i][j])
    if Hq[0][0][0] + Hq[1][1][0] + Hq[2][2][0] >= 0: return None
    for g in Ls:
        if VX.hform(Hq, lines_ex[g], lines_ex[g])[0] < 0: return None
    for p in Ps:
        if not VX.psd_on_perp(Hq, pb[p]): return None
    return Hq

if __name__ == '__main__':
    t0 = time.time()
    af, ae = L.config_exact(); gen = L.Gen(ae)
    D = L.Dist(gen)
    mu = np.array(json.load(open(os.path.join(ROOT, 'round2/anystate/results/unresolved_cg2.json')))['final_mu'])
    scale = Fr(1) - Fr(2, 10**5)
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    muq = {w: Fr(round(mu[w]*10**7), 10**7) * scale for w in words}
    lines_ex = [[(Fr(t[0]), Fr(t[1])) for t in l] for l in gen.lines_e]
    pb = [[(Fr(t[0]), Fr(t[1])) for t in d] for d in gen.distinct]
    elig = {w: gen.elig(w) for w in words}
    certs = {}
    nfail = 0; nodes = 0; maxw = Fr(0); eps = 1e-6
    stack = [(0, Fr(0), (1 << len(gen.masks)) - 1)]
    while stack:
        pos, wT, E = stack.pop(); nodes += 1
        rest = sum((muq[w] for w in words[pos:] if E & elig[w]), Fr(0))
        if wT + rest <= 1: continue
        ch = []
        for qq in range(pos, len(words)):
            w = words[qq]; E2 = E & elig[w]
            if E2 == 0: continue
            wT2 = wT + muq[w]
            dv = D.d(E2)[0]
            if dv > eps:
                if E2 in certs: continue
                X, Ls, Ps = solve_proj(D, E2)
                dd = np.linalg.norm(np.eye(3) - X)
                H = X - np.eye(3) + (dd*dd/6) * np.eye(3)
                Hq = exact_cert(gen, H, Ls, Ps, pb, lines_ex)
                if Hq is None:
                    nfail += 1; ch.append((qq + 1, wT2, E2)); continue   # treat as maybe-feasible (conservative)
                certs[E2] = Hq
                continue
            maxw = max(maxw, wT2)
            ch.append((qq + 1, wT2, E2))
        stack.extend(reversed(ch))
    lb = sum(muq.values(), Fr(0))
    out = {'nodes': nodes, 'n_certs': len(certs), 'n_cert_fail_treated_feasible': nfail,
           'max_weight_explored': str(maxw), 'max_weight_explored_float': float(maxw),
           'exact_lb': str(lb), 'exact_lb_float': float(lb), 'valid': bool(maxw <= 1),
           'time': round(time.time() - t0, 1),
           'label': 'exact if valid (all prunings certified in rational arithmetic; explored sets need no proof)'}
    json.dump({'summary': out, 'mu_scaled': {str(w): str(muq[w]) for w in words},
               'certs': {hex(E): [[[str(z[0]), str(z[1])] for z in row] for row in H] for E, H in certs.items()}},
              open(os.path.join(HERE, 'step13_certs.json'), 'w'))
    json.dump(out, open(os.path.join(HERE, 'step13_exact_lb.json'), 'w'), indent=1)
    print(json.dumps(out))
