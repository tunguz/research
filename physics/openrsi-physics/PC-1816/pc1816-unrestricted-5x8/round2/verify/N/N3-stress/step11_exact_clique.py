"""EXACT lower bound at G = I: the words of weight 1 in the final dual are pairwise
NOT co-excludable at I.  For each pair (w, w'), E = generators hitting both
(exact masks); certificate H (Hermitian, entries in Q(w)) with tr H < 0,
v^dag H v >= 0 for every special line v in E and B^dag H B >= 0 for an exact
basis B of a-perp of every common ray a: then I is not in cone(E).  A clique of
k pairwise non-co-excludable words forces >= k Bob settings (fractional cover
>= k).  With W = {I/3} exact (step3, step8, step10), no game with fewer than k
Bob settings exists for this Alice configuration at ANY state."""
import os, sys, json, time, itertools
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np, cvxpy as cp
import warnings; warnings.filterwarnings('ignore')
import n3lib as L
om = np.exp(2j*np.pi/3)
Z = (Fr(0), Fr(0))
def qmul(x, y): a, b = x; c, d = y; return (a*c - b*d, a*d + b*c - b*d)
def qconj(x): a, b = x; return (a - b, -b)
def qadd(x, y): return (x[0]+y[0], x[1]+y[1])
def qnorm(x): return qmul(x, qconj(x))[0]
def ratq(z, den):
    q = z.imag / om.imag; p = z.real - q*om.real
    return (Fr(round(p*den), den), Fr(round(q*den), den))
ex = lambda t: (Fr(t[0]), Fr(t[1]))
def perp_basis(a):
    cands = []
    for k in range(3):
        e = [(0,0)]*3; e[k] = (1,0)
        c = L.ecross_conj(a, e)
        if not L.eiszero(c): cands.append(c)
    b1 = cands[0]; b2 = next(c for c in cands[1:] if not L.eparallel(b1, c))
    return [[ex(t) for t in b1], [ex(t) for t in b2]]
def herm_form(H, u, v):
    s = Z
    for i in range(3):
        for j in range(3):
            s = qadd(s, qmul(qmul(qconj(u[i]), H[i][j]), v[j]))
    return s
def fl(v): return np.array([float(t[0]) + float(t[1])*om for t in v])

if __name__ == '__main__':
    t0 = time.time()
    af, ae = L.config_exact(); gen = L.Gen(ae)
    d = json.load(open(os.path.join(ROOT, 'round2/anystate/results/unresolved_cg2.json')))
    mu = np.array(d['final_mu'])
    clique = [int(i) for i in range(gen.nw) if mu[i] > 1 - 1e-6]
    pb = [perp_basis(r) for r in gen.distinct]
    lines_ex = [[ex(t) for t in l] for l in gen.lines_e]
    results, nok = [], 0
    for w1, w2 in itertools.combinations(clique, 2):
        E = gen.elig(w1) & gen.elig(w2)
        idx = [g for g in range(len(gen.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < gen.nl]; Ps = [g - gen.nl for g in idx if g >= gen.nl]
        rec = {'pair': [w1, w2], 'n_lines': len(Ls), 'n_planes': len(Ps)}
        if not idx:
            rec['ok'] = True; rec['reason'] = 'no generator hits both words'
            results.append(rec); nok += 1; continue
        H = cp.Variable((3,3), hermitian=True); dl = cp.Variable()
        cons = [cp.real(cp.trace(H)) == -1, cp.norm(cp.hstack([cp.real(cp.vec(H, order='F')), cp.imag(cp.vec(H, order='F'))]), 2) <= 20]
        for g in Ls:
            v = fl(gen.lines_e[g]); v = v/np.linalg.norm(v)
            cons.append(cp.real(v.conj() @ H @ v) >= dl)
        for p in Ps:
            B = np.array([fl(pb[p][0]), fl(pb[p][1])]).T
            Q, _ = np.linalg.qr(B)
            cons.append(Q.conj().T @ H @ Q - dl*np.eye(2) >> 0)
        pr = cp.Problem(cp.Maximize(dl), cons); pr.solve(solver=cp.CLARABEL)
        rec['delta'] = float(dl.value) if dl.value is not None else None
        Hf = H.value
        ok = False
        for den in (100, 1000, 10000, 100000):
            Hq = [[None]*3 for _ in range(3)]
            for i in range(3):
                Hq[i][i] = (Fr(round(Hf[i, i].real*den), den), Fr(0))
                for j in range(i+1, 3):
                    Hq[i][j] = ratq(Hf[i, j], den); Hq[j][i] = qconj(Hq[i][j])
            tr = Hq[0][0][0] + Hq[1][1][0] + Hq[2][2][0]
            if tr >= 0: continue
            good = True
            for g in Ls:
                val = herm_form(Hq, lines_ex[g], lines_ex[g])
                assert val[1] == 0
                if val[0] < 0: good = False; break
            if good:
                for p in Ps:
                    b1, b2 = pb[p]
                    c11 = herm_form(Hq, b1, b1)[0]; c22 = herm_form(Hq, b2, b2)[0]; c12 = herm_form(Hq, b1, b2)
                    if c11 < 0 or c22 < 0 or c11*c22 - qnorm(c12) < 0: good = False; break
            if good:
                ok = True
                rec['den'] = den; rec['trace'] = str(tr)
                rec['H'] = [[[str(z[0]), str(z[1])] for z in row] for row in Hq]
                break
        rec['ok'] = ok; nok += ok
        results.append(rec)
    out = {'clique_words': clique, 'clique_size': len(clique), 'n_pairs': len(results), 'n_pairs_certified': nok,
           'all_certified': nok == len(results), 'min_delta': min((r['delta'] for r in results if r.get('delta') is not None), default=None),
           'pairs': results, 'time': round(time.time() - t0, 1),
           'label': 'exact (separating Hermitian matrices over Q(w), checked in rational arithmetic)'}
    json.dump(out, open(os.path.join(HERE, 'step11_exact_clique.json'), 'w'), indent=1)
    print(json.dumps({k: out[k] for k in ('clique_words', 'clique_size', 'n_pairs', 'n_pairs_certified', 'all_certified', 'min_delta', 'time')}))
