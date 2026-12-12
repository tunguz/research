"""EXACT proof that W is contained in {I/3} for the orbit [10,11,12,14,16,19]
(with step3 + step8, W = {I/3} exactly).  For each of the 18 plane-requiring
words w: H_w Hermitian with entries in Q(w), tr H_w = 0, and B_x^dag H_w B_x >= 0
(exactly: diagonal >= 0 and det >= 0) for an exact Z[w] basis B_x of a_x-perp of
each of the six rays of w, so tr(H_w G) >= 0 on K(w), hence on W.  Then exact
c_w > 0 with sum c_w H_w = 0 and rank{H_w} = 8: so tr(H_w G) = 0 for all w,
G is orthogonal to all traceless Hermitian matrices, G = I/3.
Standard-library exact arithmetic for all checks (numpy only to find candidates)."""
import os, sys, json, itertools
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np
import n3lib as L
om = np.exp(2j*np.pi/3)
Z = (Fr(0), Fr(0))
def qmul(x, y): a, b = x; c, d = y; return (a*c - b*d, a*d + b*c - b*d)
def qconj(x): a, b = x; return (a - b, -b)
def qadd(x, y): return (x[0]+y[0], x[1]+y[1])
def qnorm(x): return qmul(x, qconj(x))[0]
def ratq(z, den):
    q = z.imag / om.imag; p = z.real - q*om.real
    return (Fr(p).limit_denominator(den), Fr(q).limit_denominator(den))

af, ae = L.config_exact(); gen = L.Gen(ae)
faces = json.load(open(os.path.join(HERE, 'step9_faces.json')))
ex = lambda t: (Fr(t[0]), Fr(t[1]))
def perp_basis(a):
    """exact Z[w] basis of a-perp: conj(a x e_k) for two independent k"""
    cands = []
    for k in range(3):
        e = [(0,0)]*3; e[k] = (1,0)
        c = L.ecross_conj(a, e)
        if not L.eiszero(c): cands.append(c)
    b1 = cands[0]
    b2 = next(c for c in cands[1:] if not L.eparallel(b1, c))
    return [[ex(t) for t in b1], [ex(t) for t in b2]]
def herm_form(H, u, v):   # u^dag H v
    s = Z
    for i in range(3):
        for j in range(3):
            s = qadd(s, qmul(qmul(qconj(u[i]), H[i][j]), v[j]))
    return s
Hs, report = {}, {}
for ws, info in faces.items():
    w = int(ws); word = gen.words[w]
    Hf = np.array([[c[0] + 1j*c[1] for c in row] for row in info['H']])
    kk = int(np.argmax(np.abs(np.diag(Hf)))); Hf = Hf / abs(Hf[kk, kk].real)   # positive real rescaling keeps the cone
    found = None
    for den in (6, 12, 24, 36, 48, 72, 96, 144, 288, 576, 1000):
        # rationalise in Q(w)
        H = [[ratq(Hf[i, j], den) for j in range(3)] for i in range(3)]
        # Hermitian + trace 0
        herm = all(H[i][j] == qconj(H[j][i]) for i in range(3) for j in range(3))
        tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
        if not herm or tr != 0 or any(H[i][i][1] != 0 for i in range(3)): continue
        ok = True
        comps = []
        for x, o in enumerate(word):
            b1, b2 = perp_basis(ae[x][o])
            c11 = herm_form(H, b1, b1); c22 = herm_form(H, b2, b2); c12 = herm_form(H, b1, b2)
            assert c11[1] == 0 and c22[1] == 0
            det = c11[0]*c22[0] - qnorm(c12)
            comps.append((str(c11[0]), str(c22[0]), str(det)))
            if c11[0] < 0 or c22[0] < 0 or det < 0: ok = False; break
        if ok:
            found = (den, H, comps); break
    if found is None:
        report[ws] = {'ok': False}; print(ws, 'not rationalised'); continue
    den, H, comps = found
    Hs[w] = H
    report[ws] = {'ok': True, 'den': den, 'H': [[[str(z[0]), str(z[1])] for z in row] for row in H], 'compressions': comps}
    print(ws, 'exact H in K(w)* ok, den', den, flush=True)

# coordinates of traceless Hermitian H in Q^8: H00, H11, (p,q) of H01, H02, H12  (H22 = -H00-H11)
def coords(H):
    return [H[0][0][0], H[1][1][0], H[0][1][0], H[0][1][1], H[0][2][0], H[0][2][1], H[1][2][0], H[1][2][1]]
ws_ok = sorted(Hs)
X = [coords(Hs[w]) for w in ws_ok]           # n x 8
n = len(X)
def rank(rows):
    M = [list(r) for r in rows]; rk = 0; ncol = len(M[0])
    for c in range(ncol):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]; M[i] = [a - f*b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
rk = rank(X)
# positive dependency: LP (float) max t s.t. sum c_w X_w = 0, c_w >= t, sum c = 1 ; then exact
from scipy.optimize import linprog
Xf = np.array([[float(v) for v in r] for r in X])
A_eq = np.vstack([Xf.T, np.ones((1, n))]); b_eq = np.r_[np.zeros(8), 1.0]
# variables c (n) and t: maximise t, c_i - t >= 0
c_obj = np.r_[np.zeros(n), -1.0]
A_ub = np.hstack([-np.eye(n), np.ones((n, 1))]); b_ub = np.zeros(n)
lp = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=np.hstack([A_eq, np.zeros((9, 1))]), b_eq=b_eq, bounds=[(0, None)]*n + [(None, None)], method='highs')
cfl = lp.x[:n]; tmax = -lp.fun
# exact positive dependency: rationalise c, then fix by projecting onto the exact null space
# null space of X^T (8 x n) exactly
def nullspace(rows_T):   # rows_T: 8 x n matrix (list of lists), returns basis of {c : rows_T c = 0}
    M = [list(r) for r in rows_T]; ncol = len(M[0]); piv = []; rk = 0
    for c in range(ncol):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        pv = M[rk][c]; M[rk] = [a / pv for a in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f*b for a, b in zip(M[i], M[rk])]
        piv.append(c); rk += 1
    free = [c for c in range(ncol) if c not in piv]
    basis = []
    for fcol in free:
        v = [Fr(0)]*ncol; v[fcol] = Fr(1)
        for i, pc in enumerate(piv): v[pc] = -M[i][fcol]
        basis.append(v)
    return basis, free
XT = [[X[i][k] for i in range(n)] for k in range(8)]
basis, free = nullspace(XT)
# c = sum_f c_f * basis_f, choose c_f = rationalised float c at free coords
cex = [Fr(0)]*n
for b, fcol in zip(basis, free):
    cf = Fr(float(cfl[fcol])).limit_denominator(10**6)
    cex = [a + cf*bb for a, bb in zip(cex, b)]
dep_ok = all(sum(cex[i]*X[i][k] for i in range(n)) == 0 for k in range(8))
pos_ok = all(c > 0 for c in cex)
out = {'n_words_exact_H': len(Hs), 'rank_H': rk, 'lp_min_coeff_float': float(tmax),
       'exact_dependency_ok': dep_ok, 'exact_all_coeffs_positive': pos_ok,
       'coeffs': {str(w): str(c) for w, c in zip(ws_ok, cex)},
       'W_subset_I3_exact': bool(len(Hs) == 18 and rk == 8 and dep_ok and pos_ok),
       'per_word': report,
       'label': 'exact (rational arithmetic over Q(w)); candidates found numerically'}
json.dump(out, open(os.path.join(HERE, 'step10_exact_W.json'), 'w'), indent=1)
print(json.dumps({k: out[k] for k in ('n_words_exact_H','rank_H','lp_min_coeff_float','exact_dependency_ok','exact_all_coeffs_positive','W_subset_I3_exact')}))
