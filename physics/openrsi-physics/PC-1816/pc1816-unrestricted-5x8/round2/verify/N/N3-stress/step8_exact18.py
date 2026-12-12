"""EXACT check that the 18 words not excludable by special lines alone are still
excludable at G = I: numerical decomposition I = sum_x U_x Y_x U_x^dag (Y_x >= 0,
found rank one), vectors rationalised in Q(w), then the identity
I = sum_k c_k v_k v_k^dag / |v_k|^2 with c_k >= 0 rational, v_k exact in Q(w)^3,
v_k orthogonal (exactly) to the ray a_{x_k} of the word, verified in exact
rational arithmetic.  Writes step8_exact18.json (certificates included)."""
import os, sys, json, time
from fractions import Fraction as Fr
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, cvxpy as cp
import warnings; warnings.filterwarnings('ignore')
import n3lib as L

om = np.exp(2j*np.pi/3)
def qmul(x, y):   # Q(w) elements as (p, q) Fractions
    a, b = x; c, d = y
    return (a*c - b*d, a*d + b*c - b*d)
def qconj(x): a, b = x; return (a - b, -b)
def qadd(x, y): return (x[0]+y[0], x[1]+y[1])
def ratq(z, den=200):
    q = z.imag / om.imag; p = z.real - q*om.real
    return (Fr(p).limit_denominator(den), Fr(q).limit_denominator(den))
def tofloat(x): return float(x[0]) + float(x[1])*om

af, ae = L.config_exact(); gen = L.Gen(ae)
rays = [[np.array([L.ecomplex(t) for t in r]) for r in B] for B in ae]
def ubasis(a):
    an = a/np.linalg.norm(a); _, _, vh = np.linalg.svd(an.conj()[None, :]); return np.array([vh[1].conj(), vh[2].conj()]).T
gen18 = [9, 26, 37, 77, 110, 218, 255, 330, 351, 373, 401, 471, 511, 619, 654, 685, 710, 715]
out = {'words': {}, 'label': 'exact (identity checked in rational arithmetic over Q(w))'}
nok = 0
for w in gen18:
    word = gen.words[w]
    Ae = [ae[x][o] for x, o in enumerate(word)]
    Us = [ubasis(rays[x][o]) for x, o in enumerate(word)]
    Ys = [cp.Variable((2,2), hermitian=True) for _ in range(6)]
    cons = [sum(U @ Y @ U.conj().T for U, Y in zip(Us, Ys)) == np.eye(3)] + [Y >> 0 for Y in Ys]
    cp.Problem(cp.Minimize(0), cons).solve(solver=cp.CLARABEL)
    terms = []
    ok = True
    for x, (U, Y) in enumerate(zip(Us, Ys)):
        ev, V = np.linalg.eigh(Y.value)
        if ev[-1] < 1e-5: continue
        if ev[0] > 1e-5: ok = False; break          # rank two: not handled
        v = U @ V[:, -1]; k = int(np.argmax(np.abs(v))); wt = ev[-1]
        v = v / v[k]
        vq = [ratq(z) for z in v]
        # exact orthogonality to a_x:  sum conj(a_i) v_i = 0
        a = [(Fr(t[0]), Fr(t[1])) for t in Ae[x]]
        ip = (Fr(0), Fr(0))
        for ai, vi in zip(a, vq): ip = qadd(ip, qmul(qconj(ai), vi))
        if ip != (Fr(0), Fr(0)): ok = False; break
        terms.append((x, vq, Fr(wt).limit_denominator(200)))
    rec = {'word': list(word), 'ok': False}
    if ok:
        # exact identity sum c_k v v^dag/|v|^2 = I
        M = [[(Fr(0), Fr(0)) for _ in range(3)] for _ in range(3)]
        for x, vq, c in terms:
            n2 = Fr(0)
            for vi in vq: n2 += qmul(vi, qconj(vi))[0]
            for i in range(3):
                for j in range(3):
                    z = qmul(vq[i], qconj(vq[j]))
                    M[i][j] = qadd(M[i][j], (c*z[0]/n2, c*z[1]/n2))
        ident = all(M[i][j] == ((Fr(1) if i == j else Fr(0)), Fr(0)) for i in range(3) for j in range(3))
        rec['ok'] = ident and all(c >= 0 for _, _, c in terms)
        rec['terms'] = [{'setting': x, 'v': [[str(t[0]), str(t[1])] for t in vq], 'c': str(c)} for x, vq, c in terms]
        # incidence of each v with all 18 rays (exact)
        inc = []
        for x, vq, c in terms:
            hits = []
            for xx in range(6):
                for oo in range(3):
                    a = [(Fr(t[0]), Fr(t[1])) for t in ae[xx][oo]]
                    ip = (Fr(0), Fr(0))
                    for ai, vi in zip(a, vq): ip = qadd(ip, qmul(qconj(ai), vi))
                    if ip == (Fr(0), Fr(0)): hits.append([xx, oo])
            inc.append(hits)
        rec['incidences'] = inc
    nok += rec['ok']
    out['words'][str(w)] = rec
    print(w, word, rec['ok'], [len(t) for t in rec.get('incidences', [])], flush=True)
out['n_ok'] = nok
json.dump(out, open(os.path.join(HERE, 'step8_exact18.json'), 'w'), indent=1)
print('exact ok', nok, 'of', len(gen18))
