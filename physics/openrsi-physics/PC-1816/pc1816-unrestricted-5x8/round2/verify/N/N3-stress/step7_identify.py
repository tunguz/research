import os, sys, json, time
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, cvxpy as cp
import n3lib as L
af, ae = L.config_exact(); gen = L.Gen(ae)
rays = [[np.array([L.ecomplex(t) for t in r]) for r in B] for B in ae]
def ubasis(a):
    an = a/np.linalg.norm(a); _, _, vh = np.linalg.svd(an.conj()[None, :]); return np.array([vh[1].conj(), vh[2].conj()]).T
w = 9
word = gen.words[w]
A = [rays[x][o] for x, o in enumerate(word)]
Us = [ubasis(a) for a in A]
Ys = [cp.Variable((2,2), hermitian=True) for _ in range(6)]
# minimise sum of traces of Y weighted randomly to land on a vertex-like point; feasibility I = sum
cons = [sum(U @ Y @ U.conj().T for U, Y in zip(Us, Ys)) == np.eye(3)] + [Y >> 0 for Y in Ys]
pr = cp.Problem(cp.Minimize(0), cons); pr.solve(solver=cp.CLARABEL)
om = np.exp(2j*np.pi/3)
for x, (U, Y) in enumerate(zip(Us, Ys)):
    ev, V = np.linalg.eigh(Y.value)
    if ev[-1] < 1e-6: print('x', x, 'zero'); continue
    v = U @ V[:, -1]
    k = np.argmax(np.abs(v)); v = v / v[k] 
    # orthogonality pattern with all 18 rays
    inc = [(xx, oo) for xx in range(6) for oo in range(3) if abs(np.vdot(rays[xx][oo], v)) < 1e-6]
    print('x', x, 'weight', round(ev[-1]*np.linalg.norm(U @ V[:, -1])**2, 6), 'v', np.round(v, 5), 'incid', inc)
    # try express entries in Q(omega): v_j = p + q*omega
    for z in v:
        q = z.imag / om.imag; p = z.real - q*om.real
        print('    (p,q)=', round(p, 6), round(q, 6))
