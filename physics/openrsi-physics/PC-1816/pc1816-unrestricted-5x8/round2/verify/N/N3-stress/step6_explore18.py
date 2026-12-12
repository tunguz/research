import os, sys, json, time
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, cvxpy as cp
import n3lib as L
af, ae = L.config_exact(); gen = L.Gen(ae)
rays = [[np.array([L.ecomplex(t) for t in r]) for r in B] for B in ae]
gen18 = [9, 26, 37, 77, 110, 218, 255, 330, 351, 373, 401, 471, 511, 619, 654, 685, 710, 715]
def ubasis(a):
    an = a/np.linalg.norm(a); _, _, vh = np.linalg.svd(an.conj()[None, :]); return np.array([vh[1].conj(), vh[2].conj()]).T
for w in gen18[:4]:
    word = gen.words[w]
    A = [rays[x][o] for x, o in enumerate(word)]
    Us = [ubasis(a) for a in A]
    Ys = [cp.Variable((2,2), hermitian=True) for _ in range(6)]
    t = cp.Variable()
    cons = [sum(U @ Y @ U.conj().T for U, Y in zip(Us, Ys)) == np.eye(3)] + [Y - t*np.eye(2) >> 0 for Y in Ys]
    pr = cp.Problem(cp.Maximize(t), cons); pr.solve(solver=cp.CLARABEL)
    print('word', w, word, 'max margin t', pr.status, t.value)
    for x, Y in enumerate(Ys):
        print('  x', x, 'eig Y', np.round(np.linalg.eigvalsh(Y.value), 7))
    H = cp.Variable((3,3), hermitian=True)
    cons = [cp.norm(cp.hstack([cp.real(cp.vec(H)), cp.imag(cp.vec(H))]), 2) <= 1] + [U.conj().T @ H @ U >> 0 for U in Us]
    pr = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons); pr.solve(solver=cp.CLARABEL)
    Hv = H.value
    print('  min tr H', pr.status, pr.value, 'eig H', np.round(np.linalg.eigvalsh(Hv), 6))
    print('  H/max', np.round(Hv / np.abs(Hv).max(), 5).tolist())
    print('  compressions eig', [np.round(np.linalg.eigvalsh(U.conj().T @ Hv @ U), 6).tolist() for U in Us])
