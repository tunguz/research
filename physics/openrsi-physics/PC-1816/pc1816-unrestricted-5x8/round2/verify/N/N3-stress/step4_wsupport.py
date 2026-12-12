"""Independent W support functions for the orbit (CVXPY, own formulation:
K(w) = {sum_x M_x : M_x >= 0 (3x3 Hermitian), M_x a_x = 0}, no plane bases).
W(S) = {G >= 0, tr G = 1, G in K(w) for w in S} contains W for any word subset S,
so small supports on W(S) bound W.  16 directions +-lambda_k (Gell-Mann).
NUMERICAL.  Usage: step4_wsupport.py subset(gen18|supp111|all) solver(CLARABEL|SCS)"""
import os, sys, json, time
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np
import cvxpy as cp
import n3lib as L

def gellmann():
    Ls = []
    for i in range(3):
        for j in range(i+1, 3):
            M = np.zeros((3,3), complex); M[i,j] = M[j,i] = 1; Ls.append(M)
            M = np.zeros((3,3), complex); M[i,j] = -1j; M[j,i] = 1j; Ls.append(M)
    Ls.append(np.diag([1,-1,0]).astype(complex)); Ls.append(np.diag([1,1,-2]).astype(complex)/np.sqrt(3))
    return Ls

if __name__ == '__main__':
    which, solver = sys.argv[1], sys.argv[2]
    t0 = time.time()
    af, ae = L.config_exact()
    gen = L.Gen(ae)
    d = json.load(open(os.path.join(ROOT, 'round2/anystate/results/unresolved_cg2.json')))
    mu = np.array(d['final_mu'])
    gen18 = [9, 26, 37, 77, 110, 218, 255, 330, 351, 373, 401, 471, 511, 619, 654, 685, 710, 715]
    if which == 'gen18': S = gen18
    elif which == 'supp111': S = [int(i) for i in range(gen.nw) if mu[i] > 1e-9]
    else: S = list(range(gen.nw))
    rays = [[np.array([L.ecomplex(t) for t in r]) for r in B] for B in ae]
    G = cp.Variable((3,3), hermitian=True)
    cons = [G >> 0, cp.real(cp.trace(G)) == 1]
    for w in S:
        acc = 0
        for x, o in enumerate(gen.words[w]):
            a = rays[x][o]
            M = cp.Variable((3,3), hermitian=True)
            cons += [M >> 0, M @ a == 0]
            acc = acc + M
        cons.append(acc == G)
    c = cp.Parameter(9)
    gv = cp.hstack([cp.real(G[0,0]), cp.real(G[1,1]), cp.real(G[2,2]), cp.real(G[0,1]), cp.imag(G[0,1]),
                    cp.real(G[0,2]), cp.imag(G[0,2]), cp.real(G[1,2]), cp.imag(G[1,2])])
    prob = cp.Problem(cp.Maximize(c @ gv), cons)
    out = {'subset': which, 'n_words': len(S), 'solver': solver, 'supports': [], 'status': []}
    lmin_vals = []
    for k, Lk in enumerate(gellmann()):
        for sgn in (1, -1):
            D = sgn * Lk
            # tr(D G) = sum_ij D_ji G_ij -> coefficients on the 9 real coords
            cv = np.array([D[0,0].real, D[1,1].real, D[2,2].real,
                           2*D[1,0].real, -2*D[1,0].imag, 2*D[2,0].real, -2*D[2,0].imag, 2*D[2,1].real, -2*D[2,1].imag])
            c.value = cv
            try:
                if solver == 'SCS':
                    prob.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
                else:
                    prob.solve(solver=cp.CLARABEL)
                val = float(prob.value) if prob.value is not None else None
                Gv = G.value
                chk = float(np.real(np.trace(D @ Gv))) if Gv is not None else None
            except Exception as e:
                val, chk = None, repr(e)
            out['supports'].append(val); out['status'].append(prob.status)
            out.setdefault('check_trDG', []).append(chk)
            print(k, sgn, prob.status, val, round(time.time()-t0, 1), flush=True)
    sv = [abs(v) for v in out['supports'] if isinstance(v, float)]
    out['max_abs_support'] = max(sv) if sv else None
    out['time'] = round(time.time()-t0, 1)
    json.dump(out, open(os.path.join(HERE, 'step4_wsupport_%s_%s.json' % (which, solver)), 'w'), indent=1)
    print(json.dumps({k: out[k] for k in ('subset','n_words','solver','max_abs_support','time')}))
