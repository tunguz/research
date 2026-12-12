#!/usr/bin/env python3
"""Small numerical sanity check with my own SDP formulation (cvxpy, SCS):
W = {G >= 0, tr G = 1 : for every word w, G = sum_{a in w} B_a X_{w,a} B_a^dag,
X_{w,a} 2x2 PSD}, B_a an orthonormal basis of a^perp (rays = library vectors).
For a few certified configurations the program should be infeasible; for a few
non-certified ones it should be feasible.  Numerical only; the exact claim
rests on indep_check.py."""
import json, os, sys, time, random
import numpy as np, cvxpy as cp
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as ls
import itertools
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
L = {n: (lambda r: (r, ls.bases_of(r)))(ls.library(n)) for n in ('e57', 'u12', 'gauss2', 'real2')}
def perp_basis(a):
    _, _, vh = np.linalg.svd(a.conj()[None, :]); return vh[1:].conj().T
def realify(M):  # complex n x n -> real 2n x 2n
    return np.block([[M.real, -M.imag], [M.imag, M.real]])
def solve(lib, idx):
    rays, bases = L[lib]
    Bs = {}
    G = cp.Variable((6, 6), symmetric=True)  # real representation of 3x3 Hermitian
    cons = [G >> 0, G[:3, :3] == G[3:, 3:], G[:3, 3:] == -G[3:, :3], cp.trace(G[:3, :3]) == 1]
    for w in itertools.product(range(3), repeat=len(idx)):
        tot = 0
        for k, o in enumerate(w):
            ri = bases[idx[k]][o]
            if ri not in Bs:
                Bs[ri] = realify(perp_basis(rays[ri]))
            X = cp.Variable((4, 4), symmetric=True)
            cons += [X >> 0, X[:2, :2] == X[2:, 2:], X[:2, 2:] == -X[2:, :2]]
            tot = tot + Bs[ri] @ X @ Bs[ri].T
        cons.append(tot == G)
    p = cp.Problem(cp.Minimize(0), cons)
    t = time.time()
    try:
        p.solve(solver=cp.SCS, eps=1e-7, max_iters=200000)
    except Exception as e:
        return {'status': 'error ' + str(e)[:80]}
    return {'status': p.status, 'time': time.time() - t}
if __name__ == '__main__':
    certs = json.load(open(os.path.join(ROOT, 'round2/anystate/results/wcerts.json')))['certificates']
    jobs = json.load(open(os.path.join(ROOT, 'round2/anystate/results/jobs.json')))
    ck = set((c['lib'], tuple(c['idx'])) for c in certs)
    unc = [(j['lib'], j['idx']) for j in jobs if (j['lib'], tuple(j['idx'])) not in ck]
    random.seed(7)
    five_c = [(c['lib'], c['idx']) for c in certs if len(c['idx']) == 5]
    picks = [('cert', x) for x in random.sample(five_c, 4)] + \
            [('cert', (c['lib'], c['idx'])) for c in certs if c['lib'] == 'e57' and len(c['idx']) == 5][:2] + \
            [('uncert', x) for x in unc if len(x[1]) == 5][:4]
    out = []
    for kind, (lib, idx) in picks:
        r = solve(lib, idx); r.update({'kind': kind, 'lib': lib, 'idx': idx})
        print(r, flush=True); out.append(r)
        json.dump(out, open(os.path.join(HERE, 'sdp_sanity.json'), 'w'), indent=1)
