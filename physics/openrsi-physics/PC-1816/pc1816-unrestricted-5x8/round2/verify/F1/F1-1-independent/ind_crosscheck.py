#!/usr/bin/env python3
"""Second-solver cross-check (verifier F1-1) for the recorded sets with the
smallest margins in my Clarabel run: cvxpy model with complex Hermitian 2x2
PSD blocks, trace-3 normalisation,
  (a) plain feasibility  {G in cone(E), Tr G = 3, G in C(w) for all w in A}  solved by Clarabel and by SCS;
  (b) distance  min t s.t. ||G - G_w||_F <= t  (G in cone(E), Tr G = 3)  solved by Clarabel through cvxpy
      (Frobenius norm on complex matrices, trace 3: a third, differently scaled formulation).
Usage: ind_crosscheck.py socp_results.jsonl track_nomeet.jsonl k out.json"""
import json, os, sys, time
import numpy as np
import cvxpy as cp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from ind_setup import Config
from ind_socp import map_track

socp_file, nomeet_file, k, outfile = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
TRACK = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')
C = Config()
cd = json.load(open(os.path.join(TRACK, 'uniform_bound_certificate_data.json')))
A = [tuple(w) for w in cd['W_A_words']]
mp, bad = map_track(C, cd)
rec = [[mp[g] for g in json.loads(l)['gens']] for l in open(nomeet_file)]
res = [json.loads(l) for l in open(socp_file)]
LO = float(os.environ.get('XC_LO', '0'))       # only sets with my s* >= LO (critical range)
order = sorted([i for i in range(len(res)) if res[i].get('s', 0) >= LO], key=lambda i: res[i].get('s', 0))[:k]


def cone_expr(Ls, Ps):
    terms, cons = [], []
    if Ls:
        c = cp.Variable(len(Ls), nonneg=True)
        terms.append(sum(c[q] * np.outer(C.lines[g], C.lines[g].conj()) for q, g in enumerate(Ls)))
    for p in Ps:
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        B = C.plane_basis[p]
        terms.append(B @ X @ B.conj().T)
    return sum(terms), cons


def model(E, dist):
    Ls = [g for g in E if g < C.nl]
    Ps = [g - C.nl for g in E if g >= C.nl]
    G, cons = cone_expr(Ls, Ps)
    cons.append(cp.real(cp.trace(G)) == 3)
    t = cp.Variable(nonneg=True) if dist else None
    for w in A:
        i = C.widx[w]
        Lw = [g for g in range(C.nl) if C.hit[g, i]]
        Pw = [3 * x + w[x] for x in range(7)]
        Gw, cw = cone_expr(Lw, Pw)
        cons += cw
        if dist:
            cons.append(cp.norm(G - Gw, 'fro') <= t)
        else:
            cons.append(Gw == G)
    obj = cp.Minimize(t) if dist else cp.Minimize(0)
    return cp.Problem(obj, cons), t


out = []
for i in order:
    E = rec[i]
    r = {'i': i, 'my_clarabel_s': res[i].get('s'), 'my_status': res[i]['status']}
    for solver, kw in (('CLARABEL', {}), ('SCS', {'eps': 1e-7, 'max_iters': 8000})):
        P, _ = model(E, False)
        t0 = time.time()
        try:
            P.solve(solver=solver, **kw)
            r['feas_' + solver] = P.status
        except Exception as e:
            r['feas_' + solver] = 'error: %s' % e
        r['feas_time_' + solver] = time.time() - t0
    P, t = model(E, True)
    t0 = time.time()
    try:
        P.solve(solver='CLARABEL')
        r['dist_cvxpyClarabel_status'] = P.status
        r['dist_cvxpyClarabel_value_trace3_frobenius'] = float(P.value) if P.value is not None else None
    except Exception as e:
        r['dist_cvxpyClarabel_status'] = 'error: %s' % e
    r['dist_time'] = time.time() - t0
    print(json.dumps(r), flush=True)
    out.append(r)
    json.dump(out, open(outfile, 'w'), indent=1)
