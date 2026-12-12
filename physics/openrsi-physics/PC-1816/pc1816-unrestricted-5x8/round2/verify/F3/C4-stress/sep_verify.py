#!/usr/bin/env python3
"""Re-verify every pair of a clique_I.py word set with an explicit separating
Hermitian Z (Farkas certificate): Tr Z = -1 (Tr(Z G) < 0 at G = I),
v^dag Z v >= 0 for every rank-one generator v of the pair, U^dag Z U >= 0 on
every common-ray plane.  Checked in numpy after shifting Z by delta*I with
delta = 2 * max violation (so all generator inequalities hold strictly) and
requiring Tr(Z + delta I) < 0.  Label: numerical (floating-point verified).
usage: sep_verify.py clique_json...
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_w as IW  # noqa: E402


def separator(F, ray, w1, w2):
    import cvxpy as cp
    m = F.m
    common = [x for x in range(m) if w1[x] == w2[x]]
    lines = []
    for x1 in range(m):
        for x2 in range(m):
            if x1 == x2 and w1[x1] == w2[x2]:
                continue
            v = np.conj(np.cross(ray[(x1, w1[x1])], ray[(x2, w2[x2])]))
            n = np.linalg.norm(v)
            if n > 1e-9:
                lines.append(v / n)
    Z = cp.Variable((3, 3), hermitian=True)
    cons = [cp.real(cp.trace(Z)) == -1]
    for v in lines:
        cons.append(cp.real(v.conj() @ Z @ v) >= 0)
    for x in common:
        U = F.U[(x, w1[x])]
        cons.append(U.conj().T @ Z @ U >> 0)
    prob = None
    for obj, solver in ((cp.norm(Z, 'fro'), cp.CLARABEL), (0, cp.CLARABEL), (cp.norm(Z, 'fro'), cp.SCS)):
        try:
            prob = cp.Problem(cp.Minimize(obj), cons + ([cp.norm(Z, 'fro') <= 100] if obj is 0 else []))
            prob.solve(solver=solver)
            if Z.value is not None:
                break
        except Exception:  # noqa: BLE001
            continue
    if prob is None or Z.value is None:
        return {'status': getattr(prob, 'status', 'error'), 'verified': False}
    Zv = (Z.value + Z.value.conj().T) / 2
    viol = 0.0
    for v in lines:
        viol = max(viol, -float(np.real(v.conj() @ Zv @ v)))
    for x in common:
        U = F.U[(x, w1[x])]
        viol = max(viol, -float(np.linalg.eigvalsh(U.conj().T @ Zv @ U)[0]))
    delta = 2 * max(viol, 0.0)
    Zs = Zv + delta * np.eye(3)
    ok_lines = all(np.real(v.conj() @ Zs @ v) > 0 for v in lines)
    ok_planes = all(np.linalg.eigvalsh(F.U[(x, w1[x])].conj().T @ Zs @ F.U[(x, w1[x])])[0] > 0 for x in common)
    tr = float(np.trace(Zs).real)
    return {'status': prob.status, 'max_violation': viol, 'trace_shifted': tr,
            'verified': bool(ok_lines and ok_planes and tr < 0), 'n_lines': len(lines), 'n_common': len(common),
            'z_fro': float(np.linalg.norm(Zs))}


def main():
    summary = {}
    for f in sys.argv[1:]:
        d = json.load(open(f))
        F = IW.Fam(d['name'])
        ray = {(x, o): B[:, o].conj() for x, B in enumerate(F.B) for o in range(3)}
        W = [tuple(w) for w in d['words']]
        res = []
        for i in range(len(W)):
            for j in range(i + 1, len(W)):
                res.append(separator(F, ray, W[i], W[j]))
        nver = sum(r['verified'] for r in res)
        summary[d['name']] = {'m': d['m'], 'target': d['target'], 'clique_size': len(W), 'pairs': len(res),
                              'pairs_verified': nver, 'max_violation': max(r.get('max_violation', 0) for r in res),
                              'max_z_fro': max(r.get('z_fro', 0) for r in res),
                              'max_trace_shifted': max(r.get('trace_shifted', 0) for r in res)}
        print(d['name'], summary[d['name']], flush=True)
    out = os.path.join(HERE, 'data', 'sep_verify.json')
    old = json.load(open(out)) if os.path.exists(out) else {}
    old.update(summary)
    json.dump(old, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
