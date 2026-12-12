#!/usr/bin/env python3
"""Certify (exactly) the pairs on which Clarabel's native SOCP stalled
(InsufficientProgress): cvxpy dual with SCS and with Clarabel, then
pairdist.exact_check.  Also records the track's own Cone SDP status for the
near-zero-distance pairs.  Writes certify_hard.json."""
import itertools, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairdist as PD
from controls import exact_G


def dual_cvx(G3, lines_c, planes_U, solver):
    import cvxpy as cp
    Z = cp.Variable((3, 3), hermitian=True)
    cons = [cp.norm(Z, 'fro') <= 1]
    for p in lines_c:
        cons.append(cp.real(p.conj() @ Z @ p) >= 0)
    for U in planes_U:
        cons.append(U.conj().T @ Z @ U >> 0)
    prob = cp.Problem(cp.Minimize(cp.real(cp.trace(Z @ G3))), cons)
    prob.solve(solver=solver)
    Zv = (Z.value + Z.value.conj().T) / 2
    z = np.array([Zv[0, 0].real, Zv[1, 1].real, Zv[2, 2].real, Zv[0, 1].real, Zv[0, 1].imag,
                  Zv[0, 2].real, Zv[0, 2].imag, Zv[1, 2].real, Zv[1, 2].imag])
    return float(prob.value), z, prob.status


def main():
    specs = PD.load_specs()
    rt = json.load(open(os.path.join(HERE, 'retry_failed.json')))
    allrecs = {}
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for l in open(os.path.join(PD.FAM, fn)):
            x = json.loads(l)
            allrecs[(x['name'], x['point'], fn)] = x
    out = []
    for r in rt['retries']:
        if r['exact_certified_on_retry']:
            continue
        rec = allrecs[(r['name'], r['point'], r['file'])]
        bases = PD.exact_rays(specs[r['name']])
        words = list(itertools.product(*[range(3) for _ in bases]))
        Gf = np.array([[complex(*z) for z in row] for row in rec['G']])
        Gh = (Gf + Gf.conj().T) / 2
        G3 = 3 * Gh / np.trace(Gh).real
        Gq = exact_G(rec['G'])
        i, j = r['pair']
        lines_q, shared_q = PD.pair_structure(words[i], words[j], bases)
        lines_c = [np.array([PD.to_complex(e) for e in p]) for p in lines_q]
        lines_c = [c / np.linalg.norm(c) for c in lines_c]
        planes_U = []
        for a in shared_q:
            c = np.array([PD.to_complex(e) for e in a]); c = c / np.linalg.norm(c)
            _, _, vh = np.linalg.svd(c.conj()[None, :])
            planes_U.append(np.array([vh[1].conj(), vh[2].conj()]).T)
        res = {'name': r['name'], 'point': r['point'], 'pair': [i, j]}
        for solver in ('CLARABEL', 'SCS'):
            try:
                val, z, st = dual_cvx(G3, lines_c, planes_U, solver)
                d = -val
                ok = False
                if d > 1e-6:
                    for fac in (6.0, 20.0, 100.0):
                        ok, _ = PD.exact_check(z, d / fac, lines_q, shared_q, Gq)
                        if ok:
                            break
                res[solver] = {'dist': d, 'status': st, 'exact_ok': bool(ok)}
            except Exception as ex:
                res[solver] = {'error': repr(ex)[:200]}
        out.append(res)
        print(res, flush=True)
    json.dump(out, open(os.path.join(HERE, 'certify_hard.json'), 'w'), indent=1)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    main()
