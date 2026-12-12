#!/usr/bin/env python3
"""Run the B1 LP Positivstellensatz on the engine's own greedy reductions with the residual cap
(max_res_deg=12, applied BEFORE positive factors are stripped) lifted.  Same engine otherwise.

usage: uncapped_lp.py STATE core distinct(0/1) Dmax pfDmax max_res_deg out_prefix
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import scipy.optimize as so

_orig = so.linprog
LPLOG = []


def wrapped(*a, **k):
    t0 = time.time()
    r = _orig(*a, **k)
    LPLOG.append((int(r.status), round(time.time() - t0, 2)))
    return r


so.linprog = wrapped
import exact_engine as E


def main():
    state, k, distinct, Dmax, pfDmax, mrd, prefix = sys.argv[1:8]
    k = int(k)
    cores = json.load(open(state))['cores']
    edges = [tuple(map(tuple, e)) for e in cores[k]]
    cl = E.Closure(4, edges, distinct == '1', E.POWER_LIMIT)
    contra = cl.saturate()
    assert contra is None
    reds = []
    seen = set()
    for nss in (True, False):
        E.NO_SAME_SOURCE[0] = nss
        for mode in ('B', 'A'):
            E.MODE[0] = mode
            for ref in range(4):
                expr, steps, residuals = E.reduce_with_reference(cl, ref, max_res_deg=int(mrd))
                residuals = E.dedupe_residuals(residuals)
                if len(residuals) < 1:
                    continue
                sig = (mode, ref, tuple(sorted(str(sorted(r['poly'].t.items())) for r in residuals)))
                if sig in seen:
                    continue
                seen.add(sig)
                reds.append((nss, mode, ref, expr, steps, residuals))
    E.NO_SAME_SOURCE[0] = False
    for pfix, dmax in ((False, int(Dmax)), (True, int(pfDmax))):
        E.PHASE_FIX[0] = pfix
        for nss, mode, ref, expr, steps, residuals in reds:
            degs = [r['poly'].degree() for r in residuals]
            E.MODE[0] = mode
            for D in range(min(degs), dmax + 1):
                use = [r for r in residuals if r['poly'].degree() <= D]
                if len(use) < 1:
                    continue
                LPLOG.clear()
                t0 = time.time()
                cert = E.lp_certificate(use, D, time_limit=120.0)
                ok = cert is not None and E.verify_identity(use, cert)
                print(f'core {k} distinct {distinct} pf {pfix} nss {nss} mode {mode} ref {ref} degs {degs} D={D} '
                      f'used {len(use)}: {"FOUND" if ok else "none"} lp {LPLOG} ({time.time()-t0:.1f}s)', flush=True)
                if ok:
                    out = E.assemble_algebraic(4, edges, cl, ref, steps, expr, use, cert)
                    out['mode'] = mode
                    if pfix:
                        out['phase_fix'] = True
                    out['source'] = {'tag': 'P4', 'core_index': k}
                    path = f'{prefix}_core{k:03d}.json'
                    with open(path, 'w') as f:
                        json.dump(out, f)
                    print('WROTE', path, flush=True)
                    return


if __name__ == '__main__':
    main()
