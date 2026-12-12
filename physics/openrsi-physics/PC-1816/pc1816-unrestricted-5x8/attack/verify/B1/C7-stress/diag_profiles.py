#!/usr/bin/env python3
"""Residual-degree profiles of the B1 engine's greedy reductions without the degree-12 residual cap,
and with enlarged expression degree / power limit (regions outside the claimed coverage).

usage: diag_profiles.py STATE cores(csv) max_deg max_res_deg power_limit out.json
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_engine as E


def main():
    state, cs, max_deg, max_res, pl, out = sys.argv[1:7]
    cores = json.load(open(state))['cores']
    res = {}
    for k in [int(c) for c in cs.split(',')]:
        edges = [tuple(map(tuple, e)) for e in cores[k]]
        rows = []
        for distinct in (False, True):
            cl = E.Closure(4, edges, distinct, int(pl))
            cl.saturate()
            if cl.contra is not None:
                rows.append({'distinct': distinct, 'contradiction': True})
                continue
            for nss in (True, False):
                E.NO_SAME_SOURCE[0] = nss
                for mode in ('B', 'A'):
                    E.MODE[0] = mode
                    for ref in range(4):
                        expr, steps, residuals = E.reduce_with_reference(cl, ref, max_deg=int(max_deg),
                                                                         max_res_deg=int(max_res))
                        residuals = E.dedupe_residuals(residuals)
                        degs = sorted(r['poly'].degree() for r in residuals)
                        low = None
                        if residuals and min(degs) <= 2:
                            r0 = min(residuals, key=lambda r: r['poly'].degree())
                            low = {'a': r0['a'], 'b': r0['b'], 'm': r0['m'], 'nterms': len(r0['poly'].t)}
                        rows.append({'distinct': distinct, 'nss': nss, 'mode': mode, 'ref': ref,
                                     'n_assigned': len(expr), 'degs': degs, 'low': low})
                        print(k, distinct, nss, mode, ref, 'assigned', len(expr), 'degs', degs, low or '', flush=True)
            E.NO_SAME_SOURCE[0] = False
        res[k] = rows
    with open(out, 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
