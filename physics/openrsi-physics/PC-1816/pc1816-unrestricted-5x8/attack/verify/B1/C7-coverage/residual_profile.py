#!/usr/bin/env python3
"""Residual-degree profiles of the engine's greedy reductions WITHOUT the max_res_deg=12 cap.

Checks the C7 diagnostics ("core 16: every reduction leaves a residual of degree >= 12,
best (2, 13)"; "core 21: (6, 10)"; "core 22: setting 0 never determined").
Vertex-expression cap (max_deg=8) is left at the engine default.
usage: residual_profile.py CORE [DISTINCT 0/1]
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))


def main():
    import exact_engine as E
    k = int(sys.argv[1])
    distinct = bool(int(sys.argv[2])) if len(sys.argv) > 2 else False
    st = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/'
                        'nonmax/results/cegar_P4B11_state.json'))
    edges = [tuple(map(tuple, e)) for e in st['cores'][k]]
    cert, cl = E.certify_combinatorial(4, edges, distinct)
    print('core', k, 'distinct', distinct, 'combinatorial', cert is not None, 'props', len(cl.prop) // 2, flush=True)
    rows = []
    for nss in (True, False):
        E.NO_SAME_SOURCE[0] = nss
        for mode in ('B', 'A'):
            E.MODE[0] = mode
            for ref in range(4):
                expr, steps, res_capped = E.reduce_with_reference(cl, ref)
                capped = sorted(r['poly'].degree() for r in E.dedupe_residuals(res_capped))
                expr2, steps2, res_full = E.reduce_with_reference(cl, ref, max_res_deg=60)
                full = sorted(r['poly'].degree() for r in E.dedupe_residuals(res_full))
                und = [list(v) for v in cl.V if v not in expr2]
                rel_unchecked = []
                for (a, b, m), rid in cl.rel.items():
                    if a < b and (a not in expr2 or b not in expr2):
                        rel_unchecked.append([list(a), list(b), m])
                row = {'nss': nss, 'mode': mode, 'ref': ref, 'capped_dedup': capped, 'uncapped_dedup': full,
                       'undetermined': und, 'n_rels_with_undetermined_vertex': len(rel_unchecked)}
                rows.append(row)
                print(row, flush=True)
    E.NO_SAME_SOURCE[0] = False
    with open(os.path.join(HERE, 'audit', f'profile_core{k}_d{int(distinct)}.json'), 'w') as f:
        json.dump(rows, f)


if __name__ == '__main__':
    main()
