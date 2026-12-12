#!/usr/bin/env python3
"""Which provisional (numerically rejected) cores does the conditional UNSAT really need?

Builds the formula base + lex + closure + exact blocks, adds every provisional block (full orbits of
small provisional cores, recorded images of large ones) behind one activation literal per provisional
core, and solves under assumptions.  The failed assumptions give a sufficient subset, which is then
made irredundant by a deletion pass (each drop re-solved).  Writes prov_minimal.json.

usage: prov_minimal.py STATE_JSON [--time-per-call 300]
"""
import argparse
import json
import os
import time

import m1util as U


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--out', default=os.path.join(U.HERE, 'prov_minimal.json'))
    ap.add_argument('--cert-dir', default=os.path.join(U.HERE, 'certificates'))
    ap.add_argument('--no-deletion', action='store_true')
    a = ap.parse_args()
    from pysat.solvers import Solver
    import cegar as CG
    import final_check as FC
    st = json.load(open(a.state))
    P = st['P']
    clauses, sections, ids = FC.build_formula(st, a.cert_dir, check=True, lex=True, provisional=None)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))
    s = Solver(name='cadical195', bootstrap_with=clauses)
    acts = []
    for k, pr in enumerate(st['provisional']):
        act = ids.id(('provmin', k))
        acts.append(act)
        if pr.get('superseded_by_exact') is not None:
            continue                  # certified meanwhile: already blocked exactly
        Cb = U.edges_from_json(pr['blocked'])
        if U.nparts(Cb) <= st['full_max']:
            for img in CG.images(Cb, P):
                s.add_clause([-act] + [-ev(u, v) for u, v in img])
        else:
            s.add_clause([-act] + [-ev(u, v) for u, v in Cb])
    for li in st.get('prov_lazy_images', []):
        if st['provisional'][li['prov']].get('superseded_by_exact') is not None:
            continue
        img = U.edges_from_json(li['edges'])
        s.add_clause([-acts[li['prov']]] + [-ev(u, v) for u, v in img])
    t0 = time.time()
    ok = s.solve(assumptions=acts)
    res = {'n_provisional': len(acts), 'sat_with_all': bool(ok), 'seconds_first': round(time.time() - t0, 1)}
    if ok:
        print('SAT even with all provisional blocks: the loop has not converged', flush=True)
        json.dump(res, open(a.out, 'w'), indent=1)
        return
    core = sorted(acts.index(x) for x in (s.get_core() or []) if x in acts)
    res['failed_assumption_subset'] = core
    print(f'UNSAT with all; failed-assumption subset of size {len(core)}', flush=True)
    cur = list(core)
    if not a.no_deletion:
        for k in list(cur):
            trial = [j for j in cur if j != k]
            t1 = time.time()
            if not s.solve(assumptions=[acts[j] for j in trial]):
                sub = sorted(acts.index(x) for x in (s.get_core() or []) if x in acts)
                cur = [j for j in trial if j in set(sub)] if sub else trial
            print(f'  drop {k}: {"needed" if k in cur else "dropped"} ({time.time() - t1:.1f}s); size {len(cur)}', flush=True)
    res['irredundant_subset'] = cur
    res['irredundant_size'] = len(cur)
    res['cores'] = {k: st['provisional'][k]['blocked'] for k in cur}
    json.dump(res, open(a.out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'cores'}))


if __name__ == '__main__':
    main()
