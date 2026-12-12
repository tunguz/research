# COPY of attack/exact/certify/exact_cegar.py with output paths moved to this folder (C8 stress test)
#!/usr/bin/env python3
"""Exact CEGAR: re-run the steered-basis SAT loop blocking ONLY exactly certified edge sets.

Starts from the archived model (nonmax/graph_sat.py + lex-leader symmetry breaking, as
cegar.py --lex) with every certified saved core blocked under all relabellings.  Each SAT
model (a G-adjacency graph + Bob groups covering all words) is minimised as in cegar.py;
then we look for an exactly certifiable unrealizable subset:
  1. numerical minimal core (cegar.core with nonmax/real3.py) -> exact engine;
  2. if that fails, the whole minimised candidate -> exact engine.
A certified edge set is blocked under all relabellings (sound: relabelling preserves
realizability), its certificate is written to certificates/ (tag X<P>), and the loop
continues.  If neither succeeds the loop stops and reports the candidate (nothing unsound
is ever blocked).

Certified sets with more than --lazy-above relabelled images are blocked lazily (as
cegar.py does): only images actually met in a SAT model are added, found by nonmax/embed.py.
--preload TAG=STATE_JSON[,...] also blocks the certified cores of other saved files
(e.g. the four-setting cores inside the five-setting model).

usage: exact_cegar.py STATE_JSON P B [--workers 3] [--iters 200] [--tag X4] [--lazy-above N]
"""
import argparse
import json
import os
import sys
import time

OUTDIR = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.abspath(os.path.join(OUTDIR, '..', '..', '..', 'exact', 'certify'))  # read-only: engine + certificates
NONMAX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'nonmax'))
sys.path.insert(0, HERE)
sys.path.insert(0, NONMAX)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('P', type=int)
    ap.add_argument('B', type=int)
    ap.add_argument('--workers', type=int, default=3)
    ap.add_argument('--iters', type=int, default=200)
    ap.add_argument('--tag', default='X4')
    ap.add_argument('--cert-tag', default='P4')
    ap.add_argument('--starts', type=int, default=16)
    ap.add_argument('--budget', type=float, default=120.0)
    ap.add_argument('--lazy-above', type=int, default=0)
    ap.add_argument('--preload', default='', help='TAG=STATE_JSON,... certified cores of other files')
    ap.add_argument('--time-limit', type=float, default=0.0, help='stop after this many seconds')
    a = ap.parse_args()
    from multiprocessing import get_context
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import real3 as R3
    import exact_engine as E
    import embed as EM
    from math import perm

    cores = json.load(open(a.state))['cores']
    cdir = os.path.join(HERE, 'certificates')
    sel = [k for k in range(len(cores)) if os.path.exists(os.path.join(cdir, f'{a.cert_tag}_core{k:03d}.json'))]
    cnf, ids, V, cross = GS.build(a.P, a.B, None, True, False)
    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = CG.canon((u, v))
        return ids.id(('e', u, v))

    for c in symbreak.clauses(a.P, ev, ids):
        solver.add_clause(c)

    lazy = []

    def block(C):
        nparts = len({u[0] for e in C for u in e})
        if a.lazy_above and perm(a.P, nparts) * 6 ** nparts > a.lazy_above:
            lazy.append(C)
            solver.add_clause([-ev(u, v) for u, v in C])
            return 1
        n = 0
        for img in CG.images(C, a.P):
            solver.add_clause([-ev(u, v) for u, v in img])
            n += 1
        return n

    for k in sel:
        block([tuple(map(tuple, e)) for e in cores[k]])
    npre = 0
    for item in [x for x in a.preload.split(',') if x]:
        ptag, ppath = item.split('=', 1)
        pcores = json.load(open(ppath))['cores']
        for k, C in enumerate(pcores):
            if ptag.startswith('X') or os.path.exists(os.path.join(cdir, f'{ptag}_core{k:03d}.json')):
                block([tuple(map(tuple, e)) for e in C])
                npre += 1
    print(f'preloaded {npre} certified cores from other files; {len(lazy)} lazy', flush=True)
    state_path = os.path.join(OUTDIR, f'exact_cegar_{a.tag}_state.json')
    state = {'P': a.P, 'B': a.B, 'base_state': os.path.relpath(a.state, HERE), 'base_certified': sel,
             'cores': [], 'log': []}
    if os.path.exists(state_path):
        old = json.load(open(state_path))
        state['cores'] = old.get('cores', [])
        for C in state['cores']:
            block([tuple(map(tuple, e)) for e in C])
    print(f'blocked {len(sel)} certified saved cores + {len(state["cores"])} new certified sets', flush=True)
    t0 = time.time()
    ctx = get_context('spawn')
    with ctx.Pool(a.workers) as pool:
        for it in range(a.iters):
            if not solver.solve():
                msg = f'UNSAT after {len(state["cores"])} new certified sets'
                print(f'[{time.time()-t0:7.0f}s] {msg}', flush=True)
                state['result'] = 'UNSAT'
                break
            if a.time_limit and time.time() - t0 > a.time_limit:
                print(f'[{time.time()-t0:7.0f}s] time limit; stop', flush=True)
                state['result'] = 'time limit'
                break
            edges, groups = GS.decode(solver.get_model(), ids, V, cross)
            edges = CG.minimize(edges, groups, a.P)
            hit = None
            for C in lazy:
                img = EM.embed(C, edges)
                if img is not None:
                    hit = img
                    break
            if hit is not None:
                solver.add_clause([-ev(u, v) for u, v in hit])
                continue
            ce, Pc, parts = CG.compress(edges)
            ok, c, z = R3.test(ce, Pc, pool, a.starts)
            if ok:
                print(f'[{time.time()-t0:7.0f}s] it {it}: candidate numerically REALIZABLE ({len(edges)} edges); stop',
                      flush=True)
                state['result'] = 'realizable candidate'
                state['candidate'] = {'edges': edges, 'groups': groups}
                break
            C = CG.core(edges, pool, a.starts)
            tried = []
            cert = None
            for cand in (C, edges):
                cand = [tuple(map(tuple, e)) for e in cand]
                if cand in tried:
                    continue
                tried.append(cand)
                cert = E.certify(a.P, cand, max_D=8, budget=a.budget, pf_max_D=10)
                if cert is not None:
                    used = cand
                    if cert['method'] == 'combinatorial' and len(cand) > len(C):
                        # cheap deletion filter: keep removing edges while a combinatorial proof remains
                        cur = list(cand)
                        for e in list(cur):
                            trial = [f for f in cur if f != e]
                            c2, _ = E.certify_combinatorial(a.P, trial, False)
                            if c2 is not None:
                                cur = trial
                        if len(cur) < len(cand):
                            c2, _ = E.certify_combinatorial(a.P, cur, False)
                            cert, used = c2, cur
                    break
            if cert is None:
                print(f'[{time.time()-t0:7.0f}s] it {it}: no exact certificate for core ({len(C)} edges) '
                      f'or candidate ({len(edges)} edges); stop', flush=True)
                state['result'] = 'stuck'
                state['stuck'] = {'core': C, 'candidate': edges, 'groups': groups}
                break
            idx = len(state['cores'])
            cert['source'] = {'tag': a.tag, 'core_index': idx}
            os.makedirs(os.path.join(OUTDIR, 'certificates_resume'), exist_ok=True)
            with open(os.path.join(OUTDIR, 'certificates_resume', f'{a.tag}_core{idx:03d}.json'), 'w') as f:
                json.dump(cert, f)
            state['cores'].append([[list(u), list(v)] for u, v in used])
            nimg = block(used)
            line = (f'it {it}: certified {"numerical core" if used == tried[0] else ("whole candidate" if used == tried[-1] else "shrunk candidate")} '
                    f'({len(used)} edges, {cert["method"]}'
                    + (f', mode {cert.get("mode")}, D={cert["positivstellensatz"]["degree"]}' if cert['method'] == 'algebraic' else '')
                    + f'), {nimg} images blocked')
            state['log'].append(line)
            print(f'[{time.time()-t0:7.0f}s] {line}', flush=True)
            with open(state_path, 'w') as f:
                json.dump(state, f)
    with open(state_path, 'w') as f:
        json.dump(state, f)


if __name__ == '__main__':
    main()
