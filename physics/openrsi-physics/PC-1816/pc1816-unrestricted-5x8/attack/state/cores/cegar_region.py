#!/usr/bin/env python3
"""nonmax/cegar.py logic with the region-exact realizer (region_real) in place of real3.

SAT proposal (graph_sat model: G-adjacency graph obeying rules 1-3, steered-basis
Bob groups covering every Alice word, lex-leader symmetry breaking) -> realizability
test over the exact admissible Schmidt region for m = |X| + |Y| -> deletion-filter
core extraction -> confirmation with many starts -> blocking of all relabellings.
The archived modules (graph_sat, symbreak, embed, realize, cegar) are imported
read-only from ../../../nonmax; run with `python -B` so nothing is written there.

Usage (4x11, m = 15):
  python -B cegar_region.py --P 4 --B 11 --m 15 --lex --state results/P4B11_region_state.json --minutes 60
"""
import argparse
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
NONMAX = os.path.normpath(os.path.join(HERE, '../../../nonmax'))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, NONMAX)
import region_real as RR  # noqa: E402
import cegar as CG  # noqa: E402   (archived: minimize, compress, images, canon)
import embed as EM  # noqa: E402
import graph_sat as GS  # noqa: E402
import realize as R1  # noqa: E402
from pysat.solvers import Solver  # noqa: E402


def rtest(edges, P, pool, a, confirm=False, seed0=0):
    if confirm:
        return RR.test(edges, P, pool, starts=a.confirm, m=a.m, seed0=seed0, max_nfev=a.nfev,
                       polish=a.confirm_polish, polish_nfev=a.confirm_polish_nfev)
    return RR.test(edges, P, pool, starts=a.starts, m=a.m, seed0=seed0, max_nfev=a.nfev,
                   polish=a.polish, polish_nfev=a.polish_nfev)


def core(edges, pool, a):
    cur = list(edges)
    k = 0
    while k < len(cur):
        trial = cur[:k] + cur[k + 1:]
        ce, Pc, _ = CG.compress(trial)
        ok, c, z = rtest(ce, Pc, pool, a)
        if not ok:
            cur = trial
        else:
            k += 1
    return cur


def verify(z, Pc, parts, groups, P, m, seed=0):
    U_c, g, _ = RR.unpack(z, Pc, m, 'closed')
    rng = np.random.default_rng(seed)
    U = []
    for x in range(P):
        if x in parts:
            W, _, Vh = np.linalg.svd(U_c[parts.index(x)])
            U.append(W @ Vh)
        else:
            Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            U.append(Q)
    U = np.array(U)
    lam = np.sqrt(g / g.sum())
    S = {(x, i): lam * np.conj(U[x][:, i]) for x in range(P) for i in range(3)}
    bob = [R1.complete([S[tuple(u)] for u in grp]) for grp in groups]
    surv, maxz, minnz = R1.check_game(U, lam, bob)
    return surv, maxz, minnz


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--m', type=int, default=15)
    ap.add_argument('--starts', type=int, default=32)
    ap.add_argument('--nfev', type=int, default=1500)
    ap.add_argument('--polish', type=int, default=2)
    ap.add_argument('--polish-nfev', type=int, default=8000)
    ap.add_argument('--confirm', type=int, default=200)
    ap.add_argument('--confirm-polish', type=int, default=6)
    ap.add_argument('--confirm-polish-nfev', type=int, default=25000)
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--minutes', type=float, default=60.0)
    ap.add_argument('--state', required=True)
    ap.add_argument('--lex', action='store_true')
    a = ap.parse_args()

    cnf, ids, V, cross = GS.build(a.P, a.B, None, True, not a.lex)
    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = CG.canon((u, v))
        return ids.id(('e', u, v))

    if a.lex:
        import symbreak
        for c in symbreak.clauses(a.P, ev, ids):
            solver.add_clause(c)

    state = json.load(open(a.state))
    state.setdefault('found', [])
    state.setdefault('learned', [])
    nimg_total = 0
    for C in state['cores']:
        imgs = CG.images([tuple(map(tuple, e)) for e in C], a.P)
        for img in imgs:
            solver.add_clause([-ev(u, v) for u, v in img])
        nimg_total += len(imgs)
    print(f'loaded {len(state["cores"])} cores ({nimg_total} blocking clauses); P={a.P} B={a.B} m={a.m} lex={a.lex}',
          flush=True)

    t0 = time.time()
    with Pool(a.workers) as pool:
        it = 0
        while time.time() - t0 < 60 * a.minutes:
            ts = time.time()
            sat = solver.solve()
            if not sat:
                print(f'[{time.time()-t0:7.0f}s] UNSAT after {len(state["cores"])} cores '
                      f'(solve {time.time()-ts:.1f}s)', flush=True)
                state['unsat'] = True
                break
            edges, groups = GS.decode(solver.get_model(), ids, V, cross)
            edges = CG.minimize(edges, groups, a.P)
            ce, Pc, parts = CG.compress(edges)
            ok, c, z = rtest(ce, Pc, pool, a, seed0=100000 * it)
            if ok:
                surv, maxz, minnz = verify(z, Pc, parts, groups, a.P, a.m)
                inf = RR.Problem(Pc, ce, a.m).describe(z, ce)
                print(f'[{time.time()-t0:7.0f}s] it {it}: REALIZABLE in region: {len(edges)} edges, {len(groups)} groups, '
                      f'classical survivors {len(surv)} (max zero {maxz:.1e}, min nonzero {minnz:.1e}); '
                      f'state {np.round(inf["amplitudes_s1_1"], 4)}', flush=True)
                state['found'].append({'edges': edges, 'groups': groups, 'z': z.tolist(), 'Pc': Pc, 'parts': parts,
                                       'survivors': len(surv), 'state': inf})
                json.dump(state, open(a.state, 'w'), default=list)
                solver.add_clause([-ev(u, v) for u, v in edges])
                if len(surv) == 0:
                    print('GAME FOUND', flush=True)
                    break
                it += 1
                continue
            C = core(edges, pool, a)
            cc, Pcc, _ = CG.compress(C)
            ok2, c2, z2 = rtest(cc, Pcc, pool, a, confirm=True, seed0=10_000 + 100000 * it)
            if ok2:
                print(f'[{time.time()-t0:7.0f}s] it {it}: core turned realizable on recheck; blocking solution only',
                      flush=True)
                solver.add_clause([-ev(u, v) for u, v in edges])
                state['learned'].append({'it': it, 'kind': 'solution-only', 'edges': edges})
                json.dump(state, open(a.state, 'w'), default=list)
                it += 1
                continue
            imgs = CG.images(C, a.P)
            for img in imgs:
                solver.add_clause([-ev(u, v) for u, v in img])
            inf = RR.Problem(Pcc, cc, a.m).describe(z2, cc)
            state['cores'].append(C)
            state['learned'].append({'it': it, 'kind': 'core', 'edges': C, 'residual2': c2,
                                     'state': inf['amplitudes_s1_1'], 'active': inf['active']})
            json.dump(state, open(a.state, 'w'), default=list)
            print(f'[{time.time()-t0:7.0f}s] it {it}: {len(edges)} edges {len(groups)} groups -> core of {len(C)} edges '
                  f'on {Pcc} settings (residual^2 {c2:.1e}, s=(1,{inf["amplitudes_s1_1"][1]:.3f},'
                  f'{inf["amplitudes_s1_1"][2]:.3f}) active {inf["active"]}), {len(imgs)} images; '
                  f'cores {len(state["cores"])}', flush=True)
            it += 1
        else:
            print(f'[{time.time()-t0:7.0f}s] time limit reached; {len(state["cores"])} cores, not converged', flush=True)
    json.dump(state, open(a.state, 'w'), default=list)


if __name__ == '__main__':
    main()
