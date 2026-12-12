#!/usr/bin/env python3
"""Track B2: exact-only counterexample-guided loop for the 4x11 steered-basis model.

SAT model: nonmax/graph_sat.py build(P=4, B=11, E=None, tri_extra=True, symbreak=False)
(the served-vertex clause is disabled) plus the lex-leader clauses of nonmax/symbreak.py,
exactly as nonmax/cegar.py --lex.

The exact formula contains ONLY edge sets with an exact unrealizability certificate (track B1
engine attack/exact/certify/exact_engine.py, each certificate re-checked by B1's standalone
checker check_certificates.py before it is used), blocked under all relabellings of settings and
outcomes (cegar.images; relabelling preserves realizability, so the blocked formula stays
invariant under the symmetry group and lex-leader breaking stays sound).

Each SAT model -> minimal covering edge set S (cegar.minimize) -> exact sub-core search:
  1. combinatorial certificate of S -> deletion filter with the combinatorial oracle;
  2. numerical realizability of S (real3, SMAX = 7); if S is numerically unrealizable, a
     numerical minimal core Cn (deletion filter with real3) is certified with the full engine;
  3. full engine on S (whole candidate), then a time-capped deletion filter with the full oracle;
  4. combinatorial certificate with the distinct-ray assumption (the SAT model's own assumption);
  5. numerical cores from shuffled deletion orders, each certified with the full engine.
If no exact sub-core is found, S is tested for realizability (real3 SMAX = 7 and the
region-restricted realizer attack/state/cores/region_real.py); a realizable S is verified as a
game from probabilities (nonmax/realize.check_game).  Otherwise S is recorded as an UNCERTIFIED
cover and its numerical core is blocked in a separate PROVISIONAL list: those clauses carry an
activation literal and are only switched on through solver assumptions, so the exact formula is
never contaminated.  At UNSAT the failed assumptions tell whether any provisional block was used.

usage: exact_cegar4x11.py [--state state_fresh.json] [--time-limit 5400] [--workers 3]
"""
import argparse
import json
import os
import random
import sys
import time

import b2util as U

T0 = time.time()


def log(msg):
    print(f'[{time.time() - T0:7.0f}s] {msg}', flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--workers', type=int, default=3)
    ap.add_argument('--starts', type=int, default=24, help='LM starts per numerical realizability test')
    ap.add_argument('--budget', type=float, default=120.0, help='certify() budget per algebraic search')
    ap.add_argument('--budget2', type=float, default=60.0, help='budget for secondary certify() calls')
    ap.add_argument('--lp-time', type=float, default=60.0)
    ap.add_argument('--alt-cores', type=int, default=3)
    ap.add_argument('--filter-cap', type=float, default=600.0, help='time cap of a full-oracle deletion filter')
    ap.add_argument('--filter-budget', type=float, default=30.0)
    ap.add_argument('--time-limit', type=float, default=5400.0)
    ap.add_argument('--tag', default='B2')
    ap.add_argument('--state', default=os.path.join(U.HERE, 'state_fresh.json'))
    ap.add_argument('--cert-dir', default=os.path.join(U.HERE, 'certificates'))
    ap.add_argument('--prov-dir', default=os.path.join(U.HERE, 'provisional'))
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--phase-seed', type=int, default=None, help='random initial phases of the edge variables')
    a = ap.parse_args()

    import numpy as np
    from multiprocessing import get_context
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import real3 as R3
    import realize as R1
    import exact_engine as E
    import check_certificates as CK
    try:
        import region_real as RR
    except Exception:          # pragma: no cover
        RR = None
    U.set_parent_smax()        # real3.unpack in this process must use the same SMAX as the workers
    P, B = a.P, a.B
    m_region = P + B

    cdir = a.cert_dir
    pdir = a.prov_dir
    os.makedirs(cdir, exist_ok=True)
    os.makedirs(pdir, exist_ok=True)

    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    solver = Solver(name=a.solver, bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))

    for c in symbreak.clauses(P, ev, ids):
        solver.add_clause(c)
    if a.phase_seed is not None:
        prng = random.Random(a.phase_seed)
        solver.set_phases([ev(u, v) if prng.random() < 0.5 else -ev(u, v) for u, v in cross])

    def block_exact(C):
        n = 0
        for img in CG.images(C, P):
            solver.add_clause([-ev(u, v) for u, v in img])
            n += 1
        return n

    acts = []

    def block_prov(C):
        act = ids.id(('prov', len(acts)))
        n = 0
        for img in CG.images(C, P):
            solver.add_clause([-act] + [-ev(u, v) for u, v in img])
            n += 1
        acts.append(act)
        return n

    state = {'P': P, 'B': B, 'tag': a.tag,
             'model': 'nonmax/graph_sat.py build(P,B,None,tri_extra=True,symbreak=False) + nonmax/symbreak.py lex',
             'numerics': {'realizer': 'nonmax/real3.py', 'SMAX': U.SMAX_NUM, 'starts': a.starts,
                          'region_realizer': None if RR is None else 'attack/state/cores/region_real.py'},
             'solver': a.solver, 'phase_seed': a.phase_seed,
             'cores': [], 'core_info': [], 'provisional': [], 'realizable': [], 'log': [], 'result': None}
    if os.path.exists(a.state):
        old = json.load(open(a.state))
        state['cores'] = old.get('cores', [])
        state['core_info'] = old.get('core_info', [])
        state['provisional'] = old.get('provisional', [])
        state['realizable'] = old.get('realizable', [])
        state['log'] = old.get('log', [])
        for k, C in enumerate(state['cores']):
            cert = json.load(open(os.path.join(cdir, state['core_info'][k]['cert_file'])))
            CK.check_certificate(cert, {a.tag: state['cores']})
            block_exact(U.edges_from_json(C))
        for pr in state['provisional']:
            block_prov(U.edges_from_json(pr['blocked']))
        log(f'resumed: {len(state["cores"])} exact cores (certificates re-checked), '
            f'{len(state["provisional"])} provisional blocks')

    def save():
        tmp = a.state + '.tmp'
        with open(tmp, 'w') as f:
            json.dump(state, f)
        os.replace(tmp, a.state)

    # ------------------------------------------------------------------ oracles
    def comb(cand, distinct):
        c, _ = E.certify_combinatorial(P, U.canon_edges(cand), distinct)
        return c

    def comb_filter(cand, distinct):
        cur = U.canon_edges(cand)
        for e in list(cur):
            trial = [f for f in cur if f != e]
            if comb(trial, distinct) is not None:
                cur = trial
        return cur, comb(cur, distinct)

    def full(cand, budget):
        return E.certify(P, U.canon_edges(cand), max_D=8, budget=budget, time_limit=a.lp_time, pf_max_D=10)

    def full_filter(cand, cert0, first_try=()):
        """Deletion filter with the full exact oracle, capped in time; keeps a valid certificate."""
        cur, cert = U.canon_edges(cand), cert0
        tstart = time.time()
        order = [e for e in cur if e not in set(first_try)] + [e for e in cur if e in set(first_try)]
        for e in order:
            if time.time() - tstart > a.filter_cap:
                break
            trial = [f for f in cur if f != e]
            c = full(trial, a.filter_budget)
            if c is not None:
                cur, cert = trial, c
        return cur, cert

    def numtest(cand, starts=None, seed0=0):
        ce, Pc, parts = CG.compress(U.canon_edges(cand))
        ok, c, z = R3.test(ce, Pc, pool, starts or a.starts, seed0=seed0)
        return ok, c, z, Pc, parts

    def numcore(cand, order_seed=None):
        cur = U.canon_edges(cand)
        if order_seed is not None:
            random.Random(order_seed).shuffle(cur)
        k = 0
        while k < len(cur):
            trial = cur[:k] + cur[k + 1:]
            ok, c, z, _, _ = numtest(trial)
            if not ok:
                cur = trial
            else:
                k += 1
        return U.canon_edges(cur)

    def find_exact(S):
        """Return (C, cert, how, attempts) with C subset of S exactly certified, or (None, None, None, attempts)."""
        attempts = []
        t = time.time()
        if comb(S, False) is not None:
            C, cert = comb_filter(S, False)
            attempts.append(('combinatorial filter on candidate', len(C), round(time.time() - t, 1)))
            return C, cert, 'combinatorial deletion filter on the candidate', attempts
        attempts.append(('combinatorial on candidate', None, round(time.time() - t, 1)))
        t = time.time()
        okS, cS, _, _, _ = numtest(S, starts=2 * a.starts, seed0=50_000)
        attempts.append(('numerical test of candidate', bool(okS), float(cS)))
        tried = []
        if not okS:
            t = time.time()
            Cn = numcore(S)
            attempts.append(('numerical core', len(Cn), round(time.time() - t, 1)))
            tried.append(Cn)
            t = time.time()
            cert = full(Cn, a.budget)
            attempts.append(('full engine on numerical core', cert is not None, round(time.time() - t, 1)))
            if cert is not None:
                return Cn, cert, 'numerical core, full engine', attempts
            c = comb(Cn, True)
            if c is not None:
                attempts.append(('distinct-ray combinatorial on numerical core', True, 0))
                return Cn, c, 'numerical core, combinatorial with distinct rays', attempts
        t = time.time()
        cert = full(S, a.budget2)
        attempts.append(('full engine on candidate', cert is not None, round(time.time() - t, 1)))
        if cert is not None:
            t = time.time()
            if cert['method'] == 'combinatorial':
                C, cert2 = comb_filter(S, bool(cert['assumptions'].get('distinct_rays')))
            else:
                C, cert2 = full_filter(S, cert, first_try=tried[0] if tried else ())
            attempts.append(('deletion filter on candidate', len(C), round(time.time() - t, 1)))
            return C, cert2, 'whole candidate, full engine + deletion filter', attempts
        if comb(S, True) is not None:
            C, cert = comb_filter(S, True)
            attempts.append(('distinct-ray combinatorial filter on candidate', len(C), 0))
            return C, cert, 'combinatorial (distinct rays) deletion filter on the candidate', attempts
        if not okS:
            for r in range(a.alt_cores):
                t = time.time()
                Cn2 = numcore(S, order_seed=1000 + r)
                if Cn2 in tried:
                    attempts.append((f'alt numerical core {r}: duplicate', len(Cn2), round(time.time() - t, 1)))
                    continue
                tried.append(Cn2)
                cert = full(Cn2, a.budget2)
                attempts.append((f'alt numerical core {r}', len(Cn2), cert is not None, round(time.time() - t, 1)))
                if cert is not None:
                    return Cn2, cert, f'alternative numerical core {r}, full engine', attempts
                c = comb(Cn2, True)
                if c is not None:
                    return Cn2, c, f'alternative numerical core {r}, combinatorial with distinct rays', attempts
        return None, (tried[0] if tried else None), None, attempts

    def verify_game(z, Pc, parts, groups, which):
        if which == 'real3':
            U_c, g, _ = R3.unpack(z, Pc)
        else:
            U_c, g, _ = RR.unpack(z, Pc, m_region, 'closed')
        rng = np.random.default_rng(0)
        Us = []
        for x in range(P):
            if x in parts:
                Us.append(U_c[parts.index(x)])
            else:
                Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
                Us.append(Q)
        Us = np.array(Us)
        lam = np.sqrt(g / g.sum())
        Sv = {(x, i): lam * np.conj(Us[x][:, i]) for x in range(P) for i in range(3)}
        bob = [R1.complete([Sv[tuple(u)] for u in grp]) for grp in groups]
        surv, maxz, minnz = R1.check_game(Us, lam, bob)
        return {'realizer': which, 'survivors': len(surv), 'max_zero_prob': float(maxz),
                'min_nonzero_prob': float(minnz), 'g': [float(x) for x in g],
                'U': [[[complex(c).real, complex(c).imag] for c in row] for Ux in Us for row in Ux]}

    # ------------------------------------------------------------------ loop
    ctx = get_context('spawn')
    with ctx.Pool(a.workers, initializer=U.init_worker, initargs=(U.SMAX_NUM,)) as pool:
        it = len(state['log'])
        while True:
            if time.time() - T0 > a.time_limit:
                state['result'] = 'time limit'
                log('time limit reached; stopping')
                break
            ts = time.time()
            sat = solver.solve(assumptions=acts)
            tsat = time.time() - ts
            if not sat:
                core = solver.get_core()
                used = sorted(set(core or []) & set(acts))
                if not used:
                    state['result'] = 'UNSAT'
                    log(f'UNSAT after {len(state["cores"])} exact cores; no provisional block used '
                        f'({len(acts)} provisional blocks active); SAT call {tsat:.1f}s')
                else:
                    idx = [acts.index(x) for x in used]
                    state['result'] = 'UNSAT modulo provisional'
                    state['provisional_used'] = idx
                    log(f'UNSAT only with provisional blocks {idx} (failed assumptions)')
                break
            edges, groups = GS.decode(solver.get_model(), ids, V, cross)
            S = U.canon_edges(CG.minimize(edges, groups, P))
            assert CG.covers(S, groups, P), 'minimized edge set does not cover'
            t1 = time.time()
            C, cert, how, attempts = find_exact(S)
            entry = {'it': it, 'sat_seconds': round(tsat, 2), 'candidate_edges': len(S), 'groups': groups,
                     'candidate': U.edges_json(S), 'attempts': attempts}
            if C is not None:
                C = U.canon_edges(C)
                assert set(C) <= set(S)
                idx = len(state['cores'])
                cert = json.loads(json.dumps(cert))
                cert['source'] = {'tag': a.tag, 'core_index': idx, 'iteration': it, 'how': how}
                state['cores'].append(U.edges_json(C))
                try:
                    CK.check_certificate(cert, {a.tag: state['cores']})    # independent exact re-check
                except Exception as ex:                                  # never block an unchecked set
                    state['cores'].pop()
                    log(f'it {it}: certificate from {how} FAILED the standalone checker ({ex}); not used')
                    entry['checker_failure'] = str(ex)
                    C = None
            if C is not None:
                fn = f'{a.tag}_core{idx:03d}.json'
                with open(os.path.join(cdir, fn), 'w') as f:
                    json.dump(cert, f)
                nimg = block_exact(C)
                info = {'core_index': idx, 'edges': len(C), 'settings': U.nparts(C), 'method': cert['method'],
                        'distinct_rays': bool(cert['assumptions'].get('distinct_rays')),
                        'mode': cert.get('mode'), 'phase_fix': bool(cert.get('phase_fix', False)),
                        'degree': cert.get('positivstellensatz', {}).get('degree'),
                        'cert_file': fn, 'how': how, 'images_blocked': nimg, 'iteration': it,
                        'seconds': round(time.time() - t1, 1)}
                state['core_info'].append(info)
                entry['result'] = f'exact core {idx}'
                log(f'it {it}: candidate {len(S)} edges, {len(groups)} groups -> EXACT core {idx}: {len(C)} edges on '
                    f'{U.nparts(C)} settings, {cert["method"]}'
                    + (f' (mode {cert.get("mode")}, D={info["degree"]}{", phase-fixed" if info["phase_fix"] else ""})'
                       if cert['method'] == 'algebraic' else '')
                    + (' [distinct rays]' if info['distinct_rays'] else '')
                    + f'; {how}; {nimg} images; {time.time() - t1:.0f}s; SAT {tsat:.1f}s')
            else:
                Cn = cert          # numerical core (or None) returned in the cert slot
                num = {}
                ok3, c3, z3, Pc, parts = numtest(S, starts=4 * a.starts, seed0=90_000)
                num['real3_SMAX7'] = {'realizable': bool(ok3), 'residual2': float(c3)}
                if ok3:
                    num['real3_game'] = verify_game(z3, Pc, parts, groups, 'real3')
                if RR is not None:
                    ce, Pc2, parts2 = CG.compress(S)
                    okr, cr, zr = RR.test(ce, Pc2, pool, starts=96, m=m_region, mode='closed')
                    num['region'] = {'realizable': bool(okr), 'residual2': float(cr)}
                    if okr:
                        num['region_game'] = verify_game(zr, Pc2, parts2, groups, 'region')
                entry['numerics'] = num
                realizable = ok3 or num.get('region', {}).get('realizable', False)
                if realizable:
                    games = [num[k]['survivors'] for k in ('real3_game', 'region_game') if k in num]
                    state['realizable'].append({'it': it, 'candidate': U.edges_json(S), 'groups': groups,
                                                'numerics': num})
                    log(f'it {it}: candidate {len(S)} edges NUMERICALLY REALIZABLE; classical survivors {games}')
                    if any(s == 0 for s in games):
                        state['result'] = 'GAME FOUND (numerical; verify)'
                        entry['result'] = 'game'
                        state['log'].append(entry)
                        save()
                        log('GAME FOUND')
                        break
                    blocked = S
                    reason = 'realizable but not a game'
                else:
                    blocked = Cn if Cn is not None else S
                    reason = 'no exact certificate found; numerically unrealizable'
                k = len(state['provisional'])
                nimg = block_prov(blocked)
                pr = {'index': k, 'iteration': it, 'reason': reason, 'blocked': U.edges_json(blocked),
                      'candidate': U.edges_json(S), 'groups': groups, 'numerics': num, 'images': nimg}
                state['provisional'].append(pr)
                with open(os.path.join(pdir, f'{a.tag}_prov{k:03d}.json'), 'w') as f:
                    json.dump(pr, f)
                entry['result'] = f'provisional {k}'
                log(f'it {it}: candidate {len(S)} edges: NO exact sub-core ({reason}); provisional block {k} '
                    f'({len(blocked)} edges, {nimg} images); numerics {json.dumps({kk: vv for kk, vv in num.items() if not kk.endswith("game")})}')
            state['log'].append(entry)
            save()
            it += 1
    state['elapsed_seconds'] = round(time.time() - T0, 1)
    save()
    log(f'done: result {state["result"]}; {len(state["cores"])} exact cores, {len(state["provisional"])} provisional')


if __name__ == '__main__':
    main()
