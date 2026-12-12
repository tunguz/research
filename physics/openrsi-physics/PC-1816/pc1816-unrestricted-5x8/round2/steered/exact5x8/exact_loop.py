#!/usr/bin/env python3
"""Track M1: exact-only counterexample-guided loop for the P x B steered-basis model.

Formula (all parts re-generated from the state file by final_check.py):
  * nonmax/graph_sat.py build(P, B, None, tri_extra=True, symbreak=False)   [model, rules 1-3]
  * nonmax/symbreak.py lex-leader clauses                                    [symmetry breaking]
  * closure_enc.py clauses (metric-power closure rules as CNF; every clause is an instance of a
    schema valid in every realization; generated uniformly, hence invariant under relabelling)
  * blocking clauses of EXACTLY CERTIFIED edge sets only: cores on <= --full-max settings are
    blocked under all relabellings (cegar.images); larger cores lazily, i.e. only the relabelled
    images actually met in a SAT model (each image recorded with its relabelling for the audit).
Provisional blocks (no exact certificate) carry activation literals and are switched on only
through solver assumptions, so they never enter the exact formula; temporary "diversity" clauses
used to draw several candidates per round are likewise guarded and then disabled for good.

Per SAT model: minimal covering edge set S (cegar.minimize) -> worker pipeline:
  1. combinatorial closure (B1 engine) on S -> combinatorial deletion filter;
  2. same with the distinct-ray assumption (the SAT model's own assumption);
  3. numerical test of S (real3, SMAX 7); a realizable S is verified as a game;
  4. numerical minimal core (deletion filter with real3) -> full B1 engine (algebraic);
  5. full engine on S -> deletion filter;
  6. alternative numerical cores.
Every certificate is re-checked with B1's standalone checker before its set is blocked.

usage: exact_loop.py --P 5 --B 8 --state state.json [--workers 4] [--time-limit SECONDS]
"""
import argparse
import json
import os
import random
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'

import m1util as U

T0 = time.time()


def log(msg):
    print(f'[{time.time() - T0:7.0f}s] {msg}', flush=True)


# ====================================================================== worker side
W = {}


def winit(P, smax, opts):
    U.init_worker(smax)
    W['P'] = P
    W['opts'] = opts


def w_comb(cand, distinct):
    import exact_engine as E
    c, _ = E.certify_combinatorial(W['P'], U.canon_edges(cand), distinct)
    return c


def w_comb_filter(cand, distinct):
    cur = U.canon_edges(cand)
    for e in list(cur):
        trial = [f for f in cur if f != e]
        if w_comb(trial, distinct) is not None:
            cur = trial
    return cur, w_comb(cur, distinct)


def w_full(cand, budget, allow_distinct):
    import exact_engine as E
    o = W['opts']
    return E.certify(W['P'], U.canon_edges(cand), allow_distinct=allow_distinct, max_D=o['max_D'],
                     budget=budget, time_limit=o['lp_time'], pf_max_D=o['pf_max_D'])


def w_numtest(cand, starts, seed0=0, stop_early=True):
    import numpy as np
    import cegar as CG
    import real3 as R3
    ce, Pc, parts = CG.compress(U.canon_edges(cand))
    best = (np.inf, None)
    for k in range(starts):
        c, z = R3.one_start((Pc, ce, seed0 + k, {}))
        if c < best[0]:
            best = (c, z)
        if stop_early and best[0] < R3.TOL:
            break
    return best[0] < R3.TOL, float(best[0]), best[1], Pc, parts


def w_numcore(cand, starts, order_seed=None):
    cur = U.canon_edges(cand)
    if order_seed is not None:
        random.Random(order_seed).shuffle(cur)
    k = 0
    while k < len(cur):
        trial = cur[:k] + cur[k + 1:]
        ok, c, z, _, _ = w_numtest(trial, starts, seed0=7000 + k)
        if not ok:
            cur = trial
        else:
            k += 1
    return U.canon_edges(cur)


def w_full_filter(cand, cert0, budget, allow_distinct, cap):
    cur, cert = U.canon_edges(cand), cert0
    t0 = time.time()
    for e in list(cur):
        if time.time() - t0 > cap:
            break
        trial = [f for f in cur if f != e]
        c = w_full(trial, budget, allow_distinct)
        if c is not None:
            cur, cert = trial, c
    return cur, cert


def wlog(msg):
    print(f'    [worker {os.getpid()} {time.strftime("%H:%M:%S")}] {msg}', flush=True)


def certify_candidate(job):
    """Return dict: status in {'exact', 'realizable', 'none'}.
    Lean pipeline: combinatorial (no / with distinct rays) -> numerical test -> numerical core ->
    full engine on the core -> [optional: full engine on the candidate] -> give up (provisional)."""
    S = U.canon_edges([tuple(map(tuple, e)) for e in job['S']])
    o = W['opts']
    att = []
    t = time.time()
    for distinct in (False, True):
        if distinct and not o['allow_distinct']:
            continue
        if w_comb(S, distinct) is not None:
            C, cert = w_comb_filter(S, distinct)
            att.append((f'comb filter distinct={distinct}', len(C), round(time.time() - t, 1)))
            wlog(f'job {job["id"]}: combinatorial core {len(C)} edges')
            return {'status': 'exact', 'core': U.edges_json(C), 'cert': cert,
                    'how': f'combinatorial deletion filter on candidate (distinct={distinct})', 'attempts': att,
                    'job': job['id']}
    att.append(('comb on candidate: none', round(time.time() - t, 1)))
    t = time.time()
    ok, c, z, Pc, parts = w_numtest(S, o['starts'], seed0=50_000)
    att.append(('numerical test of candidate', bool(ok), c, round(time.time() - t, 1)))
    if ok:
        wlog(f'job {job["id"]}: candidate numerically realizable (res2 {c:.1e})')
        return {'status': 'realizable', 'z': z.tolist(), 'Pc': Pc, 'parts': parts, 'res2': c, 'attempts': att,
                'job': job['id']}
    t = time.time()
    Cn = w_numcore(S, o['core_starts'])
    att.append(('numerical core', len(Cn), round(time.time() - t, 1)))
    wlog(f'job {job["id"]}: numerical core {len(Cn)} edges on {U.nparts(Cn)} settings ({time.time() - t:.0f}s)')
    t = time.time()
    okr, cr, _, _, _ = w_numtest(Cn, o['recheck_starts'], seed0=90_000)
    att.append(('recheck numerical core', bool(okr), cr, round(time.time() - t, 1)))
    if okr:
        t = time.time()
        Cn2 = w_numcore(S, 2 * o['core_starts'], order_seed=4242)
        okr2, cr2, _, _, _ = w_numtest(Cn2, 2 * o['recheck_starts'], seed0=95_000)
        att.append(('second numerical core after failed recheck', len(Cn2), bool(okr2), round(time.time() - t, 1)))
        if okr2:
            wlog(f'job {job["id"]}: numerical cores realizable on recheck; provisional block of the candidate')
            Cn, cr = S, None
        else:
            wlog(f'job {job["id"]}: second numerical core {len(Cn2)} edges confirmed')
            Cn, cr = Cn2, cr2
    if o['skip_engine']:
        wlog(f'job {job["id"]}: engine skipped; provisional')
        return {'status': 'none', 'numcore': U.edges_json(Cn), 'attempts': att, 'job': job['id'],
                'numcore_res2': cr}
    t = time.time()
    cert = w_full(Cn, o['budget'], o['allow_distinct'])
    att.append(('full engine on numerical core', cert is not None, round(time.time() - t, 1)))
    if cert is not None:
        wlog(f'job {job["id"]}: core certified ({cert["method"]}, {time.time() - t:.0f}s)')
        return {'status': 'exact', 'core': U.edges_json(Cn), 'cert': cert, 'how': 'numerical core, full engine',
                'attempts': att, 'job': job['id']}
    if o['try_candidate']:
        t = time.time()
        cert = w_full(S, o['budget2'], o['allow_distinct'])
        att.append(('full engine on candidate', cert is not None, round(time.time() - t, 1)))
        if cert is not None:
            t = time.time()
            if cert['method'] == 'combinatorial':
                C, cert2 = w_comb_filter(S, bool(cert['assumptions'].get('distinct_rays')))
            else:
                C, cert2 = w_full_filter(S, cert, o['filter_budget'], o['allow_distinct'], o['filter_cap'])
            att.append(('deletion filter on candidate', len(C), round(time.time() - t, 1)))
            wlog(f'job {job["id"]}: candidate certified, filtered to {len(C)} edges')
            return {'status': 'exact', 'core': U.edges_json(C), 'cert': cert2,
                    'how': 'whole candidate, full engine + deletion filter', 'attempts': att, 'job': job['id']}
    wlog(f'job {job["id"]}: no exact certificate ({time.time() - t:.0f}s); provisional')
    return {'status': 'none', 'numcore': U.edges_json(Cn), 'attempts': att, 'job': job['id'], 'numcore_res2': cr}


# ====================================================================== main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=5)
    ap.add_argument('--B', type=int, default=8)
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--per-round', type=int, default=4, help='candidates drawn per round')
    ap.add_argument('--starts', type=int, default=12, help='LM starts for the candidate realizability test')
    ap.add_argument('--core-starts', type=int, default=6, help='LM starts per test in the numerical deletion filter')
    ap.add_argument('--try-candidate', action='store_true', help='also run the full engine on the whole candidate')
    ap.add_argument('--recheck-starts', type=int, default=24, help='LM starts to re-confirm a numerical core')
    ap.add_argument('--skip-engine', action='store_true', help='no algebraic engine in the loop (provisional only)')
    ap.add_argument('--budget', type=float, default=90.0)
    ap.add_argument('--budget2', type=float, default=60.0)
    ap.add_argument('--lp-time', type=float, default=40.0)
    ap.add_argument('--max-D', type=int, default=8)
    ap.add_argument('--pf-max-D', type=int, default=10)
    ap.add_argument('--alt-cores', type=int, default=2)
    ap.add_argument('--filter-cap', type=float, default=300.0)
    ap.add_argument('--filter-budget', type=float, default=20.0)
    ap.add_argument('--full-max', type=int, default=3, help='cores on <= this many settings: all images')
    ap.add_argument('--lazy-cap', type=int, default=64, help='images per lazy core per model')
    ap.add_argument('--L', type=int, default=3)
    ap.add_argument('--PM', type=int, default=2)
    ap.add_argument('--PJ', type=int, default=2)
    ap.add_argument('--distinct', action='store_true', help='distinct-ray schemas in the closure CNF')
    ap.add_argument('--allow-distinct', action='store_true', help='engine may use the distinct-ray assumption')
    ap.add_argument('--time-limit', type=float, default=3600.0)
    ap.add_argument('--tag', default='M1')
    ap.add_argument('--state', required=True)
    ap.add_argument('--cert-dir', default=os.path.join(U.HERE, 'certificates'))
    ap.add_argument('--solver', default='cadical195')
    a = ap.parse_args()

    import numpy as np
    from multiprocessing import get_context
    from pysat.solvers import Solver
    import graph_sat as GS
    import symbreak
    import cegar as CG
    import real3 as R3
    import realize as R1
    import check_certificates as CK
    import closure_enc as CE
    try:
        import region_real as RR
    except Exception:
        RR = None
    U.set_parent_smax()
    P, B = a.P, a.B
    m_region = P + B
    os.makedirs(a.cert_dir, exist_ok=True)

    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    solver = Solver(name=a.solver, bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))

    for c in symbreak.clauses(P, ev, ids):
        solver.add_clause(c)
    enc = CE.Enc(P, ev, ids, a.L, a.PM, a.PJ, distinct=a.distinct)
    ncl = 0
    for k, v in enc.clauses().items():
        for c in v:
            solver.add_clause(c)
            ncl += 1
    log(f'P={P} B={B}: base {len(cnf.clauses)} + lex + closure {ncl} clauses (L={a.L} PM={a.PM} PJ={a.PJ} '
        f'distinct={a.distinct}); vars {ids.top}')

    state = {'P': P, 'B': B, 'tag': a.tag,
             'model': 'nonmax/graph_sat.py build(P,B,None,tri_extra=True,symbreak=False) + nonmax/symbreak.py lex',
             'closure': {'L': a.L, 'PM': a.PM, 'PJ': a.PJ, 'distinct': a.distinct},
             'full_max': a.full_max, 'allow_distinct_engine': a.allow_distinct,
             'cores': [], 'core_info': [], 'lazy_images': [], 'provisional': [], 'prov_lazy_images': [], 'realizable': [],
             'rounds': [], 'result': None}
    lazy = []

    def block_full(C):
        n = 0
        for img in CG.images(C, P):
            solver.add_clause([-ev(u, v) for u, v in img])
            n += 1
        return n

    def add_lazy_image(core_idx, img, rl):
        solver.add_clause([-ev(u, v) for u, v in img])
        state['lazy_images'].append({'core': core_idx, 'edges': U.edges_json(img), 'relabel': rl})

    def register(C, idx):
        if U.nparts(C) <= a.full_max:
            return block_full(C), 'full'
        lz = U.LazyCore(C, idx)
        lazy.append(lz)
        ident = {'settings': {str(x): x for x in sorted({w[0] for e in C for w in e})},
                 'outcomes': {str(x): [0, 1, 2] for x in sorted({w[0] for e in C for w in e})}}
        add_lazy_image(idx, C, ident)
        return 1, 'lazy'

    acts = []
    plazy = []          # (LazyCore, activation literal) of provisional cores on > full_max settings

    def block_prov(Cb, active=True):
        act = ids.id(('prov', len(acts)))
        if not active:                       # superseded by an exact core: keep the index, add nothing
            acts.append(act)
            return
        if U.nparts(Cb) <= a.full_max:
            for img in CG.images(Cb, P):
                solver.add_clause([-act] + [-ev(u, v) for u, v in img])
        else:
            solver.add_clause([-act] + [-ev(u, v) for u, v in U.canon_edges(Cb)])
            plazy.append((U.LazyCore(Cb, len(acts)), act))
        acts.append(act)

    if os.path.exists(a.state):
        old = json.load(open(a.state))
        for key in ('cores', 'core_info', 'provisional', 'realizable', 'rounds'):
            state[key] = old.get(key, [])
        # promotion: provisional cores certified offline (certify_prov.py) become exact cores
        old_lazy = list(old.get('lazy_images', []))
        old_plazy = []
        pdir = os.path.join(a.cert_dir, 'prov_certs')
        for k, pr in enumerate(state['provisional']):
            fn = os.path.join(pdir, f'MP_core{k:04d}.json')
            if pr.get('superseded_by_exact') is None and os.path.exists(fn):
                cert = json.load(open(fn))
                CK.check_certificate(cert, {'MP': [pp['blocked'] for pp in state['provisional']]})
                idx = len(state['cores'])
                cert['source'] = {'tag': a.tag, 'core_index': idx, 'how': f'provisional {k} certified offline'}
                state['cores'].append(pr['blocked'])
                CK.check_certificate(cert, {a.tag: state['cores']})
                cfn = f'{a.tag}_core{idx:04d}.json'
                with open(os.path.join(a.cert_dir, cfn), 'w') as f:
                    json.dump(cert, f)
                Cp = U.edges_from_json(pr['blocked'])
                state['core_info'].append({'core_index': idx, 'edges': len(Cp), 'settings': U.nparts(Cp),
                                           'method': cert['method'],
                                           'distinct_rays': bool(cert['assumptions'].get('distinct_rays')),
                                           'mode': cert.get('mode'), 'phase_fix': bool(cert.get('phase_fix', False)),
                                           'degree': cert.get('positivstellensatz', {}).get('degree'),
                                           'cert_file': cfn, 'how': f'provisional {k} certified offline',
                                           'blocking': 'full' if U.nparts(Cp) <= a.full_max else 'lazy',
                                           'round': None})
                pr['superseded_by_exact'] = idx
                if U.nparts(Cp) > a.full_max:
                    ident = {'settings': {str(x): x for x in sorted({w[0] for e in Cp for w in e})},
                             'outcomes': {str(x): [0, 1, 2] for x in sorted({w[0] for e in Cp for w in e})}}
                    old_lazy.append({'core': idx, 'edges': U.edges_json(Cp), 'relabel': ident})
                log(f'promoted provisional {k} to exact core {idx} ({cert["method"]})')
        sup = {k: pr['superseded_by_exact'] for k, pr in enumerate(state['provisional'])
               if pr.get('superseded_by_exact') is not None}
        for li in old.get('prov_lazy_images', []):
            if li['prov'] in sup:
                old_lazy.append({'core': sup[li['prov']], 'edges': li['edges'], 'relabel': li['relabel']})
            else:
                old_plazy.append(li)
        old['lazy_images'] = old_lazy
        old['prov_lazy_images'] = old_plazy
        for k, C in enumerate(state['cores']):
            cert = json.load(open(os.path.join(a.cert_dir, state['core_info'][k]['cert_file'])))
            CK.check_certificate(cert, {a.tag: state['cores']})
            Ce = U.edges_from_json(C)
            if U.nparts(Ce) <= a.full_max:
                block_full(Ce)
            else:
                lazy.append(U.LazyCore(Ce, k))
        for li in old.get('lazy_images', []):
            img = U.edges_from_json(li['edges'])
            assert U.apply_relabel(U.edges_from_json(state['cores'][li['core']]), li['relabel']) == img
            add_lazy_image(li['core'], img, li['relabel'])
        for pr in state['provisional']:
            block_prov(U.edges_from_json(pr['blocked']), active=pr.get('superseded_by_exact') is None)
        for li in old.get('prov_lazy_images', []):
            img = U.edges_from_json(li['edges'])
            assert U.apply_relabel(U.edges_from_json(state['provisional'][li['prov']]['blocked']), li['relabel']) == img
            solver.add_clause([-acts[li['prov']]] + [-ev(u, v) for u, v in img])
            state['prov_lazy_images'].append(li)
        log(f'resumed: {len(state["cores"])} exact cores (certificates re-checked), '
            f'{len(state["lazy_images"])} lazy images, {len(state["provisional"])} provisional')

    def save():
        tmp = a.state + '.tmp'
        with open(tmp, 'w') as f:
            json.dump(state, f)
        os.replace(tmp, a.state)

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
                'min_nonzero_prob': float(minnz), 'g': [float(x) for x in g]}

    stats = {'sat_calls': 0, 'sat_time': 0.0, 'lazy_hits': 0, 'lazy_time': 0.0, 'cert_time': 0.0}
    opts = {'starts': a.starts, 'core_starts': a.core_starts, 'try_candidate': a.try_candidate,
            'recheck_starts': a.recheck_starts, 'skip_engine': a.skip_engine, 'budget': a.budget, 'budget2': a.budget2, 'lp_time': a.lp_time,
            'max_D': a.max_D, 'pf_max_D': a.pf_max_D, 'alt_cores': a.alt_cores, 'filter_cap': a.filter_cap,
            'filter_budget': a.filter_budget, 'allow_distinct': a.allow_distinct}
    ctx = get_context('spawn')
    tmp_round = [0]
    with ctx.Pool(a.workers, initializer=winit, initargs=(P, U.SMAX_NUM, opts)) as pool:
        rnd = len(state['rounds'])
        while True:
            if time.time() - T0 > a.time_limit:
                state['result'] = 'time limit'
                log('time limit reached; stopping')
                break
            # ---- draw up to per-round candidates (temporary diversity clauses are guarded)
            tact = ids.id(('tmp', tmp_round[0]))
            tmp_round[0] += 1
            cands = []
            unsat_main = False
            while len(cands) < a.per_round:
                assume = acts + ([tact] if cands else [])
                ts = time.time()
                sat = solver.solve(assumptions=assume)
                stats['sat_calls'] += 1
                stats['sat_time'] += time.time() - ts
                if not sat:
                    if not cands:
                        unsat_main = True
                    break
                edges, groups = GS.decode(solver.get_model(), ids, V, cross)
                full = U.canon_edges(edges)
                # lazy images inside the full model graph
                tl = time.time()
                gadj, gdeg = U.graph_index(full)
                hit = 0
                for lz in lazy:
                    for img, rl in lz.images(gadj, gdeg, cap=a.lazy_cap):
                        add_lazy_image(lz.idx, U.canon_edges([tuple(map(tuple, e)) for e in img]), rl)
                        hit += 1
                phit = 0
                for lz, act in plazy:
                    for img, rl in lz.images(gadj, gdeg, cap=a.lazy_cap):
                        imgc = U.canon_edges([tuple(map(tuple, e)) for e in img])
                        solver.add_clause([-act] + [-ev(u, v) for u, v in imgc])
                        state['prov_lazy_images'].append({'prov': lz.idx, 'edges': U.edges_json(imgc), 'relabel': rl})
                        phit += 1
                stats['lazy_time'] += time.time() - tl
                if hit or phit:
                    stats['lazy_hits'] += hit
                    stats['prov_lazy_hits'] = stats.get('prov_lazy_hits', 0) + phit
                    continue
                S = U.canon_edges(CG.minimize(edges, groups, P))
                assert CG.covers(S, groups, P)
                cands.append({'id': len(cands), 'S': U.edges_json(S), 'groups': groups, 'full': U.edges_json(full)})
                solver.add_clause([-tact] + [-ev(u, v) for u, v in S])
            solver.add_clause([-tact])          # disable this round's diversity clauses for good
            if unsat_main:
                core = solver.get_core()
                used = sorted(set(core or []) & set(acts))
                if not used:
                    state['result'] = 'UNSAT'
                    log(f'UNSAT after {len(state["cores"])} exact cores, {len(state["lazy_images"])} lazy images; '
                        f'no provisional block used ({len(acts)} active)')
                else:
                    state['result'] = 'UNSAT modulo provisional'
                    state['provisional_used'] = [acts.index(x) for x in used]
                    log(f'UNSAT only with provisional blocks {state["provisional_used"]}')
                break
            if not cands:
                continue
            tc = time.time()
            results = pool.map(certify_candidate, [{'id': c['id'], 'S': c['S']} for c in cands])
            stats['cert_time'] += time.time() - tc
            rec = {'round': rnd, 'candidates': [], 'seconds': round(time.time() - tc, 1)}
            for cand, res in zip(cands, results):
                S = U.edges_from_json(cand['S'])
                entry = {'candidate_edges': len(S), 'groups': cand['groups'], 'status': res['status'],
                         'attempts': res['attempts']}
                if res['status'] == 'exact':
                    C = U.edges_from_json(res['core'])
                    assert set(C) <= set(S)
                    idx = len(state['cores'])
                    cert = json.loads(json.dumps(res['cert']))
                    cert['source'] = {'tag': a.tag, 'core_index': idx, 'round': rnd, 'how': res['how']}
                    state['cores'].append(U.edges_json(C))
                    try:
                        CK.check_certificate(cert, {a.tag: state['cores']})
                    except Exception as ex:
                        state['cores'].pop()
                        log(f'round {rnd}: certificate FAILED the standalone checker ({ex}); not used')
                        entry['checker_failure'] = str(ex)
                        res['status'] = 'none'
                        res['numcore'] = U.edges_json(C)
                    else:
                        fn = f'{a.tag}_core{idx:04d}.json'
                        with open(os.path.join(a.cert_dir, fn), 'w') as f:
                            json.dump(cert, f)
                        nimg, kind = register(C, idx)
                        info = {'core_index': idx, 'edges': len(C), 'settings': U.nparts(C), 'method': cert['method'],
                                'distinct_rays': bool(cert['assumptions'].get('distinct_rays')),
                                'mode': cert.get('mode'), 'phase_fix': bool(cert.get('phase_fix', False)),
                                'degree': cert.get('positivstellensatz', {}).get('degree'), 'cert_file': fn,
                                'how': res['how'], 'blocking': kind, 'images_blocked': nimg, 'round': rnd}
                        state['core_info'].append(info)
                        entry['core'] = idx
                        log(f'round {rnd}: cand {len(S)} edges -> EXACT core {idx}: {len(C)} edges on {U.nparts(C)} '
                            f'settings, {cert["method"]}'
                            + (f' (mode {cert.get("mode")}, D={info["degree"]}{", pf" if info["phase_fix"] else ""})'
                               if cert['method'] == 'algebraic' else '')
                            + (' [distinct rays]' if info['distinct_rays'] else '') + f'; {res["how"]}; {kind} {nimg}')
                if res['status'] == 'realizable':
                    num = {'real3': {'res2': res['res2']}}
                    num['real3_game'] = verify_game(np.array(res['z']), res['Pc'], res['parts'], cand['groups'], 'real3')
                    state['realizable'].append({'round': rnd, 'candidate': cand['S'], 'groups': cand['groups'],
                                                'numerics': num})
                    log(f'round {rnd}: cand {len(S)} edges NUMERICALLY REALIZABLE; game check {num["real3_game"]}')
                    entry['numerics'] = num
                    if num['real3_game']['survivors'] == 0:
                        state['result'] = 'GAME FOUND (numerical; verify)'
                    block_prov(S)
                    state['provisional'].append({'index': len(acts) - 1, 'round': rnd, 'reason': 'realizable',
                                                 'blocked': cand['S'], 'candidate': cand['S']})
                elif res['status'] == 'none':
                    Cb = U.edges_from_json(res.get('numcore') or cand['S'])
                    num = {'note': 'numerically unrealizable (real3 SMAX 7); no exact certificate found'}
                    block_prov(Cb)
                    state['provisional'].append({'index': len(acts) - 1, 'round': rnd, 'numcore_res2': res.get('numcore_res2'),
                                                 'reason': 'no exact certificate', 'blocked': U.edges_json(Cb),
                                                 'candidate': cand['S'], 'groups': cand['groups'], 'numerics': num})
                    entry['numerics'] = num
                    log(f'round {rnd}: cand {len(S)} edges: NO exact sub-core; provisional block {len(acts) - 1} '
                        f'({len(Cb)} edges); region {num.get("region")}')
                rec['candidates'].append(entry)
            state['rounds'].append(rec)
            state['stats'] = {k: (round(v, 1) if isinstance(v, float) else v) for k, v in stats.items()}
            save()
            log(f'round {rnd} done in {rec["seconds"]}s; cores {len(state["cores"])}, lazy images '
                f'{len(state["lazy_images"])}, provisional {len(acts)}; stats {state["stats"]}')
            if state['result'] and state['result'].startswith('GAME'):
                log('GAME FOUND (numerical) -- stopping for verification')
                break
            rnd += 1
    state['elapsed_seconds'] = round(time.time() - T0, 1)
    state['stats'] = {k: (round(v, 1) if isinstance(v, float) else v) for k, v in stats.items()}
    save()
    log(f'done: result {state["result"]}; {len(state["cores"])} exact cores, {len(state["provisional"])} provisional')


if __name__ == '__main__':
    main()
