#!/usr/bin/env python3
"""Exact-only counterexample-guided loop for the COINCIDENT-RAY steered-basis model (track M2).

Formula: cmodel.build(P, B, coinc=True, tri_extra=True, general_t3=True) + lex-leader clauses on
the edge variables (nonmax/symbreak.py generators and encoding) + the full relabelling orbit of
every blocked core.  A core is a partial assignment (E edges, C coincidences, N non-coincidences)
with an exact combinatorial certificate (cclosure.certify_comb, re-checked by the standalone
check_coinc.py before it is used); its blocking clause is  OR not e  OR not c  OR c(N).
Optionally the 25 exactly certified edge-only cores of track B2 are preloaded (their certificates
use no distinct-ray assumption, so they are valid when rays coincide; each is re-checked with
B1's standalone checker first).

Each SAT model -> (E, C, groups) -> class-semantics check of coverage -> greedy minimization
(cmodel.minimize) -> closure with premises (E_S, C_S, N = every cross pair with c false in the
model) -> deletion filter (non-coincidences first).  Candidates the closure cannot refute are
recorded (state['open']) and blocked provisionally behind an activation literal that is only
switched on through assumptions, so the exact formula is never contaminated.

usage: cegar_c.py --P 4 --B 11 --state run.json --cert-dir certs/run [--preload-b2] [--time-limit S]
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cmodel as M          # noqa: E402
import cclosure as CC       # noqa: E402
import check_coinc as CK    # noqa: E402

ROOT = CC.ROOT
T0 = time.time()


def log(msg):
    print(f'[{time.time() - T0:7.1f}s] {msg}', flush=True)


def pj(p):
    return [list(p[0]), list(p[1])]


def core_json(core):
    return {k: [pj(p) for p in core[k]] for k in ('E', 'C', 'N')}


def core_from_json(cj):
    return {k: [M.vk(tuple(p[0]), tuple(p[1])) for p in cj[k]] for k in ('E', 'C', 'N')}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--state', required=True)
    ap.add_argument('--cert-dir', required=True)
    ap.add_argument('--preload-b2', action='store_true')
    ap.add_argument('--time-limit', type=float, default=3600)
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--no-filter', action='store_true')
    ap.add_argument('--power-limit', type=int, default=4)
    a = ap.parse_args()
    from pysat.solvers import Solver
    P, B = a.P, a.B
    os.makedirs(a.cert_dir, exist_ok=True)
    clauses, pool, info = M.build(P, B, coinc=True, tri_extra=True, general_t3=True)
    lex = M.lex_clauses(P, pool)
    log(f'base clauses {len(clauses)}, lex {len(lex)}, vars {pool.top}')
    solver = Solver(name=a.solver, bootstrap_with=clauses + lex)
    acts = []
    state = {'P': P, 'B': B, 'model': 'cmodel.build(P,B,coinc=True,tri_extra=True,general_t3=True) + lex',
             'preload_b2': a.preload_b2, 'cores': [], 'core_info': [], 'open': [], 'result': None, 'log': []}
    if os.path.exists(a.state):
        old = json.load(open(a.state))
        for k in ('cores', 'core_info', 'open', 'log'):
            state[k] = old.get(k, [])
    nimg_total = 0

    def block(core):
        n = 0
        for img in M.images(core, P):
            solver.add_clause(M.block_clause(img, pool))
            n += 1
        return n

    def block_prov(core):
        act = pool.id(('prov', len(acts)))
        n = 0
        for img in M.images(core, P):
            solver.add_clause([-act] + M.block_clause(img, pool))
            n += 1
        acts.append(act)
        return n

    pre = []
    if a.preload_b2:
        sys.path.insert(0, CC.CERTIFY)
        import check_certificates as CKB1
        b2dir = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11')
        st2 = json.load(open(os.path.join(b2dir, 'state_fresh.json')))
        for k, info2 in enumerate(st2['core_info']):
            cert = json.load(open(os.path.join(b2dir, 'certificates', info2['cert_file'])))
            CKB1.check_certificate(cert, {'B2': st2['cores']})
            assert not cert['assumptions'].get('distinct_rays')
            core = {'E': [M.vk(tuple(p[0]), tuple(p[1])) for p in st2['cores'][k]], 'C': [], 'N': []}
            pre.append(core)
            nimg_total += block(core)
        log(f'preloaded {len(pre)} B2 cores (certificates re-checked by check_certificates.py), {nimg_total} images')
    for k, cj in enumerate(state['cores']):
        cert = json.load(open(os.path.join(a.cert_dir, state['core_info'][k]['cert_file'])))
        CK.check(cert, cj)
        nimg_total += block(core_from_json(cj))
    for o in state['open']:
        block_prov(core_from_json(o['blocked']))
    if state['cores']:
        log(f'resumed {len(state["cores"])} cores, {len(state["open"])} provisional')

    def save():
        tmp = a.state + '.tmp'
        json.dump(state, open(tmp, 'w'))
        os.replace(tmp, a.state)

    it = len(state['log'])
    while True:
        if time.time() - T0 > a.time_limit:
            state['result'] = 'time limit'
            log('time limit')
            break
        ts = time.time()
        sat = solver.solve(assumptions=acts)
        tsat = time.time() - ts
        if not sat:
            core = solver.get_core() or []
            used = sorted(set(core) & set(acts))
            state['result'] = 'UNSAT' if not used else 'UNSAT modulo provisional'
            state['provisional_used'] = [acts.index(x) for x in used]
            log(f'{state["result"]} after {len(state["cores"])} exact cores (+{len(pre)} preloaded); '
                f'provisional used {state["provisional_used"]}; SAT {tsat:.1f}s')
            break
        Efull, Cfull, groups = M.decode(solver.get_model(), pool, info)
        cfg = M.Config(P, Efull, Cfull)
        assert cfg.covers(groups), 'SAT model does not cover under the class semantics'
        ES, CS = M.minimize(P, Efull, Cfull, groups)
        Cset = {M.vk(*p) for p in Cfull}
        NS = [p for p in info['cross'] if M.vk(*p) not in Cset]
        t1 = time.time()
        cert, used = CC.certify_comb(P, ES, CS, NS, a.power_limit)
        entry = {'it': it, 'sat_s': round(tsat, 2), 'E': len(ES), 'C': len(CS), 'Cfull': len(Cfull),
                 'groups': groups, 'cand': {'E': [pj(p) for p in ES], 'C': [pj(p) for p in CS]}}
        if cert is not None:
            if not a.no_filter:
                cert, used = CC.core_filter(P, used, a.power_limit)
            idx = len(state['cores'])
            cj = core_json(used)
            cert = json.loads(json.dumps(cert))
            cert['source'] = {'core_index': idx, 'iteration': it}
            CK.check(cert, cj)                      # standalone exact re-check before use
            fn = f'core{idx:04d}.json'
            json.dump(cert, open(os.path.join(a.cert_dir, fn), 'w'))
            state['cores'].append(cj)
            n = block(used)
            nimg_total += n
            nset = len({w[0] for k in ('E', 'C', 'N') for p in used[k] for w in p})
            state['core_info'].append({'cert_file': fn, 'E': len(used['E']), 'C': len(used['C']),
                                       'N': len(used['N']), 'settings': nset, 'images': n,
                                       'contradiction': cert['contradiction']['rule'], 'it': it})
            entry['result'] = f'core {idx}'
            log(f'it {it}: cand E={len(ES)} C={len(CS)} (full C={len(Cfull)}) groups={len(groups)} -> core {idx}: '
                f'E={len(used["E"])} C={len(used["C"])} N={len(used["N"])} on {nset} settings, '
                f'{cert["contradiction"]["rule"]}, {n} images; {time.time()-t1:.1f}s; SAT {tsat:.1f}s')
        else:
            k = len(state['open'])
            blocked = {'E': ES, 'C': CS, 'N': NS}
            n = block_prov(blocked)
            state['open'].append({'index': k, 'it': it, 'blocked': core_json(blocked), 'groups': groups,
                                  'Efull': [pj(p) for p in Efull], 'Cfull': [pj(p) for p in Cfull]})
            entry['result'] = f'open {k}'
            log(f'it {it}: cand E={len(ES)} C={len(CS)} groups={len(groups)}: closure FAILED -> provisional {k} ({n} images)')
        state['log'].append(entry)
        save()
        it += 1
    state['elapsed'] = round(time.time() - T0, 1)
    state['images_total'] = nimg_total
    save()


if __name__ == '__main__':
    main()
