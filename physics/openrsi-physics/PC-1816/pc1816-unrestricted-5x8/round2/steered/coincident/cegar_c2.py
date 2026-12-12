#!/usr/bin/env python3
"""Coincident-ray model, exact-only loop with optional branch and lazy blocking (track M2).

Formula = cmodel.build(P, B, coinc=True, tri_extra=True, general_t3=True)
        + [--branch c00c10]  the unit clause c((0,0),(1,0)) and lex-leader clauses (nonmax/symbreak.py
          encoding, edge-variable order) for generators of the STABILIZER of that pair; this is the
          branch "at least one coincidence": any solution with a coincidence can be relabelled so
          that c((0,0),(1,0)) holds, because the full formula is relabelling-invariant
        + [default] lex-leader clauses for the full group (as nonmax/symbreak.py)
        + blocked cores: cores with at most --lazy-above images are blocked under every relabelling;
          larger ones lazily (only images met in SAT models are added; sound because the formula
          with ALL images is invariant and contains the lazy formula).
Cores: exact combinatorial certificates (cclosure, re-checked by check_coinc.py) of partial
assignments (E, C, N); preload: --preload-b2 (25 edge-only B2 cores, re-checked).
usage: cegar_c2.py --P 5 --B 8 --branch c00c10 --state S.json --cert-dir D [--preload-b2] [--time-limit T]
"""
import argparse
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cmodel as M          # noqa: E402
import cclosure as CC       # noqa: E402
import check_coinc as CK    # noqa: E402

T0 = time.time()


def log(msg):
    print(f'[{time.time() - T0:7.1f}s] {msg}', flush=True)


def pj(p):
    return [list(p[0]), list(p[1])]


def core_json(core):
    return {k: [pj(p) for p in core[k]] for k in ('E', 'C', 'N')}


def core_from_json(cj):
    return {k: [M.vk(tuple(p[0]), tuple(p[1])) for p in cj[k]] for k in ('E', 'C', 'N')}


def stabilizer_generators(P):
    gens = [{(0, 1): (0, 2), (0, 2): (0, 1)}, {(1, 1): (1, 2), (1, 2): (1, 1)},
            {(0, i): (1, i) for i in range(3)} | {(1, i): (0, i) for i in range(3)}]
    for x in range(2, P):
        for i in range(2):
            gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
    for x in range(2, P - 1):
        m = {}
        for i in range(3):
            m[(x, i)] = (x + 1, i)
            m[(x + 1, i)] = (x, i)
        gens.append(m)
    return gens


def full_generators(P):
    gens = []
    for x in range(P):
        for i in range(2):
            gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
    for x in range(P - 1):
        m = {}
        for i in range(3):
            m[(x, i)] = (x + 1, i)
            m[(x + 1, i)] = (x, i)
        gens.append(m)
    return gens


def lex_for(P, pool, gens, tag):
    sys.path.insert(0, os.path.join(CC.ROOT, 'nonmax'))
    import symbreak
    V = M.verts(P)
    order = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    ev = lambda u, v: pool.id(('e',) + M.vk(u, v))
    xs = [ev(u, v) for u, v in order]
    out = []
    for k, m in enumerate(gens):
        s = lambda w: m.get(w, w)
        ys = [ev(s(u), s(v)) for u, v in order]
        out += symbreak.lex_leq(xs, ys, pool, (tag, k))
    return out


def n_images(core, P):
    k = len({w[0] for key in ('E', 'C', 'N') for p in core[key] for w in p})
    n = 1
    for j in range(k):
        n *= (P - j) * 6
    return n


class Embed:
    """Find a relabelled image of a core (E, C, N) inside a full assignment (E, C; N = complement of C)."""

    def __init__(self, core):
        self.lits = [('E', p) for p in core['E']] + [('C', p) for p in core['C']] + [('N', p) for p in core['N']]
        vs = sorted({w for _, p in self.lits for w in p})
        nb = {v: [] for v in vs}
        for kind, (a, b) in self.lits:
            nb[a].append((kind, b))
            nb[b].append((kind, a))
        order, placed = [], set()
        while len(order) < len(vs):
            v = max((w for w in vs if w not in placed),
                    key=lambda q: (sum(1 for _, r in nb[q] if r in placed), len(nb[q]), [-q[0], -q[1]]))
            order.append(v)
            placed.add(v)
        self.order = order
        pos = {v: k for k, v in enumerate(order)}
        self.back = [[(kind, r) for kind, r in nb[v] if pos[r] < k] for k, v in enumerate(order)]

    def find(self, P, Eset, Cset):
        order, back = self.order, self.back
        vm, sm, used, sused = {}, {}, set(), set()

        def ok(kind, a, b):
            p = frozenset((a, b))
            if kind == 'E':
                return p in Eset
            if kind == 'C':
                return p in Cset
            return a[0] != b[0] and p not in Cset

        def rec(k):
            if k == len(order):
                return True
            c = order[k]
            if c[0] in sm:
                cands = [(sm[c[0]], i) for i in range(3)]
            else:
                cands = [(x, i) for x in range(P) if x not in sused for i in range(3)]
            for t in cands:
                if t in used:
                    continue
                if all(ok(kind, t, vm[r]) for kind, r in back[k]):
                    vm[c] = t
                    used.add(t)
                    new = c[0] not in sm
                    if new:
                        sm[c[0]] = t[0]
                        sused.add(t[0])
                    if rec(k + 1):
                        return True
                    del vm[c]
                    used.discard(t)
                    if new:
                        del sm[c[0]]
                        sused.discard(t[0])
            return False

        if rec(0):
            return vm
        return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=5)
    ap.add_argument('--B', type=int, default=8)
    ap.add_argument('--branch', default='none', choices=['none', 'c00c10'])
    ap.add_argument('--state', required=True)
    ap.add_argument('--cert-dir', required=True)
    ap.add_argument('--preload-b2', action='store_true')
    ap.add_argument('--lazy-above', type=int, default=20000)
    ap.add_argument('--time-limit', type=float, default=3600)
    ap.add_argument('--solver', default='cadical195')
    ap.add_argument('--power-limit', type=int, default=4)
    ap.add_argument('--numerics', type=int, default=0, help='LM starts for candidates the closure cannot refute')
    ap.add_argument('--full-fallback', action='store_true', help='refute the full SAT model if the minimized cover fails')
    a = ap.parse_args()
    from pysat.solvers import Solver
    P, B = a.P, a.B
    os.makedirs(a.cert_dir, exist_ok=True)
    clauses, pool, info = M.build(P, B, coinc=True, tri_extra=True, general_t3=True)
    extra = []
    if a.branch == 'c00c10':
        extra.append([pool.id(('c',) + M.vk((0, 0), (1, 0)))])
        extra += lex_for(P, pool, stabilizer_generators(P), 'lexS')
    else:
        extra += lex_for(P, pool, full_generators(P), 'lexF')
    log(f'P={P} B={B} branch={a.branch}: base {len(clauses)}, extra {len(extra)}, vars {pool.top}')
    solver = Solver(name=a.solver, bootstrap_with=clauses + extra)
    state = {'P': P, 'B': B, 'branch': a.branch, 'lazy_above': a.lazy_above, 'cores': [], 'core_info': [],
             'open': [], 'result': None, 'log': [], 'lazy_added': 0, 'lazy_images': [], 'converted_open': []}
    if os.path.exists(a.state):
        old = json.load(open(a.state))
        for k in ('cores', 'core_info', 'open', 'log', 'lazy_added', 'lazy_images', 'converted_open'):
            state[k] = old.get(k, state[k])
    lazy = []
    acts = []
    stats = {'full_images': 0, 'lazy_cores': 0, 'lazy_rounds': 0, 'sat_time': 0.0, 'embed_time': 0.0}

    def block(core, act=None):
        if n_images(core, P) > a.lazy_above:
            lazy.append((Embed(core), core, act))
            cl = M.block_clause((frozenset(core['E']), frozenset(core['C']), frozenset(core['N'])), pool)
            solver.add_clause(([-act] if act else []) + cl)
            stats['lazy_cores'] += 1
            return 1
        n = 0
        for img in M.images(core, P):
            solver.add_clause(([-act] if act else []) + M.block_clause(img, pool))
            n += 1
        stats['full_images'] += n
        return n

    if a.preload_b2:
        sys.path.insert(0, CC.CERTIFY)
        import check_certificates as CKB1
        b2dir = os.path.join(CC.ROOT, 'attack', 'exact', 'cegar4x11')
        st2 = json.load(open(os.path.join(b2dir, 'state_fresh.json')))
        for k, inf in enumerate(st2['core_info']):
            cert = json.load(open(os.path.join(b2dir, 'certificates', inf['cert_file'])))
            CKB1.check_certificate(cert, {'B2': st2['cores']})
            core = {'E': [M.vk(tuple(p[0]), tuple(p[1])) for p in st2['cores'][k]], 'C': [], 'N': []}
            CK.check(cert, core)
            block(core)
        log(f'preloaded 25 B2 cores: {stats["full_images"]} full images, {stats["lazy_cores"]} lazy')
    for k, cj in enumerate(state['cores']):
        cert = json.load(open(os.path.join(a.cert_dir, state['core_info'][k]['cert_file'])))
        CK.check(cert, cj)
        block(core_from_json(cj))
    still_open = []
    converted = 0
    for o in state['open']:
        cert = None
        if a.full_fallback and o.get('Efull') is not None and not o.get('tried_full'):
            Cs = {frozenset(map(tuple, p)) for p in o['Cfull']}
            Nf = [p for p in info['cross'] if frozenset(p) not in Cs]
            Ef = sorted(M.vk(tuple(p[0]), tuple(p[1])) for p in o['Efull'])
            Cf = sorted(M.vk(tuple(p[0]), tuple(p[1])) for p in o['Cfull'])
            cert, used = CC.certify_comb(P, Ef, Cf, Nf, a.power_limit)
            o['tried_full'] = True
        if cert is not None:
            if how == 'minimized candidate':
                cert, used = CC.core_filter_full(P, ES, CS, NS, a.power_limit)
            else:
                cert, used = CC.core_filter_full(P, sorted(M.vk(*p) for p in Efull), sorted(M.vk(*p) for p in Cfull), NS, a.power_limit)
            idx = len(state['cores'])
            cj = core_json(used)
            cert = json.loads(json.dumps(cert))
            cert['source'] = {'core_index': idx, 'iteration': o['it'], 'converted_from_open': o['index']}
            CK.check(cert, cj)
            fn = f'core{idx:04d}.json'
            json.dump(cert, open(os.path.join(a.cert_dir, fn), 'w'))
            state['cores'].append(cj)
            block(used)
            nset = len({w[0] for k in ('E', 'C', 'N') for p in used[k] for w in p})
            state['core_info'].append({'cert_file': fn, 'E': len(used['E']), 'C': len(used['C']), 'N': len(used['N']),
                                       'settings': nset, 'images': n_images(used, P), 'lazy': n_images(used, P) > a.lazy_above,
                                       'contradiction': cert['contradiction']['rule'], 'it': o['it'],
                                       'how': f'full model of open candidate {o["index"]}'})
            converted += 1
            state.setdefault('converted_open', []).append(o)
        else:
            still_open.append(o)
    state['open'] = still_open
    for k, o in enumerate(state['open']):
        o['index'] = k
        act = pool.id(('prov', len(acts)))
        acts.append(act)
        block(core_from_json(o['blocked']), act)
    nre = 0
    for li in state.get('lazy_images', []):
        if li['act'] is not None:
            continue                       # provisional indices may have changed; re-found lazily if needed
        img = tuple(frozenset(M.vk(tuple(p[0]), tuple(p[1])) for p in S) for S in li['img'])
        solver.add_clause(M.block_clause(img, pool))
        nre += 1
    state['lazy_images'] = [li for li in state.get('lazy_images', []) if li['act'] is None]
    log(f'converted {converted} open candidates to exact cores; {len(state["open"])} remain provisional; '
        f're-added {nre} saved lazy images')
    if state['cores']:
        log(f'resumed {len(state["cores"])} cores')

    def save():
        tmp = a.state + '.tmp'
        state['stats'] = stats
        json.dump(state, open(tmp, 'w'))
        os.replace(tmp, a.state)

    it = len(state['log'])
    last_save = time.time()
    while True:
        if time.time() - T0 > a.time_limit:
            state['result'] = 'time limit'
            log('time limit')
            break
        ts = time.time()
        sat = solver.solve(assumptions=acts)
        tsat = time.time() - ts
        stats['sat_time'] += tsat
        if not sat:
            core = solver.get_core() or []
            used = sorted(set(core) & set(acts))
            state['result'] = 'UNSAT' if not used else 'UNSAT modulo provisional'
            log(f'{state["result"]} after {len(state["cores"])} exact cores; lazy rounds {stats["lazy_rounds"]}; SAT {tsat:.1f}s')
            break
        model = solver.get_model()
        Efull, Cfull, groups = M.decode(model, pool, info)
        Eset = {frozenset(p) for p in Efull}
        Cset = {frozenset(p) for p in Cfull}
        te = time.time()
        hit = None
        for emb, core, act in lazy:
            vm = emb.find(P, Eset, Cset)
            if vm is not None:
                f = lambda w: vm[w]
                img = (frozenset(M.vk(f(p[0]), f(p[1])) for p in core['E']),
                       frozenset(M.vk(f(p[0]), f(p[1])) for p in core['C']),
                       frozenset(M.vk(f(p[0]), f(p[1])) for p in core['N']))
                hit = (img, act)
                break
        stats['embed_time'] += time.time() - te
        if hit is not None:
            img, act = hit
            solver.add_clause(([-act] if act else []) + M.block_clause(img, pool))
            state.setdefault('lazy_images', []).append({'act': (acts.index(act) if act else None),
                                                        'img': [[pj(p) for p in sorted(S)] for S in img]})
            stats['lazy_rounds'] += 1
            state['lazy_added'] += 1
            if time.time() - last_save > 60:
                save()
                last_save = time.time()
            continue
        cfg = M.Config(P, Efull, Cfull)
        assert cfg.covers(groups), 'SAT model does not cover under the class semantics'
        ES, CS = M.minimize(P, Efull, Cfull, groups)
        NS = [p for p in info['cross'] if frozenset(p) not in Cset]
        t1 = time.time()
        cert, used = CC.certify_comb(P, ES, CS, NS, a.power_limit)
        how = 'minimized candidate'
        if cert is None and a.full_fallback:
            # the minimized cover is not refuted: refute the full SAT model instead (weaker but exact block)
            cert, used = CC.certify_comb(P, sorted(M.vk(*p) for p in Efull), sorted(M.vk(*p) for p in Cfull), NS, a.power_limit)
            how = 'full model (minimized candidate not refuted)'
        entry = {'it': it, 'sat_s': round(tsat, 2), 'E': len(ES), 'C': len(CS), 'Cfull': len(Cfull), 'groups': groups,
                 'cand': {'E': [pj(p) for p in ES], 'C': [pj(p) for p in CS]}, 'how': how if cert is not None else None}
        if cert is not None:
            if how == 'minimized candidate':
                cert, used = CC.core_filter_full(P, ES, CS, NS, a.power_limit)
            else:
                cert, used = CC.core_filter_full(P, sorted(M.vk(*p) for p in Efull), sorted(M.vk(*p) for p in Cfull), NS, a.power_limit)
            idx = len(state['cores'])
            cj = core_json(used)
            cert = json.loads(json.dumps(cert))
            cert['source'] = {'core_index': idx, 'iteration': it}
            CK.check(cert, cj)
            fn = f'core{idx:04d}.json'
            json.dump(cert, open(os.path.join(a.cert_dir, fn), 'w'))
            state['cores'].append(cj)
            n = block(used)
            nset = len({w[0] for k in ('E', 'C', 'N') for p in used[k] for w in p})
            state['core_info'].append({'cert_file': fn, 'E': len(used['E']), 'C': len(used['C']), 'N': len(used['N']),
                                       'settings': nset, 'images': n_images(used, P), 'lazy': n_images(used, P) > a.lazy_above,
                                       'contradiction': cert['contradiction']['rule'], 'it': it, 'how': how})
            entry['result'] = f'core {idx}'
            log(f'it {it}: cand E={len(ES)} C={len(CS)} (full C={len(Cfull)}) groups={len(groups)} -> core {idx}: '
                f'E={len(used["E"])} C={len(used["C"])} N={len(used["N"])} on {nset} settings, '
                f'{cert["contradiction"]["rule"]}, {"lazy" if n == 1 else str(n) + " images"}; '
                f'{time.time()-t1:.1f}s; SAT {tsat:.1f}s; lazy rounds {stats["lazy_rounds"]}')
        else:
            k = len(state['open'])
            blocked = {'E': ES, 'C': CS, 'N': NS}
            num = None
            if a.numerics:
                import creal2
                tn = time.time()
                okn, cn, zn, pbn = creal2.test(P, ES, CS, starts=a.numerics, seed0=1000 * it)
                num = {'realizable': bool(okn), 'residual2': float(cn), 'starts': a.numerics,
                       'seconds': round(time.time() - tn, 1), 'SMAX': creal2.real3.SMAX}
                if okn:
                    state['found'] = state.get('found', []) + [{'it': it, 'E': [pj(p) for p in ES], 'C': [pj(p) for p in CS],
                                                                 'groups': groups, 'z': [float(t) for t in zn]}]
                    log(f'it {it}: candidate NUMERICALLY REALIZABLE (residual^2 {cn:.1e}) -- stopping for verification')
                    state['result'] = 'numerically realizable candidate found'
                    save()
                    break
            act = pool.id(('prov', len(acts)))
            acts.append(act)
            block(blocked, act)
            state['open'].append({'index': k, 'it': it, 'blocked': core_json(blocked), 'groups': groups,
                                  'Efull': [pj(p) for p in Efull], 'Cfull': [pj(p) for p in Cfull], 'numerics': num})
            entry['result'] = f'open {k}'
            log(f'it {it}: cand E={len(ES)} C={len(CS)} groups={len(groups)}: closure FAILED -> provisional {k}'
                + (f'; numerics residual^2 {num["residual2"]:.1e} ({num["starts"]} starts, {num["seconds"]}s)' if num else ''))
        state['log'].append(entry)
        save()
        last_save = time.time()
        it += 1
    state['elapsed'] = round(time.time() - T0, 1)
    save()


if __name__ == '__main__':
    main()
