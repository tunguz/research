#!/usr/bin/env python3
"""Track A3: the 5x8 steered-basis SAT + realizability loop, resumed with two upgrades.

Model (unchanged, imported read-only from ../../../nonmax): graph_sat.build(P=5, B=8):
G-adjacency graph on Alice's 15 steered rays obeying rules 1-3 (C4-free, <= 2 neighbours
per setting, no hexagon; these assume globally distinct rays), steered-basis Bob groups
T1/T2/T3, at most B groups, every one of the 3^P Alice words excluded.  Lex-leader
symmetry breaking (symbreak.py) and lazy blocking of cores with many relabellings
(embed-based, as in nonmax/cegar.py) are kept.

Upgrades:
 (a) realizability is decided by track A2's region-exact realizer
     (../cores/region_real.py): the state ranges over the exact admissible Schmidt region
     s1 < s2 + s3, s1 <= 2 m s3 with m = |X| + |Y| = 13 (closed mode, coincident rays
     allowed, a realization counts only strictly inside the triangle condition);
 (b) Astra's exact metric-power checker (../../../followup/check_metric_power_cores.py,
     find_obstruction) is run first on every SAT proposal.  If it finds a contradiction,
     an exact core is extracted by a deletion filter that uses ONLY the exact checker, and
     no numerics are run.  find_obstruction is monotone in the edge set, so a proposal
     without a metric-power contradiction has no exactly certified subgraph either; its
     core is then extracted numerically.

Every learned core is recorded with kind 'exact' (metric-power contradiction, distinct
rays as in the model; 'exact_coincident' says whether it survives with coincident rays
allowed) or 'numerical' (least squared residual found over the region, an upper bound on
the true minimum; the core is blocked because no start reached < TOL strictly inside).

Preloaded blocking cores: preload_cores.json (archived cores that A2 confirmed
unrealizable over the region; see prep_preload.py).

Usage:
  python -B cegar5x8.py --state results/state.json --minutes 95 --workers 7
"""
import argparse
import itertools
import json
import os
import queue
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS',
           'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(2, os.path.join(ROOT, 'followup'))
sys.path.insert(3, os.path.join(ROOT, 'nonmax'))

import numpy as np  # noqa: E402
from multiprocessing import Pool  # noqa: E402

import region_real as RR  # noqa: E402   (track A2)
from check_metric_power_cores import find_obstruction  # noqa: E402   (Astra)
import cegar as CG  # noqa: E402   (archived: minimize, compress, images, canon)
import graph_sat as GS  # noqa: E402
import realize as R1  # noqa: E402
import symbreak  # noqa: E402
from lazyembed import LazyCore, graph_index  # noqa: E402


# ----------------------------------------------------------------------------------------
# embeddings of a core into a proposal (all of them, up to a cap)

def embed_all(core, graph, cap=24):
    """All images (as sorted edge tuples) of `core` inside `graph` under injective setting
    maps and outcome relabellings within settings (vertex maps within a setting are
    injective).  Adapted from nonmax/embed.py, enumerating instead of stopping at one."""
    gadj = {}
    for u, v in graph:
        gadj.setdefault(u, set()).add(v)
        gadj.setdefault(v, set()).add(u)
    cverts = sorted({w for e in core for w in e}, key=lambda w: -sum(1 for e in core if w in e))
    cadj = {}
    for u, v in core:
        cadj.setdefault(u, set()).add(v)
        cadj.setdefault(v, set()).add(u)
    gparts = sorted({w[0] for w in gadj})
    vm, pm, used = {}, {}, set()
    out = set()

    def rec(k):
        if len(out) >= cap:
            return
        if k == len(cverts):
            out.add(tuple(sorted(CG.canon((vm[u], vm[v])) for u, v in core)))
            return
        c = cverts[k]
        parts = [pm[c[0]]] if c[0] in pm else [p for p in gparts if p not in pm.values()]
        for p in parts:
            newpart = c[0] not in pm
            for i in range(3):
                t = (p, i)
                if t in used:
                    continue
                if not all((vm[d] in gadj.get(t, ())) for d in cadj[c] if d in vm):
                    continue
                vm[c] = t
                used.add(t)
                if newpart:
                    pm[c[0]] = p
                rec(k + 1)
                del vm[c]
                used.discard(t)
                if newpart:
                    del pm[c[0]]

    rec(0)
    return [list(img) for img in out]


# ----------------------------------------------------------------------------------------
# region-exact realizability test with bounded in-flight scheduling (early exit wastes at
# most one start per worker; region_real.test would keep running all queued starts)

class Tester:
    def __init__(self, pool, workers, m):
        self.pool, self.W, self.m = pool, workers, m
        self.ntests = 0
        self.nstarts = 0
        self.time = 0.0
        self.succ_at = []          # starts consumed when a realization was found

    def _run(self, fn, argss, stop):
        q = queue.Queue()
        it = iter(argss)
        inflight = 0
        results = []

        def submit():
            nonlocal inflight
            try:
                a = next(it)
            except StopIteration:
                return False
            self.pool.apply_async(fn, (a,), callback=q.put,
                                  error_callback=lambda e: q.put((np.inf, None, 0, -1)))
            inflight += 1
            return True

        for _ in range(self.W):
            if not submit():
                break
        done = False
        while inflight > 0:
            r = q.get()
            inflight -= 1
            results.append(r)
            if stop(r):
                done = True
                break
            submit()
        return results, done

    def test(self, edges, P, starts, nfev, polish, polish_nfev, seed0=0, tol=RR.TOL):
        """Returns dict: ok, cost, z, info (state at best point), first_success, nstarts."""
        t0 = time.time()
        edges = [tuple(map(tuple, e)) for e in edges]
        pb = RR.Problem(P, edges, self.m, 'closed')

        def good(c, z):
            return c < tol and z is not None and RR.interior(pb.state_info(z))

        jobs = ((P, edges, self.m, 'closed', seed0 + k, nfev, {}) for k in range(starts))
        res, done = self._run(RR.one_start, jobs, lambda r: good(r[0], r[1]))
        self.nstarts += len(res)
        res = [((r[0] if np.isfinite(r[0]) else np.inf),) + tuple(r[1:]) for r in res if r[1] is not None]
        res.sort(key=lambda r: r[0])
        best_c, best_z = (res[0][0], res[0][1]) if res else (np.inf, None)
        first = len(res) if done else None
        if done:
            self.succ_at.append(first)
        polished = 0
        if not done and polish > 0 and res:
            pj = [(P, edges, self.m, 'closed', r[1], polish_nfev, {}) for r in res[:polish]]
            pres, pdone = self._run(RR.polish_one, pj, lambda r: good(r[0], r[1]))
            polished = len(pres)
            for rr_ in pres:
                c, z = rr_[0], rr_[1]
                if z is not None and np.isfinite(c) and c < best_c:
                    best_c, best_z = c, z
        ok = good(best_c, best_z)
        if (not ok) and best_c < tol and best_z is not None:
            # sub-tol only on the excluded triangle edge: try to move strictly inside (A2 routine)
            rr = RR.interior_retry(P, edges, self.m, best_z, None, polish_nfev, tol)
            if rr is not None:
                ok = True
                best_c, best_z = rr
        self.ntests += 1
        dt = time.time() - t0
        self.time += dt
        info = pb.state_info(best_z) if best_z is not None else None
        return {'ok': bool(ok), 'cost': float(best_c), 'z': best_z, 'info': info, 'first_success': first,
                'nstarts': len(res), 'polished': polished, 'time': dt}


# ----------------------------------------------------------------------------------------

def nimages(C, P):
    n = 1
    parts = {u[0] for e in C for u in e}
    for k in range(len(parts)):
        n *= (P - k) * 6
    return n


def exact_core(edges, P, L, distinct=True):
    """Deletion filter using only the exact metric-power checker."""
    cur = list(edges)
    k = 0
    while k < len(cur):
        trial = cur[:k] + cur[k + 1:]
        if find_obstruction(P, trial, L, distinct) is not None:
            cur = trial
        else:
            k += 1
    return cur


def jsonable(ob):
    if ob is None:
        return None
    return {k: (list(v) if isinstance(v, tuple) else v) for k, v in ob.items()}


def numeric_core(edges, tester, a, seed_base, log):
    """Deletion filter with the region test: first whole settings (fewest edges first),
    then single edges.  Returns (core, number of tests)."""
    cur = list(edges)
    ntest = 0

    def unreal(trial, salt):
        nonlocal ntest
        ce, Pc, _ = CG.compress(trial)
        r = tester.test(ce, Pc, a.starts, a.nfev, a.polish, a.polish_nfev, seed0=seed_base + 1000 * salt)
        ntest += 1
        return not r['ok']

    salt = 0
    if a.setting_first:
        parts = sorted({u[0] for e in cur for u in e}, key=lambda x: sum(1 for e in cur if x in (e[0][0], e[1][0])))
        for x in parts:
            trial = [e for e in cur if x not in (e[0][0], e[1][0])]
            if not trial or len(trial) == len(cur):
                continue
            salt += 1
            if unreal(trial, salt):
                cur = trial
    k = 0
    while k < len(cur):
        trial = cur[:k] + cur[k + 1:]
        salt += 1
        if trial and unreal(trial, salt):
            cur = trial
        else:
            k += 1
    return cur, ntest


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
    return surv, maxz, minnz, U, lam, bob


def confirm_test(tester, cc, Pcc, a, seed0):
    """Two-stage confirmation: stage 1 (--confirm1 starts, light polish); if the least residual is
    below --deep-below or a realization is found, stage 2 with A2's standard budget (--confirm starts,
    --confirm-polish x --confirm-polish-nfev).  Returns the test dict with 'confirm_stage'."""
    r = tester.test(cc, Pcc, a.confirm1, a.confirm_nfev, a.confirm1_polish, a.confirm1_polish_nfev, seed0=seed0)
    r['confirm_stage'] = 1
    if r['ok'] or r['cost'] >= a.deep_below:
        return r
    r2 = tester.test(cc, Pcc, a.confirm, a.confirm_nfev, a.confirm_polish, a.confirm_polish_nfev,
                     seed0=seed0 + 50_000)
    if r2['ok'] or r2['cost'] < r['cost']:
        r = r2
    r['confirm_stage'] = 2
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=5)
    ap.add_argument('--B', type=int, default=8)
    ap.add_argument('--m', type=int, default=13)
    ap.add_argument('--workers', type=int, default=7)
    ap.add_argument('--starts', type=int, default=21)
    ap.add_argument('--nfev', type=int, default=1200)
    ap.add_argument('--polish', type=int, default=0)
    ap.add_argument('--polish-nfev', type=int, default=6000)
    ap.add_argument('--full-starts', type=int, default=42)
    ap.add_argument('--full-polish', type=int, default=3)
    ap.add_argument('--confirm1', type=int, default=84)
    ap.add_argument('--confirm1-polish', type=int, default=2)
    ap.add_argument('--confirm1-polish-nfev', type=int, default=10000)
    ap.add_argument('--deep-below', type=float, default=1e-13)
    ap.add_argument('--confirm', type=int, default=200)
    ap.add_argument('--confirm-nfev', type=int, default=1200)
    ap.add_argument('--confirm-polish', type=int, default=6)
    ap.add_argument('--confirm-polish-nfev', type=int, default=25000)
    ap.add_argument('--power-limit', type=int, default=6)
    ap.add_argument('--lazy-above', type=int, default=40000)
    ap.add_argument('--no-setting-first', dest='setting_first', action='store_false')
    ap.add_argument('--minutes', type=float, default=90.0)
    ap.add_argument('--max-iters', type=int, default=10 ** 9)
    ap.add_argument('--preload', default=os.path.join(HERE, 'preload_cores.json'))
    ap.add_argument('--state', required=True)
    ap.add_argument('--coincident', action='store_true',
                    help='exact oracle WITHOUT the distinct-ray assumption; preload only cores valid with '
                         'coincident rays (numerical, or exact with coincident rays allowed)')
    a = ap.parse_args()
    DIST = not a.coincident
    P, B = a.P, a.B
    T0 = time.time()

    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)

    def ev(u, v):
        u, v = CG.canon((u, v))
        return ids.id(('e', u, v))

    for c in symbreak.clauses(P, ev, ids):
        solver.add_clause(c)
    print(f'model P={P} B={B} m={a.m}: {ids.top} vars, {len(cnf.clauses)} clauses + lex; built in '
          f'{time.time()-T0:.1f}s', flush=True)

    lazy = []
    stats = {'eager_clauses': 0, 'lazy_cores': 0}

    def block(C):
        C = [tuple(map(tuple, e)) for e in C]
        n = nimages(C, P)
        if a.lazy_above and n > a.lazy_above:
            lazy.insert(0, LazyCore(C))          # newest first (move-to-front order)
            solver.add_clause([-ev(u, v) for u, v in C])
            stats['lazy_cores'] += 1
            return n, True
        imgs = CG.images(C, P)
        for img in imgs:
            solver.add_clause([-ev(u, v) for u, v in img])
        stats['eager_clauses'] += len(imgs)
        return len(imgs), False

    pre = json.load(open(a.preload))['cores']
    if a.coincident:
        pre = [c for c in pre if (not c['exact']) or c['exact_coincident']]
    for c in pre:
        block(c['edges'])
    state = {'cores': [], 'core_info': [], 'found': [], 'events': [], 'runs': []}
    if os.path.exists(a.state):
        state = json.load(open(a.state))
    for C in state['cores']:
        block(C)
    run = {'start': time.strftime('%Y-%m-%d %H:%M:%S'), 'args': vars(a), 'preloaded': len(pre),
           'reloaded_new_cores': len(state['cores'])}
    state['runs'].append(run)
    print(f'preloaded {len(pre)} archived cores ({sum(c["exact"] for c in pre)} exact), reloaded '
          f'{len(state["cores"])} cores from this track; eager clauses {stats["eager_clauses"]}, '
          f'lazy cores {len(lazy)}; setup {time.time()-T0:.1f}s', flush=True)

    def save():
        run['elapsed_s'] = time.time() - T0
        run['stats'] = dict(cnt)
        tmp = a.state + '.tmp'
        json.dump(state, open(tmp, 'w'), default=list)
        os.replace(tmp, a.state)

    cnt = {'iters': 0, 'sat_calls': 0, 'sat_time': 0.0, 'lazy_rounds': 0, 'lazy_clauses': 0,
           'exact_cores': 0, 'numerical_cores': 0, 'numeric_tests': 0, 'numeric_time': 0.0,
           'realizable': 0, 'recheck_overturned': 0, 'solution_only_blocks': 0, 'exact_time': 0.0,
           'lazy_check_time': 0.0}
    deadline = T0 + 60 * a.minutes
    t_loop = time.time()
    with Pool(a.workers) as pool:
        tester = Tester(pool, a.workers, a.m)
        it = sum((r.get('stats') or {}).get('iters', 0) for r in state['runs'][:-1])   # continue numbering
        while time.time() < deadline and it < a.max_iters:
            ts = time.time()
            sat = solver.solve()
            cnt['sat_calls'] += 1
            cnt['sat_time'] += time.time() - ts
            el = time.time() - T0
            if not sat:
                print(f'[{el:7.0f}s] UNSAT: no 5x8 steered-basis cover survives '
                      f'(new cores {len(state["cores"])}, solve {time.time()-ts:.1f}s)', flush=True)
                state['unsat'] = True
                state['events'].append({'t': el, 'event': 'UNSAT'})
                break
            edges, groups = GS.decode(solver.get_model(), ids, V, cross)
            edges = [tuple(map(tuple, e)) for e in CG.minimize(edges, groups, P)]
            # --- lazy cores: block every image met in this proposal
            # first lazy core with an image in this proposal: block all its images met (<= 24),
            # move it to the front (cores that hit often are checked first)
            hits = []
            tl = time.time()
            gi = graph_index(edges)
            for idx, LCo in enumerate(lazy):
                hits = LCo.images(*gi, cap=24)
                if hits:
                    lazy.insert(0, lazy.pop(idx))
                    break
            cnt['lazy_check_time'] += time.time() - tl
            if hits:
                for img in hits:
                    solver.add_clause([-ev(u, v) for u, v in img])
                cnt['lazy_rounds'] += 1
                cnt['lazy_clauses'] += len(hits)
                continue
            it += 1
            cnt['iters'] = it
            # --- (b) exact pre-filter
            te = time.time()
            ob = find_obstruction(P, edges, a.power_limit, DIST)
            if ob is not None:
                C = exact_core(edges, P, a.power_limit, DIST)
                obC = find_obstruction(P, C, a.power_limit, DIST)
                obc = find_obstruction(P, C, a.power_limit, False)
                n, lz = block(C)
                cnt['exact_cores'] += 1
                cnt['exact_time'] += time.time() - te
                info = {'it': it, 't': time.time() - T0, 'kind': 'exact', 'n_edges': len(C),
                        'settings_used': len({u[0] for e in C for u in e}), 'exact': True,
                        'exact_coincident': obc is not None, 'certificate': jsonable(obC),
                        'solution_edges': len(edges), 'groups': len(groups), 'n_images': n, 'lazy': lz,
                        'core_time': time.time() - te}
                state['cores'].append(C)
                state['core_info'].append(info)
                save()
                print(f'[{time.time()-T0:7.0f}s] it {it}: {len(edges)} edges {len(groups)} groups -> EXACT core '
                      f'{len(C)} edges on {info["settings_used"]} settings (rule {obC["rule"]}; coincident-rays '
                      f'cert {obc is not None}), {n} images{" lazy" if lz else ""}; cores {len(state["cores"])}',
                      flush=True)
                continue
            cnt['exact_time'] += time.time() - te
            # --- (a) region-exact numerics
            tn = time.time()
            nt0 = tester.ntests
            ce, Pc, parts = CG.compress(edges)
            r = tester.test(ce, Pc, a.full_starts, a.nfev, a.full_polish, a.polish_nfev, seed0=7_000_000 * it)
            if r['ok']:
                cnt['realizable'] += 1
                surv, maxz, minnz, U, lam, bob = verify(r['z'], Pc, parts, groups, P, a.m)
                desc = RR.Problem(Pc, ce, a.m).describe(r['z'], ce)
                print(f'[{time.time()-T0:7.0f}s] it {it}: REALIZABLE in region: {len(edges)} edges, {len(groups)} '
                      f'groups, classical survivors {len(surv)} (max zero {maxz:.1e}, min nonzero {minnz:.1e}); '
                      f'state {np.round(desc["amplitudes_s1_1"], 5)}', flush=True)
                state['found'].append({'it': it, 'edges': edges, 'groups': groups, 'z': r['z'].tolist(), 'Pc': Pc,
                                       'parts': parts, 'survivors': len(surv), 'max_zero': maxz,
                                       'min_nonzero': minnz, 'describe': desc})
                save()
                if len(surv) == 0:
                    print('GAME FOUND (numerical; verify independently)', flush=True)
                    state['events'].append({'t': time.time() - T0, 'event': 'GAME FOUND', 'it': it})
                    break
                # anomalous: realizable but the steered-basis game leaks words; block this edge set only
                solver.add_clause([-ev(u, v) for u, v in edges])
                cnt['solution_only_blocks'] += 1
                continue
            C, ntest = numeric_core(edges, tester, a, 7_000_000 * it + 1_000, None)
            cc, Pcc, _ = CG.compress(C)
            rc = confirm_test(tester, cc, Pcc, a, seed0=7_000_000 * it + 500_000)
            redo = False
            if rc['ok']:
                # deletion filter over-deleted (a realizable trial was missed): redo with the
                # confirmation budget on the whole proposal
                cnt['recheck_overturned'] += 1
                redo = True
                rf = tester.test(ce, Pc, a.confirm, a.confirm_nfev, a.confirm_polish, a.confirm_polish_nfev,
                                 seed0=7_000_000 * it + 600_000)
                if rf['ok']:
                    print(f'[{time.time()-T0:7.0f}s] it {it}: proposal realizable on recheck; verifying', flush=True)
                    cnt['realizable'] += 1
                    surv, maxz, minnz, U, lam, bob = verify(rf['z'], Pc, parts, groups, P, a.m)
                    desc = RR.Problem(Pc, ce, a.m).describe(rf['z'], ce)
                    state['found'].append({'it': it, 'edges': edges, 'groups': groups, 'z': rf['z'].tolist(),
                                           'Pc': Pc, 'parts': parts, 'survivors': len(surv), 'max_zero': maxz,
                                           'min_nonzero': minnz, 'describe': desc})
                    save()
                    print(f'   survivors {len(surv)}', flush=True)
                    if len(surv) == 0:
                        print('GAME FOUND (numerical; verify independently)', flush=True)
                        break
                    solver.add_clause([-ev(u, v) for u, v in edges])
                    cnt['solution_only_blocks'] += 1
                    continue

                class Strong:
                    pass
                sa = Strong()
                sa.starts, sa.nfev, sa.polish, sa.polish_nfev = 3 * a.starts, a.nfev, 2, a.polish_nfev
                sa.setting_first = a.setting_first
                C, ntest2 = numeric_core(edges, tester, sa, 7_000_000 * it + 2_000_000, None)
                ntest += ntest2
                cc, Pcc, _ = CG.compress(C)
                rc = confirm_test(tester, cc, Pcc, a, seed0=7_000_000 * it + 700_000)
                if rc['ok']:
                    # give up on a core: block the proposal itself (it was not realized with
                    # the confirmation budget, rf above)
                    C = list(edges)
                    cc, Pcc = ce, Pc
                    rc = rf
                    cnt['solution_only_blocks'] += 1
            # numerical core: blocked; exactness re-checked (monotonicity says it is not exact)
            obC = find_obstruction(P, C, a.power_limit, DIST)
            n, lz = block(C)
            cnt['numerical_cores'] += 1
            cnt['numeric_tests'] = tester.ntests
            cnt['numeric_time'] = tester.time
            inf = rc['info'] or {}
            info = {'it': it, 't': time.time() - T0, 'kind': 'exact' if obC is not None else 'numerical',
                    'n_edges': len(C), 'settings_used': len({u[0] for e in C for u in e}),
                    'exact': obC is not None, 'residual2': rc['cost'],
                    'state': inf.get('amplitudes_s1_1'), 'active': inf.get('active'),
                    'g2/g3': inf.get('g2/g3'), 'solution_edges': len(edges), 'groups': len(groups),
                    'n_images': n, 'lazy': lz, 'tests': tester.ntests - nt0, 'redo': redo,
                    'confirm_stage': rc.get('confirm_stage', 2),
                    'core_time': time.time() - tn, 'z_best': None if rc['z'] is None else rc['z'].tolist()}
            state['cores'].append(C)
            state['core_info'].append(info)
            save()
            print(f'[{time.time()-T0:7.0f}s] it {it}: {len(edges)} edges {len(groups)} groups -> numerical core '
                  f'{len(C)} edges on {info["settings_used"]} settings (min res^2 {rc["cost"]:.1e}, '
                  f's=(1,{(inf.get("amplitudes_s1_1") or [0, 0, 0])[1]:.3f},'
                  f'{(inf.get("amplitudes_s1_1") or [0, 0, 0])[2]:.4f}) {inf.get("active")}), '
                  f'{tester.ntests - nt0} tests {time.time()-tn:.0f}s{" REDO" if redo else ""}, '
                  f'{n} images{" lazy" if lz else ""}; cores {len(state["cores"])}', flush=True)
        else:
            print(f'[{time.time()-T0:7.0f}s] stopped (time/iteration limit); not converged; '
                  f'new cores {len(state["cores"])}', flush=True)
        cnt['numeric_tests'] = tester.ntests
        cnt['numeric_time'] = tester.time
        cnt['numeric_starts'] = tester.nstarts
        cnt['success_after_starts_hist'] = {str(k): tester.succ_at.count(k) for k in sorted(set(tester.succ_at))}
    save()
    print('stats', json.dumps(cnt), flush=True)


from pysat.solvers import Solver  # noqa: E402

if __name__ == '__main__':
    main()
