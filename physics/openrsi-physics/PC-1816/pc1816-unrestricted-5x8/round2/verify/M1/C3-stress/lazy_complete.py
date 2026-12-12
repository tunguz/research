#!/usr/bin/env python3
"""C3 stress test (verifier, track M1): lazy-COMPLETE re-solve of the exact and conditional 5xB formulas.

final_check.py (used by wrapup.sh) solves the formula once with only the lazily RECORDED images of
cores on > full_max settings; a SAT answer there does not show that some model avoids ALL relabelled
images of all blocked cores.  Here we iterate: solve, decode, search every model for images of every
lazily blocked core (exact cores and, in conditional mode, every active provisional core), add each
image found, and re-solve until either UNSAT or a model with no image of any core is found.
The final model is then re-checked with an independent brute-force embedding test (own code).

usage: lazy_complete.py STATE_JSON --mode exact|cond [--B 8] --out OUT.json
"""
import argparse
import itertools
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'

M1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
sys.path.insert(0, M1)
import m1util as U  # noqa: E402  (adds nonmax, certify, region to sys.path)


def brute_embeds(core, G_edges, P):
    """Independent check: does some injective setting map + outcome perms send every core edge into G?"""
    Gs = set(U.canon_edges(G_edges))
    core = U.canon_edges(core)
    parts = sorted({w[0] for e in core for w in e})
    perms = list(itertools.permutations(range(3)))
    for f in itertools.permutations(range(P), len(parts)):
        sig = dict(zip(parts, f))
        # backtrack over settings in order; check edges whose both ends are assigned
        assign = {}

        def ok_partial(done):
            for (u, v) in core:
                if u[0] in done and v[0] in done:
                    a = (sig[u[0]], assign[u[0]][u[1]])
                    b = (sig[v[0]], assign[v[0]][v[1]])
                    if (min(a, b), max(a, b)) not in Gs:
                        return False
            return True

        def rec(k, done):
            if k == len(parts):
                return True
            x = parts[k]
            for p in perms:
                assign[x] = p
                nd = done | {x}
                if ok_partial(nd) and rec(k + 1, nd):
                    return True
            del assign[x]
            return False

        if rec(0, frozenset()):
            return True
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--mode', choices=['exact', 'cond'], default='cond')
    ap.add_argument('--B', type=int, default=None)
    ap.add_argument('--cap', type=int, default=256)
    ap.add_argument('--max-iter', type=int, default=100000)
    ap.add_argument('--time-limit', type=float, default=1800)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    t0 = time.time()
    import final_check as FC
    import graph_sat as GS
    import cegar as CG
    from pysat.solvers import Solver
    st = json.load(open(a.state))
    if a.B is not None:
        st['B'] = a.B
    P, B = st['P'], st['B']
    prov = None
    if a.mode == 'cond':
        prov = [k for k, pr in enumerate(st['provisional']) if pr.get('superseded_by_exact') is None]
    cert_dir = os.path.join(M1, 'certificates')
    clauses, sections, ids = FC.build_formula(st, cert_dir, check=True, lex=True, provisional=prov)
    _, ids2, V, cross = GS.build(P, B, None, True, False)
    # sanity: base numbering identical
    for (u, v) in cross[:50]:
        assert ids.id(('e', min(u, v), max(u, v))) == ids2.id(('e', min(u, v), max(u, v)))

    def ev(u, v):
        u, v = CG.canon((tuple(u), tuple(v)))
        return ids.id(('e', u, v))

    lazy = []
    for k, C in enumerate(st['cores']):
        Ce = U.edges_from_json(C)
        if U.nparts(Ce) > st['full_max']:
            lazy.append(('exact', k, U.LazyCore(Ce, k), Ce))
    if prov is not None:
        for k in prov:
            Cb = U.edges_from_json(st['provisional'][k]['blocked'])
            if U.nparts(Cb) > st['full_max']:
                lazy.append(('prov', k, U.LazyCore(Cb, k), Cb))
    allcores = [('exact', k, U.edges_from_json(C)) for k, C in enumerate(st['cores'])]
    if prov is not None:
        allcores += [('prov', k, U.edges_from_json(st['provisional'][k]['blocked'])) for k in prov]
    print(f'[{time.time()-t0:6.1f}s] mode={a.mode} P={P} B={B} clauses={len(clauses)} sections={sections} '
          f'lazy cores={len(lazy)} all cores={len(allcores)}', flush=True)
    s = Solver(name='cadical195', bootstrap_with=clauses)
    it, added, res = 0, 0, None
    hist = []
    final = None
    while it < a.max_iter:
        if time.time() - t0 > a.time_limit:
            res = 'TIME LIMIT (undecided)'
            break
        it += 1
        ts = time.time()
        sat = s.solve()
        dt = time.time() - ts
        if not sat:
            res = 'UNSAT'
            print(f'[{time.time()-t0:6.1f}s] iter {it}: UNSAT after adding {added} images', flush=True)
            break
        edges, groups = GS.decode(s.get_model(), ids, V, cross)
        full = U.canon_edges(edges)
        gadj, gdeg = U.graph_index(full)
        hit = 0
        hit_by = {}
        for kind, k, lz, _ in lazy:
            for img, rl in lz.images(gadj, gdeg, cap=a.cap):
                imgc = U.canon_edges([tuple(map(tuple, e)) for e in img])
                s.add_clause([-ev(u, v) for u, v in imgc])
                hit += 1
                hit_by[f'{kind}{k}'] = hit_by.get(f'{kind}{k}', 0) + 1
        added += hit
        hist.append({'iter': it, 'sat_seconds': round(dt, 2), 'edges': len(full), 'hits': hit,
                     'hit_cores': len(hit_by)})
        if it <= 5 or it % 20 == 0 or hit == 0:
            print(f'[{time.time()-t0:6.1f}s] iter {it}: SAT ({dt:.1f}s), model {len(full)} edges, '
                  f'{len(groups)} groups, {hit} images hit ({len(hit_by)} cores)', flush=True)
        if hit == 0:
            res = 'SAT (no image of any blocked core in the model)'
            S = U.canon_edges(CG.minimize(edges, groups, P))
            assert CG.covers(S, groups, P)
            assert CG.covers(full, groups, P)
            # independent brute-force check: no core embeds in the full model graph
            tb = time.time()
            emb = [f'{kind}{k}' for kind, k, C in allcores if brute_embeds(C, full, P)]
            final = {'full_edges': U.edges_json(full), 'groups': groups, 'minimal_S': U.edges_json(S),
                     'brute_force_embedded_cores': emb, 'brute_seconds': round(time.time() - tb, 1)}
            print(f'[{time.time()-t0:6.1f}s] final model: {len(full)} edges, minimal cover {len(S)} edges, '
                  f'{len(groups)} groups; brute-force embedded cores: {emb}', flush=True)
            break
    out = {'state': a.state, 'mode': a.mode, 'P': P, 'B': B, 'result': res, 'iterations': it,
           'images_added': added, 'base_clauses': len(clauses), 'sections': sections,
           'lazy_cores': len(lazy), 'all_cores': len(allcores), 'seconds': round(time.time() - t0, 1),
           'history': hist, 'final': final}
    json.dump(out, open(a.out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('history', 'final', 'sections')}), flush=True)


if __name__ == '__main__':
    main()
