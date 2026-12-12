#!/usr/bin/env python3
"""Positive controls from the 57-ray / 22-basis Eisenstein library (built by
attack/verify/C1/C1-a-stress/stress_check.build_library, imported read-only).  At G = I (maximally
entangled state, strictly inside the region) the G-adjacency graph of any choice of Alice bases is
their cross-setting Hermitian-orthogonality graph, so every such graph is realizable in the region.

mode exact : for EVERY k-subset (k = 3, 4, 5) of the 22 bases: find_obstruction(5, edges, 6,
             distinct=False) must return None (realizable, coincident rays allowed); and
             find_obstruction(..., distinct=True) must return None whenever the chosen bases share
             no ray.  Any hit = the exact pre-filter rejects a realizable graph (coverage gap).
mode real  : the 5-subsets with the most edges (with and without shared rays) are run through the
             region test with the loop's full-proposal budget (42 x 1200, polish 3 x 6000) and the
             deletion-filter budget (21 x 1200, no polish), 2 workers.
"""
import itertools, json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/verify/C1/C1-a-stress'))
sys.path.insert(1, os.path.join(ROOT, 'followup'))
sys.path.insert(2, os.path.join(ROOT, 'attack/state/cores'))
import numpy as np  # noqa


def library_graphs():
    import stress_check as SC
    rays, bases, _ = SC.build_library()
    z = np.exp(1j * np.pi / 3)
    C = np.array([[0 if c is None else z ** c for c in r] for r in rays])
    C = C / np.linalg.norm(C, axis=1)[:, None]
    orth = np.abs(C.conj() @ C.T) < 1e-9
    return rays, bases, orth


def graph(sub, bases, orth):
    edges = []
    for (x, bx), (y, by) in itertools.combinations(list(enumerate(sub)), 2):
        for i, r in enumerate(bases[bx]):
            for j, s in enumerate(bases[by]):
                if r != s and orth[r, s]:
                    edges.append(((x, i), (y, j)))
    shared = len({r for b in sub for r in bases[b]}) < 3 * len(sub)
    return edges, shared


def mode_exact():
    from check_metric_power_cores import find_obstruction
    rays, bases, orth = library_graphs()
    out = {'n_bases': len(bases), 'violations': [], 'counts': {}}
    t0 = time.time()
    for k in (3, 4, 5):
        n = nd = 0
        for sub in itertools.combinations(range(len(bases)), k):
            edges, shared = graph(sub, bases, orth)
            if not edges:
                continue
            n += 1
            if find_obstruction(5, edges, 6, False) is not None:
                out['violations'].append({'sub': sub, 'distinct': False, 'edges': edges})
            if not shared:
                nd += 1
                if find_obstruction(5, edges, 6, True) is not None:
                    out['violations'].append({'sub': sub, 'distinct': True, 'edges': edges})
        out['counts'][k] = {'subsets_with_edges': n, 'ray_disjoint_subsets_with_edges': nd}
        print(k, out['counts'][k], 'violations so far', len(out['violations']), '%.0fs' % (time.time() - t0), flush=True)
    out['time_s'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'library_exact_control.json'), 'w'), indent=1, default=list)
    print('violations', len(out['violations']))


def mode_real():
    import region_real as RR
    from multiprocessing import Pool
    rays, bases, orth = library_graphs()
    cands = []
    for sub in itertools.combinations(range(len(bases)), 5):
        edges, shared = graph(sub, bases, orth)
        cands.append((len(edges), shared, sub, edges))
    best_disjoint = max((c for c in cands if not c[1]), key=lambda c: c[0])
    best_any = max(cands, key=lambda c: c[0])
    out = []
    with Pool(2) as pool:
        for tag, c in (('max_edges_ray_disjoint', best_disjoint), ('max_edges_any', best_any)):
            for bud, (st, pol, pn) in (('full', (42, 3, 6000)), ('deletion', (21, 0, 6000))):
                t0 = time.time()
                ok, cost, z, costs = RR.test(c[3], 5, pool, starts=st, m=13, seed0=4242, mode='closed', max_nfev=1200,
                                             polish=pol, polish_nfev=pn, return_all=True)
                info = RR.Problem(5, c[3], 13, 'closed').state_info(z) if z is not None else {}
                rec = {'tag': tag, 'budget': bud, 'sub': c[2], 'n_edges': c[0], 'shared_rays': c[1], 'ok': bool(ok),
                       'cost': float(cost), 'starts_run': len(costs), 'n_sub_tol': int(sum(x < RR.TOL for x in costs)),
                       'state': info.get('amplitudes_s1_1'), 'time': time.time() - t0}
                print(rec, flush=True)
                out.append(rec)
    json.dump(out, open(os.path.join(HERE, 'library_real_control.json'), 'w'), indent=1, default=list)


if __name__ == '__main__':
    {'exact': mode_exact, 'real': mode_real}[sys.argv[1]]()
