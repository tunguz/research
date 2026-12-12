#!/usr/bin/env python3
"""Verifier N5, sensitivity of the robust bound (NUMERICAL).
(1) robust CG as in run_robust.py but with a LOOSER feasibility tolerance
    (Frobenius distance <= 1e-3 instead of 1e-6: more word sets count as
    excludable, so the bound can only drop if borderline sets matter);
(2) final pricing round re-done with SCS (first-order solver) as the cone-test
    solver (tolerance 1e-4) on the final W'' and final LP dual mu;
(3) final pricing round re-done with W'' replaced by the EXACT W (all words), Clarabel, tol 1e-3."""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import scipy.sparse as sp
import n5lib as N


class SCSConeTest(N.ConeTest):
    def dist(self, E, want_G=False):
        import scs
        Ls, Ps = self.gens(E)
        bld = N.Builder()
        d = bld.var(1)
        g = bld.var(9)
        bld.add('z', [{g: 1.0, g + 1: 1.0, g + 2: 1.0}], [1.0])
        for D, lo, hi in self.box:
            dv = N.vecF(D)
            bld.add('l', [{g + i: dv[i] for i in range(9)}], [hi])
            bld.add('l', [{g + i: -dv[i] for i in range(9)}], [-lo])
        for w in self.S:
            N.add_word(bld, self.cfg, g, w)
        N.add_cone_member(bld, self.cfg, g, Ls, Ps, dist_var=d)
        A, b, cones = bld.build()
        nz = sum(len(bl[1]) for bl in bld.blocks if bl[0] == 'z')
        nl = sum(len(bl[1]) for bl in bld.blocks if bl[0] == 'l')
        qs = [len(bl[1]) for bl in sorted(bld.blocks, key=lambda t: {'z': 0, 'l': 1, 'q': 2}[t[0]]) if bl[0] == 'q']
        c = np.zeros(bld.nv)
        c[d] = 1.0
        solver = scs.SCS({'A': A.tocsc(), 'b': b, 'c': c}, {'z': nz, 'l': nl, 'q': qs}, verbose=False,
                         eps_abs=1e-7, eps_rel=1e-7, max_iters=200000, time_limit_secs=30)
        sol = solver.solve()
        self.nsolve += 1
        st = sol['info']['status']
        if st not in ('solved', 'solved_inaccurate'):
            self.bad_status += 1
            return 0.0, None, st
        return float(sol['x'][d]), None, st


def robust(lib, idx, tol, seconds, log):
    t0 = time.time()
    cfg = N.Cfg(N.library_alice(lib, idx))
    resI = N.cg_fixed(cfg, np.eye(3), seconds=300)
    resI.pop('ct'); colsI = resI.pop('cols')
    print('seed CG at I', resI['value'], resI['complete'], file=log, flush=True)
    sups = N.W_supports(cfg)
    vals = [s[1] for s in sups]
    L = N.gellmann()
    box = [(L[k], -vals[2 * k + 1] - 1e-7, vals[2 * k] + 1e-7) for k in range(8)]
    ct = N.ConeTest(cfg, G=None, box=box, Swords=[], tol=tol)
    nw = cfg.nw
    cols = N.maximal([1 << i for i in range(nw)] + list(colsI))
    complete, ncuts, best_bound, it = False, 0, 0.0, 0
    tstart = time.time()
    while time.time() - tstart < seconds:
        it += 1
        val, mu = N.lp_cover_dual(cols, nw)
        best, bE, U, nodes, exact, extra = N.price(cfg, mu, ct, node_budget=10 ** 6, deadline=tstart + seconds)
        lb = float(mu.sum() / max(1.0, U))
        if exact:
            best_bound = max(best_bound, lb)
        print(json.dumps(dict(it=it, lp=val, best=best, U=U, exact=exact, lb=lb, nS=len(ct.S), ncols=len(cols),
                              nsolve=ct.nsolve, t=round(time.time() - t0, 1))), file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            complete = True
            best_bound = max(best_bound, val)
            break
        if bE is None or best <= 1 + 1e-7:
            break
        dd, Gw, st = ct.dist(bE, want_G=True)
        Gw = (Gw + Gw.conj().T) / 2
        Gw = Gw / np.trace(Gw).real
        viol = []
        for w in range(nw):
            if w in ct.S:
                continue
            dw = N.word_dist(cfg, Gw, w)
            if dw is None or dw > 1e-7:
                viol.append((-(dw if dw is not None else 1.0), w))
        if viol:
            viol.sort()
            ct.S = list(ct.S) + [w for _, w in viol[:30]]
            ct.cache = {}
            ncuts += 1
            continue
        cols = N.maximal(cols + [N.closure(cfg, bE)])
    out = dict(lib=lib, idx=idx, tol=tol, cover_at_I=resI['value'], robust_bound=best_bound, complete=complete,
               ncuts=ncuts, nS=len(ct.S), iters=it, bad=ct.bad_status, time=round(time.time() - t0, 1))
    val, mu = N.lp_cover_dual(cols, nw)
    # (2) SCS final round on the same W''
    sct = SCSConeTest(cfg, G=None, box=box, Swords=ct.S, tol=1e-4)
    t1 = time.time()
    best, bE, U, nodes, exact, _ = N.price(cfg, mu, sct, node_budget=10 ** 5, deadline=time.time() + 600)
    d = np.array(sct.dists)
    out['scs_final_round'] = dict(lp=val, sum_mu=float(mu.sum()), best=best, U=U, exact=exact, nodes=nodes, nsolve=sct.nsolve,
                                  bad=sct.bad_status, farley=float(mu.sum() / max(1.0, U)),
                                  n_dist_le_1e4=int((d <= 1e-4).sum()), n_dist_gt_1e4=int((d > 1e-4).sum()),
                                  max_feas_dist=float(d[d <= 1e-4].max()) if (d <= 1e-4).any() else None,
                                  min_infeas_dist=float(d[d > 1e-4].min()) if (d > 1e-4).any() else None,
                                  time=round(time.time() - t1, 1))
    # (3) exact W (all words) final round, Clarabel
    ect = N.ConeTest(cfg, G=None, box=box, Swords=list(range(nw)), tol=tol)
    t1 = time.time()
    best, bE, U, nodes, exact, _ = N.price(cfg, mu, ect, node_budget=10 ** 5, deadline=time.time() + 600)
    out['exactW_final_round'] = dict(best=best, U=U, exact=exact, nodes=nodes, nsolve=ect.nsolve, bad=ect.bad_status,
                                     farley=float(mu.sum() / max(1.0, U)), time=round(time.time() - t1, 1))
    return out


if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    tol = float(sys.argv[3])
    log = open(os.path.join(HERE, 'run_robust2_%s_%s.log' % (lib, '-'.join(map(str, idx)))), 'a')
    r = robust(lib, idx, tol, 900, log)
    with open(os.path.join(HERE, 'robust_sensitivity.jsonl'), 'a') as f:
        f.write(json.dumps(r) + '\n')
    print('DONE', json.dumps(r), file=log, flush=True)
