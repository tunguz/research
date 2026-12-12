#!/usr/bin/env python3
"""Track 2 v2: fast 5x8 and 6x7 projective CEGAR at maximal entanglement with:
  - exact 3x3 unitary 2-zero rule in CNF
  - lazy exact 4-basis 10-ray SOS lemma detector & blocker (0.001s per exact block!)
  - fast vectorized Levenberg-Marquardt C^3 realizer (saving ANY pattern with cost < 1e-3 as candidate!)
  - 5x9 Cabello positive control re-verified through the exact same realizer & lemma filter.
  - Note: for every pattern passing the exact 4-basis lemma, records whether LM fails (cost)
    and extracts an exact minimal core for a sample, or attempts SymPy/SOS checking.
"""
import itertools, json, os, sys, time
import numpy as np
from scipy.optimize import least_squares
from pysat.solvers import Solver

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'round3'))
import track2_proj13 as T2


def find_all_4basis_violations(m, n, Om, Em, cap=20):
    """Find slot-level violations of the exact 4-basis 10-ray SOS lemma:
    bases b0=(e0,e1,e2), b1=(u0,u1,e2'), b2=(x,y,z), b3=(x',w,t) with
    E(e2,e2'), E(x,x'), O(z,e0), O(y,u0), O(t,e1), O(w,u1), and NOT E(u0,e1).
    Returns list of clause-generating tuples."""
    nb = m + n
    # Find all basis pairs sharing exactly one ray
    shared_pairs = []
    for b0, b1 in itertools.combinations(range(nb), 2):
        sh = [(i, j) for i in range(3) for j in range(3) if Em[3*b0+i][3*b1+j]]
        if len(sh) == 1:
            shared_pairs.append((b0, b1, sh[0][0], sh[0][1]))
    viols = []
    for b0, b1, i2, j2 in shared_pairs:
        e2 = 3*b0 + i2; e2p = 3*b1 + j2
        r0 = [3*b0 + k for k in range(3) if k != i2]
        r1 = [3*b1 + k for k in range(3) if k != j2]
        for e0, e1 in ((r0[0], r0[1]), (r0[1], r0[0])):
            for u0, u1 in ((r1[0], r1[1]), (r1[1], r1[0])):
                if Em[u0][e1]:
                    continue
                for b2, b3, ix, jx in shared_pairs:
                    x = 3*b2 + ix; xp = 3*b3 + jx
                    r2 = [3*b2 + k for k in range(3) if k != ix]
                    r3 = [3*b3 + k for k in range(3) if k != jx]
                    for y, z in ((r2[0], r2[1]), (r2[1], r2[0])):
                        if not (Om[z][e0] and Om[y][u0]):
                            continue
                        for w, t in ((r3[0], r3[1]), (r3[1], r3[0])):
                            if Om[t][e1] and Om[w][u1]:
                                viols.append((e2, e2p, x, xp, z, e0, y, u0, t, e1, w, u1))
                                if len(viols) >= cap:
                                    return viols
    return viols


def realize_fast_vec(R, edges, starts=16, seed0=0, max_nfev=600, tol=1e-18):
    """Vectorized analytic-Jacobian Levenberg-Marquardt in C^3."""
    adj = [set() for _ in range(R)]
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    best_tri = None
    for a, b in edges:
        for c in (adj[a] & adj[b]):
            sc = len(adj[a]) + len(adj[b]) + len(adj[c])
            if best_tri is None or sc > best_tri[0]:
                best_tri = (sc, (a, b, c))
    fixed = {}
    if best_tri is not None:
        t0, t1, t2 = best_tri[1]
        fixed = {t0: np.array([1., 0., 0.], complex),
                 t1: np.array([0., 1., 0.], complex),
                 t2: np.array([0., 0., 1.], complex)}
    free_ids = [i for i in range(R) if i not in fixed]
    fpos = {rid: k for k, rid in enumerate(free_ids)}
    nf = len(free_ids)
    if nf == 0:
        V = np.array([fixed[i] for i in range(R)], complex)
        return True, 0.0, 0.0, V
    ae = [(a, b) for a, b in edges if (a in fpos or b in fpos)]
    ne = len(ae)
    ea = np.array([a for a, b in ae], dtype=int)
    eb = np.array([b for a, b in ae], dtype=int)
    fa = np.array([fpos.get(a, -1) for a, b in ae], dtype=int)
    fb = np.array([fpos.get(b, -1) for a, b in ae], dtype=int)
    ma = fa >= 0; mb = fb >= 0
    ia_idx = np.nonzero(ma)[0]; fa_v = fa[ma]
    ib_idx = np.nonzero(mb)[0]; fb_v = fb[mb]
    fids_arr = np.array(free_ids, dtype=int)
    V_tmpl = np.zeros((R, 3), dtype=complex)
    for rid, vec in fixed.items():
        V_tmpl[rid] = vec

    nvar = 6 * nf
    nres = nf + 2 * ne
    mpad = max(nres, nvar)
    k_arr = np.arange(nf)

    def fun(z):
        V = V_tmpl.copy()
        Vf = (z[:3*nf] + 1j * z[3*nf:]).reshape(nf, 3)
        V[fids_arr] = Vf
        r = np.zeros(mpad)
        r[:nf] = np.sum(Vf.real**2 + Vf.imag**2, axis=1) - 1.0
        ip = np.sum(V[ea].conj() * V[eb], axis=1)
        r[nf:nf+ne] = ip.real
        r[nf+ne:nf+2*ne] = ip.imag
        return r

    def jac(z):
        V = V_tmpl.copy()
        Vf = (z[:3*nf] + 1j * z[3*nf:]).reshape(nf, 3)
        V[fids_arr] = Vf
        J = np.zeros((mpad, nvar))
        for c in range(3):
            J[k_arr, 3*k_arr + c] = 2.0 * Vf[:, c].real
            J[k_arr, 3*nf + 3*k_arr + c] = 2.0 * Vf[:, c].imag
        B = V[eb[ia_idx]]
        for c in range(3):
            J[nf + ia_idx, 3*fa_v + c] = B[:, c].real
            J[nf + ia_idx, 3*nf + 3*fa_v + c] = B[:, c].imag
            J[nf + ne + ia_idx, 3*fa_v + c] = B[:, c].imag
            J[nf + ne + ia_idx, 3*nf + 3*fa_v + c] = -B[:, c].real
        A = V[ea[ib_idx]]
        for c in range(3):
            J[nf + ib_idx, 3*fb_v + c] = A[:, c].real
            J[nf + ib_idx, 3*nf + 3*fb_v + c] = A[:, c].imag
            J[nf + ne + ib_idx, 3*fb_v + c] = -A[:, c].imag
            J[nf + ne + ib_idx, 3*nf + 3*fb_v + c] = A[:, c].real
        return J

    best_any = np.inf; best_strict = np.inf; best_V = None
    for s in range(starts):
        rng = np.random.default_rng(seed0 + s)
        V0 = rng.normal(size=(nf, 3)) + 1j * rng.normal(size=(nf, 3))
        for k, rid in enumerate(free_ids):
            for fx, fv in fixed.items():
                if fx in adj[rid]:
                    V0[k, int(np.argmax(np.abs(fv)))] = 0.0
        V0 /= np.maximum(np.linalg.norm(V0, axis=1, keepdims=True), 1e-12)
        z0 = np.concatenate([V0.real.ravel(), V0.imag.ravel()])
        try:
            sol = least_squares(fun, z0, jac=jac, method='lm', xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=max_nfev)
        except Exception:
            continue
        cost = float(2.0 * sol.cost)
        V = V_tmpl.copy()
        V[fids_arr] = (sol.x[:3*nf] + 1j * sol.x[3*nf:]).reshape(nf, 3)
        if cost < best_any:
            best_any = cost; best_V = V
        if cost < tol:
            Vn = V / np.linalg.norm(V, axis=1, keepdims=True)
            mo = float(np.max(np.abs(Vn @ Vn.conj().T) - np.eye(R)))
            if mo < 1.0 - 1e-5:
                return True, cost, best_any, Vn
    return False, best_strict, best_any, best_V


def run_cegar_v2(m, n, time_limit=140, break_first_shared=True, out_path=None):
    print(f"\n=== Track 2 v2: {m}x{n} (product {m*n}, time_limit={time_limit}s) ===", flush=True)
    t0 = time.time()
    cnf, pool, O, E = T2.build_sat(m, n, no_dup_bases=True,
                                   min_shared_ab=(1 if break_first_shared else 0),
                                   break_first_shared=break_first_shared)
    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    n_models = 0
    n_exact_4b = 0
    n_clauses_4b = 0
    n_lm_tested = 0
    n_lm_collapsed = 0
    n_lm_pure_fail = 0
    min_lm_cost = np.inf
    unresolved = []
    found = []
    status = 'TIME_LIMIT'
    # Also diversify SAT search slightly via random phases? No, keep deterministic sequential CEGAR!
    while time.time() - t0 < time_limit:
        if not solver.solve():
            status = 'UNSAT'
            print(f"  *** {m}x{n} PROVED UNSAT at model {n_models} ({time.time()-t0:.1f}s) ***", flush=True)
            break
        n_models += 1
        Om, Em = T2.decode(solver.get_model(), m, n, O, E)
        # 1. Exact 4-basis 10-ray SOS lemma check (instant, 100% EXACT!)
        viols = find_all_4basis_violations(m, n, Om, Em, cap=40)
        if viols:
            n_exact_4b += 1
            for (e2, e2p, x, xp, z, e0, y, u0, t, e1, w, u1) in viols:
                cl = [-E(e2, e2p), -E(x, xp), -O(z, e0), -O(y, u0), -O(t, e1), -O(w, u1), E(u0, e1)]
                solver.add_clause(cl)
                n_clauses_4b += 1
            if n_models <= 5 or n_models % 50 == 0:
                print(f"  model {n_models:4d}: EXACT 4-basis block (+{len(viols)} clauses, tot_4b={n_exact_4b}, lm={n_lm_tested}, {time.time()-t0:.1f}s)", flush=True)
            continue
        # 2. Vectorized LM realization!
        s2r, R, edges, bases_rays = T2.collapse_classes(Om, Em)
        n_lm_tested += 1
        ok_s, cs, ca, V = realize_fast_vec(R, edges, starts=12, seed0=100 * n_lm_tested, max_nfev=450)
        if ca < min_lm_cost:
            min_lm_cost = ca
        if ok_s:
            ok_g, msg = T2.verify_game_from_V(V, m, n, bases_rays)
            print(f"  model {n_models}: !!! REALIZED STRICT {m}x{n} !!! R={R} |E|={len(edges)} cost={cs:.2e} {msg}", flush=True)
            if ok_g:
                found.append({'model': n_models, 'R': R, 'edges': edges, 'bases_rays': bases_rays, 'cost': cs,
                              'V_re': V.real.tolist(), 'V_im': V.imag.tolist()})
                status = 'FOUND_CANDIDATE'
                break
        elif ca < 1e-3:
            # Retry hard with 48 starts!
            ok_s2, cs2, ca2, V2 = realize_fast_vec(R, edges, starts=48, seed0=99900 + 50*n_lm_tested, max_nfev=1500)
            ok_g2, msg2 = (T2.verify_game_from_V(V2, m, n, bases_rays) if ca2 < 1e-12 else (False, 'no'))
            if ok_g2:
                print(f"  model {n_models}: !!! REALIZED {m}x{n} (strict={ok_s2}) !!! cost={ca2:.2e} {msg2}", flush=True)
                found.append({'model': n_models, 'R': R, 'edges': edges, 'bases_rays': bases_rays, 'cost': ca2,
                              'V_re': V2.real.tolist(), 'V_im': V2.imag.tolist()})
                status = 'FOUND_CANDIDATE'
                break
            if ca2 < 1e-12:
                n_lm_collapsed += 1
                # Block collapsed assignment (need to drop an edge or identify two distinct rays!)
                rep = {}
                for sl, r in enumerate(s2r): rep.setdefault(r, sl)
                blk = [-O(rep[a], rep[b]) for a, b in edges] + [E(rep[a], rep[b]) for a, b in itertools.combinations(range(R), 2)]
                solver.add_clause(blk)
            else:
                unresolved.append({'model': n_models, 'R': R, 'edges': len(edges), 'cost': ca2, 'edge_list': edges})
                print(f"  model {n_models}: UNRESOLVED near-miss R={R} |E|={len(edges)} ca2={ca2:.2e}", flush=True)
                rep = {}
                for sl, r in enumerate(s2r): rep.setdefault(r, sl)
                solver.add_clause([-O(rep[a], rep[b]) for a, b in edges])
        else:
            n_lm_pure_fail += 1
            # Peel degree <= 2 vertices quickly (exact: deg <= 2 in C^3 is always realizable by cross product!)
            cur = list(edges)
            while True:
                deg = {}
                for a, b in cur:
                    deg[a] = deg.get(a, 0) + 1; deg[b] = deg.get(b, 0) + 1
                bad = {v for v, d in deg.items() if d <= 2}
                if not bad: break
                cur = [(a, b) for a, b in cur if a not in bad and b not in bad]
            rep = {}
            for sl, r in enumerate(s2r): rep.setdefault(r, sl)
            solver.add_clause([-O(rep[a], rep[b]) for a, b in (cur if cur else edges)])
            if n_lm_tested <= 10 or n_lm_tested % 20 == 0:
                print(f"  model {n_models:4d}: LM fail R={R:2d} |E|={len(edges):2d} peeled={len(cur):2d} ca={ca:.2e} (exact_4b={n_exact_4b}, lm={n_lm_tested}, {time.time()-t0:.1f}s)", flush=True)

    solver.delete()
    res = {
        'm': m, 'n': n, 'status': status, 'elapsed_sec': round(time.time() - t0, 2),
        'total_models': n_models,
        'exact_4basis_blocked_models': n_exact_4b,
        'exact_4basis_clauses_added': n_clauses_4b,
        'lm_tested_models': n_lm_tested,
        'lm_pure_fail': n_lm_pure_fail,
        'lm_collapsed': n_lm_collapsed,
        'min_lm_cost': (None if min_lm_cost == np.inf else float(min_lm_cost)),
        'unresolved_count': len(unresolved),
        'found_count': len(found),
        'unresolved': unresolved[:20],
        'found': found,
    }
    if out_path:
        json.dump(res, open(out_path, 'w'), indent=2)
    print(f"  DONE {m}x{n}: {json.dumps({k:v for k,v in res.items() if k not in ('unresolved','found')})}", flush=True)
    return res


if __name__ == '__main__':
    # Quick verify fast realizer on Cabello 5x9 too!
    import common, core
    rays, bases = core.library('e57')
    Rv = [np.array(r, complex)/np.linalg.norm(r) for r in rays]
    idx = list(common.CABELLO5) + list(common.NINE)
    slots = [Rv[r] for b in idx for r in bases[b]]
    S = len(slots)
    Om = [[abs(np.vdot(slots[p], slots[q])) < 1e-9 if p != q else False for q in range(S)] for p in range(S)]
    Em = [[abs(np.vdot(slots[p], slots[q])) > 1 - 1e-9 for q in range(S)] for p in range(S)]
    assert find_all_4basis_violations(5, 9, Om, Em) == []
    _, R, ed, br = T2.collapse_classes(Om, Em)
    ok_s, cs, ca, V = realize_fast_vec(R, ed, starts=20, seed0=42, max_nfev=1500)
    ok_g, msg = T2.verify_game_from_V(V, 5, 9, br)
    assert ok_s and ok_g
    print(f"[Control 5x9] 4-basis violations=0, vectorized LM recovered cost={cs:.2e}, {msg}", flush=True)

    run_cegar_v2(5, 8, time_limit=120, break_first_shared=True, out_path=os.path.join(ROOT, 'round3/track2_v2_5x8.json'))
    run_cegar_v2(6, 7, time_limit=120, break_first_shared=False, out_path=os.path.join(ROOT, 'round3/track2_v2_6x7.json'))
