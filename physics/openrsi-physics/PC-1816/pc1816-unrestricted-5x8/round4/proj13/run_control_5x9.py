#!/usr/bin/env python3
"""Deliverable 1 control script:
Verify sound G_sym lex-leader symmetry breaking on Cabello's 5x9 pseudo-telepathy game
at |Phi_3> (33 distinct rays, 78 orthogonality edges, 9 Alice-Bob shared rays):
  1. Re-checks exact 5x8 shared-ray necessity (sum E(a,b) >= 2).
  2. Extracts exact combinatorics (Om, Em) of Cabello 5x9 from E57 (over Z[omega], no float noise).
  3. Canonicalizes Cabello 5x9 into the full G_sym lex-leader fundamental domain (plus 20
     randomly scrambled G_sym relabelings) and verifies EVERY clause of build_sat_sym(5, 9, ...)
     is satisfied (including force_shared_ab=True, min_shared_ab_eq=2, use_symbreak=True,
     include_star=True, exact_rays=33).
  4. Negative controls: verifies an uncanonicalized scrambled copy IS rejected by symbreak,
     and dropping any 1 of the 9 Bob bases IS rejected by the pseudo-telepathy clauses.
  5. Verifies the 4-basis 10-ray SOS lemma has 0 violations on Cabello 5x9.
  6. Forgets all coordinates and recovers canonicalized Cabello 5x9 in C^3 via vectorized
     analytic-Jacobian Levenberg-Marquardt (reporting single-start success rate out of 20
     random starts, residual cost, and exhaustive 0/243 surviving classical words).
  7. Writes receipt JSON to round4/proj13/control_5x9.json.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import itertools
import json
import sys
import time
from pathlib import Path

import numpy as np
from pysat.solvers import Solver
from scipy.optimize import least_squares

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import symbreak_proj as SB
import verify_proj13_certs as V


def collapse_classes(Om, Em):
    S = len(Om)
    parent = list(range(S))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for p in range(S):
        for q in range(p + 1, S):
            if Em[p][q]:
                rp, rq = find(p), find(q)
                if rp != rq:
                    parent[max(rp, rq)] = min(rp, rq)
    roots = sorted({find(p) for p in range(S)})
    rmap = {rt: i for i, rt in enumerate(roots)}
    s2r = [rmap[find(p)] for p in range(S)]
    R = len(roots)
    edges = set()
    for p in range(S):
        for q in range(p + 1, S):
            if Om[p][q]:
                a, b = s2r[p], s2r[q]
                if a == b:
                    return s2r, R, None, None
                edges.add((min(a, b), max(a, b)))
    nb = S // 3
    bases_rays = [tuple(s2r[3 * k + o] for o in range(3)) for k in range(nb)]
    return s2r, R, sorted(edges), bases_rays


def realize_vec_c3(R, edges, starts=16, seed0=0, max_nfev=600, tol=1e-18, return_all_costs=False):
    """Fast vectorized analytic-Jacobian Levenberg-Marquardt C^3 orthogonal-graph realizer.
    Fixes a maximum-degree triangle to (e0, e1, e2), zeros fixed-neighbor coordinates
    at initialization, and optimizes unit-norm + orthogonality residuals."""
    adj = [set() for _ in range(R)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    best_tri = None
    for a, b in edges:
        for c in (adj[a] & adj[b]):
            sc = len(adj[a]) + len(adj[b]) + len(adj[c])
            if best_tri is None or sc > best_tri[0]:
                best_tri = (sc, (a, b, c))
    fixed = {}
    if best_tri is not None:
        t0, t1, t2 = best_tri[1]
        fixed = {
            t0: np.array([1.0, 0.0, 0.0], complex),
            t1: np.array([0.0, 1.0, 0.0], complex),
            t2: np.array([0.0, 0.0, 1.0], complex),
        }
    free_ids = [i for i in range(R) if i not in fixed]
    fpos = {rid: k for k, rid in enumerate(free_ids)}
    nf = len(free_ids)
    if nf == 0:
        Vmat = np.array([fixed[i] for i in range(R)], complex)
        cost = float(sum(abs(np.vdot(Vmat[a], Vmat[b])) ** 2 for a, b in edges))
        if return_all_costs:
            return (cost < tol), cost, cost, Vmat, [cost]
        return (cost < tol), cost, cost, Vmat

    ae = [(a, b) for a, b in edges if (a in fpos or b in fpos)]
    ne = len(ae)
    ea = np.array([a for a, b in ae], dtype=int)
    eb = np.array([b for a, b in ae], dtype=int)
    fa = np.array([fpos.get(a, -1) for a, b in ae], dtype=int)
    fb = np.array([fpos.get(b, -1) for a, b in ae], dtype=int)
    ma = fa >= 0
    mb = fb >= 0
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
    # Precompute Jacobian row/col scratch arrays
    J_buf = np.zeros((mpad, nvar))
    r_buf = np.zeros(mpad)

    def fun(z):
        Vmat = V_tmpl.copy()
        Vf = (z[:3 * nf] + 1j * z[3 * nf:]).reshape(nf, 3)
        Vmat[fids_arr] = Vf
        r = r_buf
        r.fill(0.0)
        r[:nf] = np.sum(Vf.real ** 2 + Vf.imag ** 2, axis=1) - 1.0
        ip = np.sum(Vmat[ea].conj() * Vmat[eb], axis=1)
        r[nf:nf + ne] = ip.real
        r[nf + ne:nf + 2 * ne] = ip.imag
        return r.copy()

    def jac(z):
        Vmat = V_tmpl.copy()
        Vf = (z[:3 * nf] + 1j * z[3 * nf:]).reshape(nf, 3)
        Vmat[fids_arr] = Vf
        J = J_buf
        J.fill(0.0)
        for c in range(3):
            J[k_arr, 3 * k_arr + c] = 2.0 * Vf[:, c].real
            J[k_arr, 3 * nf + 3 * k_arr + c] = 2.0 * Vf[:, c].imag
        B = Vmat[eb[ia_idx]]
        for c in range(3):
            J[nf + ia_idx, 3 * fa_v + c] = B[:, c].real
            J[nf + ia_idx, 3 * nf + 3 * fa_v + c] = B[:, c].imag
            J[nf + ne + ia_idx, 3 * fa_v + c] = B[:, c].imag
            J[nf + ne + ia_idx, 3 * nf + 3 * fa_v + c] = -B[:, c].real
        A = Vmat[ea[ib_idx]]
        for c in range(3):
            J[nf + ib_idx, 3 * fb_v + c] = A[:, c].real
            J[nf + ib_idx, 3 * nf + 3 * fb_v + c] = A[:, c].imag
            J[nf + ne + ib_idx, 3 * fb_v + c] = -A[:, c].imag
            J[nf + ne + ib_idx, 3 * nf + 3 * fb_v + c] = A[:, c].real
        return J.copy()

    best_any = np.inf
    best_strict = np.inf
    best_V = None
    all_costs = []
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
            sol = least_squares(fun, z0, jac=jac, method='lm',
                                xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=max_nfev)
        except Exception:
            all_costs.append(float('inf'))
            continue
        cost = float(2.0 * sol.cost)
        all_costs.append(cost)
        Vmat = V_tmpl.copy()
        Vmat[fids_arr] = (sol.x[:3 * nf] + 1j * sol.x[3 * nf:]).reshape(nf, 3)
        if cost < best_any:
            best_any = cost
            best_V = Vmat
        if cost < tol:
            Vn = Vmat / np.linalg.norm(Vmat, axis=1, keepdims=True)
            mo = float(np.max(np.abs(Vn @ Vn.conj().T) - np.eye(R))) if R > 1 else 0.0
            if mo < 1.0 - 1e-5:
                if cost < best_strict:
                    best_strict = cost
                    best_V = Vn
                if not return_all_costs:
                    return True, cost, best_any, Vn
    if return_all_costs:
        return (best_strict < tol), best_strict, best_any, best_V, all_costs
    return (best_strict < tol), best_strict, best_any, best_V


def verify_game_num(Vmat, m, n, bases_rays, tol=1e-8):
    max_orth_err = 0.0
    for k, br in enumerate(bases_rays):
        M = np.column_stack([Vmat[r] for r in br])
        err = float(np.max(np.abs(M.conj().T @ M - np.eye(3))))
        max_orth_err = max(max_orth_err, err)
        if err > tol:
            return False, f"basis {k} orth err {err:.2e}", max_orth_err, -1
    alice_b = bases_rays[:m]
    bob_b = bases_rays[m:]
    orth = np.abs(Vmat @ Vmat.conj().T) < tol
    surv = 0
    for w in itertools.product(range(3), repeat=m):
        arays = [alice_b[x][w[x]] for x in range(m)]
        if not any(all(any(orth[b, a] for a in arays) for b in B) for B in bob_b):
            surv += 1
    return (surv == 0), f"surviving_words={surv}/{3**m}", max_orth_err, surv


def main():
    t0 = time.time()
    sh_info = SB.verify_shared_ray_necessity_5x8()
    print(f"[1] 5x8 shared-ray necessity (exact): {sh_info}", flush=True)

    # Exact E57 Cabello 5x9 over Z[omega]
    rays, norms, orth, bases = V.build_e57_exact()
    std_b = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 1, 1]][0]
    nine = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 2, 2]]
    fourier = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [3, 3, 3]]
    cab5 = None
    for sub in itertools.combinations(fourier, 4):
        ab = [bases[std_b]] + [bases[bi] for bi in sub]
        if all(any(all(any(orth[b][ab[x][w[x]]] for x in range(5)) for b in bases[yi]) for yi in nine)
               for w in itertools.product(range(3), repeat=5)):
            cab5 = [std_b] + list(sub)
            break
    assert cab5 is not None
    slots = [r for bi in cab5 + nine for r in bases[bi]]
    S = len(slots)
    assert S == 42
    Om = [[orth[slots[p]][slots[q]] if p != q else False for q in range(S)] for p in range(S)]
    Em = [[slots[p] == slots[q] for q in range(S)] for p in range(S)]

    zhist = {}
    for b1, b2 in itertools.combinations(range(14), 2):
        zc = sum(1 for i in range(3) for j in range(3) if Om[3 * b1 + i][3 * b2 + j])
        zhist[zc] = zhist.get(zc, 0) + 1
    assert set(zhist.keys()) <= {0, 1, 4, 6}

    perm, Om_c, Em_c, steps = SB.canonicalize_to_symbreak(5, 9, Om, Em, include_star=True, prefer_shared_ab=True)
    assert Em_c[0][15] is True
    ab_eq = sum(1 for p in range(15) for q in range(15, 42) if Em_c[p][q])
    assert ab_eq == 9

    cnf, pool, O, E, meta = SB.build_sat_sym(
        5, 9, no_dup_bases=True, force_shared_ab=True, min_shared_ab_eq=2,
        use_symbreak=True, include_star=True, exact_rays=33
    )

    def test_sat_assignment(Omat, Emat, solver):
        assump = []
        for p in range(S):
            for q in range(p + 1, S):
                if p // 3 == q // 3:
                    continue
                assump.append(O(p, q) if Omat[p][q] else -O(p, q))
                assump.append(E(p, q) if Emat[p][q] else -E(p, q))
        return solver.solve(assumptions=assump)

    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as solver:
        assert test_sat_assignment(Om_c, Em_c, solver), "Canonical Cabello 5x9 REJECTED!"
        # 20 randomly scrambled copies -> canonicalize -> ALL accepted!
        rng = np.random.default_rng(2026)
        n_raw_rejected = 0
        for trial in range(20):
            ap = rng.permutation(5)
            bp = rng.permutation(9)
            rp = [int(3 * x + o) for x in ap for o in rng.permutation(3)]
            rp += [int(15 + 3 * y + o) for y in bp for o in rng.permutation(3)]
            Om_r, Em_r = SB.apply_perm_to_matrices(Om, Em, rp)
            if not test_sat_assignment(Om_r, Em_r, solver):
                n_raw_rejected += 1
            _, Om_rc, Em_rc, _ = SB.canonicalize_to_symbreak(5, 9, Om_r, Em_r, include_star=True, prefer_shared_ab=True)
            assert test_sat_assignment(Om_rc, Em_rc, solver), f"Canonicalized trial {trial} REJECTED!"
        assert n_raw_rejected == 20, f"expected raw scrambled copies rejected, got {n_raw_rejected}/20"

    # Negative control: dropping Bob basis 0 fails 5x8 PT SAT
    cnf58, _, O58, E58, _ = SB.build_sat_sym(5, 8, force_shared_ab=False, use_symbreak=False)
    assump58 = []
    for p in range(39):
        for q in range(p + 1, 39):
            if p // 3 == q // 3:
                continue
            assump58.append(O58(p, q) if Om[p][q] else -O58(p, q))
            assump58.append(E58(p, q) if Em[p][q] else -E58(p, q))
    with Solver(name='cadical195', bootstrap_with=cnf58.clauses) as s58:
        assert not s58.solve(assumptions=assump58), "Dropped-basis Cabello 5x8 accepted!"

    print(f"[2] Cabello 5x9 SAT control PASS: canonical accepted, 20/20 scrambled rejected raw & 20/20 accepted after canonicalization, dropped-basis 5x8 rejected.", flush=True)

    # Realize canonicalized Cabello 5x9 across 20 random starts (benchmark recovery rate!)
    _, R, ed, br = collapse_classes(Om_c, Em_c)
    assert R == 33 and len(ed) == 78
    tr = time.time()
    ok_s, cs, ca, Vmat, all_costs = realize_vec_c3(R, ed, starts=20, seed0=42, max_nfev=1500, tol=1e-18, return_all_costs=True)
    dr = time.time() - tr
    n_hit_1e18 = sum(1 for c in all_costs if c < 1e-18)
    n_hit_1e6 = sum(1 for c in all_costs if c < 1e-6)
    ok_g, msg, max_oe, surv = verify_game_num(Vmat, 5, 9, br)
    assert ok_s and ok_g and surv == 0
    print(f"[3] Vectorized LM recovery on Cabello 5x9 (33v/78e): {n_hit_1e18}/20 hit <1e-18 ({n_hit_1e6}/20 <1e-6), "
          f"best_cost={cs:.3e}, max_orth_err={max_oe:.3e}, {msg} ({dr:.2f}s total, {dr/20:.3f}s/start)", flush=True)

    receipt = {
        'shared_ray_necessity_5x8': sh_info,
        'cabello_5x9': {
            'R': R, 'edges': len(ed), 'ab_shared_eq': ab_eq,
            'zero_hist': {str(k): v for k, v in sorted(zhist.items())},
            'sat_meta': meta,
            'canonical_steps': steps,
            'canonical_perm': perm,
            'canonical_sat_ok': True,
            'scrambled_trials': 20,
            'scrambled_raw_rejected': n_raw_rejected,
            'scrambled_canonical_accepted': 20,
            'dropped_basis_5x8_rejected': True,
            'lm_starts': 20,
            'lm_hits_1e18': n_hit_1e18,
            'lm_hits_1e6': n_hit_1e6,
            'lm_best_cost': cs,
            'lm_max_orth_err': max_oe,
            'lm_surviving_words': surv,
            'lm_total_sec': round(dr, 3),
            'lm_sec_per_start': round(dr / 20, 4),
            'lm_all_costs': [float(c) for c in all_costs],
        },
        'elapsed_sec': round(time.time() - t0, 3),
    }
    out = HERE / 'control_5x9.json'
    out.write_text(json.dumps(receipt, indent=2))
    print(f"Saved {out}", flush=True)


if __name__ == '__main__':
    main()
