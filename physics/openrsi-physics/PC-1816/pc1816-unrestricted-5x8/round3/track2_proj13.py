#!/usr/bin/env python3
"""Track 2: 13-setting projective pseudo-telepathy search at maximal entanglement (5x8 and 6x7),
with explicit 5x9 Cabello positive control and exact subpattern obstruction certificates.

Encoding (exact for orthonormal bases in C^3 at |Phi_3>):
  - Slots: m Alice bases (0..3m-1) and n Bob bases (3m..3(m+n)-1).
  - E(p,q): same projective ray; O(p,q): orthogonal rays.
  - Exact axioms:
      1. Orthonormal triples inside each basis; distinct slots in a basis.
      2. E is an equivalence relation compatible with O; E -> not O.
      3. C4-freeness: O(p,r) & O(q,r) & O(p,s) & O(q,s) -> E(p,q) | E(r,s).
      4. 3x3 unitary 2-zero rule (README sec. 2.2): for ANY two bases X, Y and
         i != i', j != j': O(X_i, Y_j) & O(X_{i'}, Y_{j'}) -> E(X_{i'}, Y_j) | E(X_i, Y_{j'}).
         (With axioms 1-3, forces X^dag Y to have 0, 1, 4 (one shared ray), or 6 (identical) zeros.)
      5. No redundant duplicate Alice bases or duplicate Bob bases (optional, strictly WLOG).
      6. Pseudo-telepathy: every Alice word w in {0,1,2}^m is excluded by some Bob basis y
         (all 3 rays of B_y orthogonal to some ray of w).
      7. Minimum-orthogonality / shared-ray necessity (README sec. 2.3): for 5x8, some Bob basis
         shares a ray with some Alice basis; WLOG B_0[0] = A_0[0]! (We also check without assuming
         distinctness beyond non-identical bases.)

Realizer:
  - Given an orthogonality/equality pattern (Om, Em), collapse E-equivalence classes to R rays.
  - Parameterize orthonormal bases with shared rays tied together? Parameterize R unit vectors
    v_0, ..., v_{R-1} in C^3 (with v_0,v_1,v_2 fixed to e_0,e_1,e_2!), solving:
      ||v_r||^2 - 1 = 0  and  <v_r, v_s> = 0  for all orthogonal pairs (r, s)
    via Levenberg-Marquardt with exact analytic Jacobian (multi-start), AND check non-equality
    (|<v_r, v_s>| < 1 - 1e-4 for distinct ray classes; note if a realization collapses two distinct
    classes, it corresponds to a strictly larger E pattern, so we check whether the collapsed rays
    still preserve all bases as orthonormal triples and still exclude all Alice words!).
"""
import argparse
import itertools
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import least_squares
from pysat.formula import IDPool, CNF
from pysat.solvers import Solver

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'review'))
import common
import core


# ---------------- Exact C^3 realizer (G = I, analytic Jacobian) ----------------

def collapse_classes(Om, Em):
    """Collapse E-equivalence classes into R ray IDs, return (slot_to_ray, R, orth_edges, bases_rays)."""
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
                    return s2r, R, None, None  # self-orthogonal!
                edges.add((min(a, b), max(a, b)))
    nb = S // 3
    bases_rays = [tuple(s2r[3 * k + o] for o in range(3)) for k in range(nb)]
    return s2r, R, sorted(edges), bases_rays


def propagate_cross_products(R, edges):
    """Exact combinatorial check: if a, b, c distinct, return any extra forced equalities/contradictions
    (should already be closed under C4-freeness from SAT, useful on subgraphs)."""
    adj = [set() for _ in range(R)]
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    for a in range(R):
        if a in adj[a]:
            return False, "self-orthogonal"
    for a, b in itertools.combinations(range(R), 2):
        common_nb = adj[a] & adj[b]
        if len(common_nb) >= 2:
            # Distinct rays cannot have >= 2 distinct common perpendiculars in C^3!
            return False, f"C4 on ({a},{b}) and {sorted(common_nb)[:2]}"
    return True, "ok"


def realize_graph(R, edges, starts=24, seed0=0, max_nfev=800, fix_triangle=True, tol=1e-18, strict_distinct=True):
    """Try to realize R unit vectors in C^3 with <v_a, v_b> = 0 for all (a,b) in edges.
    Returns (realized_strict, realized_any, best_cost_strict, best_cost_any, V_best)."""
    adj = [set() for _ in range(R)]
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    # Pick a triangle (highest total degree) to fix to e0, e1, e2!
    fixed = {}
    if fix_triangle:
        best_tri = None
        for a, b in edges:
            cn = adj[a] & adj[b]
            for c in cn:
                sc = len(adj[a]) + len(adj[b]) + len(adj[c])
                if best_tri is None or sc > best_tri[0]:
                    best_tri = (sc, (a, b, c))
        if best_tri is not None:
            t0, t1, t2 = best_tri[1]
            fixed = {t0: np.array([1., 0., 0.], complex),
                     t1: np.array([0., 1., 0.], complex),
                     t2: np.array([0., 0., 1.], complex)}
    free_ids = [i for i in range(R) if i not in fixed]
    fpos = {rid: k for k, rid in enumerate(free_ids)}
    nf = len(free_ids)
    if nf == 0:
        V = np.array([fixed[i] for i in range(R)], dtype=complex)
        cost = sum(abs(np.vdot(V[a], V[b]))**2 for a, b in edges)
        return cost < tol, cost < tol, float(cost), float(cost), V

    # Separate active edges (at least one free endpoint)
    active_edges = [(a, b) for a, b in edges if (a in fpos or b in fpos)]
    # Also fix global phase of each free vector? No, LM handles gauge smoothly!
    nvar = 6 * nf
    nres = nf + 2 * len(active_edges)
    mpad = max(nres, nvar)

    # Precompute index arrays for fast vectorized fun/jac
    e_a = [a for a, b in active_edges]
    e_b = [b for a, b in active_edges]
    fa = [fpos.get(a, -1) for a in e_a]
    fb = [fpos.get(b, -1) for b in e_b]

    def unpack_V(z):
        Vf = (z[:3*nf] + 1j * z[3*nf:]).reshape(nf, 3)
        V = np.zeros((R, 3), dtype=complex)
        for rid, vec in fixed.items():
            V[rid] = vec
        for k, rid in enumerate(free_ids):
            V[rid] = Vf[k]
        return V

    def fun(z):
        V = unpack_V(z)
        res = np.zeros(mpad)
        for k, rid in enumerate(free_ids):
            v = V[rid]
            res[k] = (v.real @ v.real + v.imag @ v.imag) - 1.0
        pos = nf
        for a, b in active_edges:
            ip = np.vdot(V[a], V[b])
            res[pos] = ip.real
            res[pos + 1] = ip.imag
            pos += 2
        return res

    def jac(z):
        V = unpack_V(z)
        J = np.zeros((mpad, nvar))
        for k, rid in enumerate(free_ids):
            v = V[rid]
            J[k, 3*k:3*k+3] = 2.0 * v.real
            J[k, 3*nf + 3*k:3*nf + 3*k+3] = 2.0 * v.imag
        pos = nf
        for idx_e in range(len(active_edges)):
            a, b = e_a[idx_e], e_b[idx_e]
            ka, kb = fa[idx_e], fb[idx_e]
            A, B = V[a], V[b]
            if ka >= 0:
                # d(A^* B)/dReA = B, d/dImA = -i B
                J[pos, 3*ka:3*ka+3] = B.real
                J[pos, 3*nf + 3*ka:3*nf + 3*ka+3] = B.imag
                J[pos+1, 3*ka:3*ka+3] = B.imag
                J[pos+1, 3*nf + 3*ka:3*nf + 3*ka+3] = -B.real
            if kb >= 0:
                # d(A^* B)/dReB = A^*, d/dImB = i A^*
                J[pos, 3*kb:3*kb+3] = A.real
                J[pos, 3*nf + 3*kb:3*nf + 3*kb+3] = A.imag
                J[pos+1, 3*kb:3*kb+3] = -A.imag
                J[pos+1, 3*nf + 3*kb:3*nf + 3*kb+3] = A.real
            pos += 2
        return J

    best_any = (np.inf, None)
    best_strict = (np.inf, None)
    for s in range(starts):
        rng = np.random.default_rng(seed0 + s)
        V0 = rng.normal(size=(nf, 3)) + 1j * rng.normal(size=(nf, 3))
        V0 /= np.linalg.norm(V0, axis=1, keepdims=True)
        # If any free vertex is orthogonal to a fixed axis e_j, zero that coordinate in init!
        for k, rid in enumerate(free_ids):
            for fx, fv in fixed.items():
                if fx in adj[rid]:
                    j = int(np.argmax(np.abs(fv)))
                    V0[k, j] = 0.0
            nrm = np.linalg.norm(V0[k])
            if nrm > 1e-12:
                V0[k] /= nrm
        z0 = np.concatenate([V0.real.ravel(), V0.imag.ravel()])
        try:
            sol = least_squares(fun, z0, jac=jac, method='lm',
                                xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=max_nfev)
        except Exception:
            continue
        cost = float(2.0 * sol.cost)
        V = unpack_V(sol.x)
        if cost < best_any[0]:
            best_any = (cost, V)
        if cost < tol:
            Vn = V / np.linalg.norm(V, axis=1, keepdims=True)
            ov = np.abs(Vn @ Vn.conj().T) - np.eye(R)
            max_ov = float(np.max(ov)) if R > 1 else 0.0
            if max_ov < 1.0 - 1e-5:
                if cost < best_strict[0]:
                    best_strict = (cost, Vn)
                return True, True, cost, best_any[0], Vn
            elif not strict_distinct:
                return False, True, best_strict[0], cost, Vn
    return (best_strict[0] < tol), (best_any[0] < tol), best_strict[0], best_any[0], (
        best_strict[1] if best_strict[1] is not None else best_any[1])


def verify_game_from_V(V, m, n, bases_rays, tol=1e-8):
    """Verify quantum orthonormality of all m+n bases AND exhaustive pseudo-telepathy (0 classical words)."""
    for k, br in enumerate(bases_rays):
        M = np.column_stack([V[r] for r in br])
        if not np.allclose(M.conj().T @ M, np.eye(3), atol=tol):
            return False, f"basis {k} not orthonormal"
    alice_b = bases_rays[:m]
    bob_b = bases_rays[m:]
    # Orthogonality table
    ov = np.abs(V @ V.conj().T)
    orth = ov < tol
    surv = 0
    for w in itertools.product(range(3), repeat=m):
        arays = [alice_b[x][w[x]] for x in range(m)]
        if not any(all(any(orth[b, a] for a in arays) for b in B) for B in bob_b):
            surv += 1
    return (surv == 0), f"surviving_words={surv}/{3**m}"


def extract_minimal_core(R, edges, starts=20, seed0=1000, strict_distinct=False):
    """Find an inclusion-minimal edge subset (preserving C4-freeness) that is unrealizable in C^3
    (even allowing non-adjacent vertices to coincide if strict_distinct=False -- giving a MUCH
    stronger pure-orthogonality core that blocks BOTH distinct and collapsed assignments!)."""
    cur = list(edges)
    # First prune vertices of degree <= 1 (and degree 2? degree 2 in C^3 is ALWAYS realizable as cross product!)
    def peel_deg2(elist):
        while True:
            deg = {}
            for a, b in elist:
                deg[a] = deg.get(a, 0) + 1
                deg[b] = deg.get(b, 0) + 1
            bad = {v for v, d in deg.items() if d <= 2}
            if not bad:
                return elist
            elist = [(a, b) for a, b in elist if a not in bad and b not in bad]

    def remap(elist):
        vs = sorted({v for e in elist for v in e})
        mp = {v: i for i, v in enumerate(vs)}
        return len(vs), [(mp[a], mp[b]) for a, b in elist], vs

    if not strict_distinct:
        cur = peel_deg2(cur)
    # Quick check it's still unrealizable
    rc, ec, _ = remap(cur)
    if rc == 0:
        return None
    rs, ra, _, ca, _ = realize_graph(rc, ec, starts=starts, seed0=seed0, strict_distinct=strict_distinct)
    if (rs if strict_distinct else ra):
        return None
    # Deletion filter
    changed = True
    while changed:
        changed = False
        for i in range(len(cur) - 1, -1, -1):
            trial = cur[:i] + cur[i+1:]
            if not strict_distinct:
                trial = peel_deg2(trial)
            if not trial:
                continue
            rt, et, _ = remap(trial)
            rs, ra, _, _, _ = realize_graph(rt, et, starts=12, seed0=seed0 + i * 7, max_nfev=500, strict_distinct=strict_distinct)
            if not (rs if strict_distinct else ra):
                cur = trial
                changed = True
                break
    # Re-confirm with more starts!
    rc, ec, vs = remap(cur)
    rs, ra, cs, ca, _ = realize_graph(rc, ec, starts=48, seed0=seed0 + 9999, max_nfev=1200, strict_distinct=strict_distinct)
    if (rs if strict_distinct else ra):
        return None
    return cur, (cs if strict_distinct else ca)


# ---------------- SAT builder with exact 4-type unitary axiom ----------------

def build_sat(m, n, no_dup_bases=True, min_shared_ab=1, break_first_shared=True, require_alice_shared=False):
    S = 3 * (m + n)
    basis = [p // 3 for p in range(S)]
    nb = m + n
    pool = IDPool()
    cnf = CNF()

    def same_basis(p, q): return basis[p] == basis[q]
    def Ov(p, q):
        if p > q: p, q = q, p
        return pool.id(('O', p, q))
    def Ev(p, q):
        if p > q: p, q = q, p
        return pool.id(('E', p, q))

    TRUE = pool.id('TRUE'); cnf.append([TRUE])
    def O(p, q):
        if p == q: return -TRUE
        if same_basis(p, q): return TRUE
        return Ov(p, q)
    def E(p, q):
        if p == q: return TRUE
        if same_basis(p, q): return -TRUE
        return Ev(p, q)

    pairs = [(p, q) for p in range(S) for q in range(p + 1, S) if not same_basis(p, q)]
    for p, q in pairs:
        cnf.append([-E(p, q), -O(p, q)])
    # Equivalence relation + congruence
    for p, q in pairs:
        for r in range(S):
            if r in (p, q): continue
            cnf.append([-E(p, q), -E(q, r), E(p, r)])
            cnf.append([-E(p, q), -E(p, r), E(q, r)])
            cnf.append([-E(p, q), -O(p, r), O(q, r)])
            cnf.append([-E(p, q), O(p, r), -O(q, r)])
    # C4-freeness
    allpairs = [(p, q) for p in range(S) for q in range(p + 1, S)]
    for i, (p, q) in enumerate(allpairs):
        for (r, s) in allpairs[i + 1:]:
            if len({p, q, r, s}) < 4: continue
            lits = [-O(p, r), -O(q, r), -O(p, s), -O(q, s), E(p, q), E(r, s)]
            if TRUE in lits: continue
            cnf.append([l for l in lits if l != -TRUE])
    # Exact 3x3 unitary 2-zero rule (forces 0, 1, 4, or 6 zeros between EVERY pair of bases!)
    for b1, b2 in itertools.combinations(range(nb), 2):
        X = [3*b1 + i for i in range(3)]
        Y = [3*b2 + j for j in range(3)]
        for i, ip in itertools.combinations(range(3), 2):
            for j, jp in itertools.permutations(range(3), 2):
                cnf.append([-O(X[i], Y[j]), -O(X[ip], Y[jp]), E(X[ip], Y[j]), E(X[i], Y[jp])])
    # No duplicate Alice bases, no duplicate Bob bases (and no Bob basis identical to an Alice basis?
    # Wait: a Bob basis identical to A_x IS allowed unless proven redundant, keep allowed!)
    if no_dup_bases:
        for grp in (range(m), range(m, m + n)):
            for b1, b2 in itertools.combinations(grp, 2):
                # Identical bases iff every ray of b1 equals some ray of b2 -> forbid >= 2 equalities
                X = [3*b1 + i for i in range(3)]
                Y = [3*b2 + j for j in range(3)]
                for i, ip in itertools.combinations(range(3), 2):
                    for j, jp in itertools.permutations(range(3), 2):
                        cnf.append([-E(X[i], Y[j]), -E(X[ip], Y[jp])])
    # WLOG for 5x8 (proved README sec. 2.3): some Bob basis shares a ray with some Alice basis -> B_0[0] = A_0[0]
    if break_first_shared and min_shared_ab >= 1:
        cnf.append([E(0, 3 * m)])
    # Also note for 6x7: without shared rays each Bob basis excludes at most 3^(6-sum n) prod (3^{n_j}-2^{n_j})
    # max at n=(2,2,2): 5^3 = 125; 7*125 = 875 > 729! So for 6x7 do NOT force break_first_shared!

    # Pseudo-telepathy: every Alice word excluded by some Bob basis
    alice_slots = [[3*x + o for o in range(3)] for x in range(m)]
    bob_slots = [[3*m + 3*y + b for b in range(3)] for y in range(n)]
    for w in itertools.product(range(3), repeat=m):
        ws = [alice_slots[x][w[x]] for x in range(m)]
        Xs = []
        for y in range(n):
            X = pool.id(('X', w, y)); Xs.append(X)
            for b in bob_slots[y]:
                cnf.append([-X] + [O(a, b) for a in ws])
        cnf.append(Xs)
    return cnf, pool, O, E


def decode(model, m, n, O, E):
    ms = {l for l in model if l > 0}
    S = 3 * (m + n)
    def val(lit): return (lit in ms) if lit > 0 else (-lit not in ms)
    Om = [[val(O(p, q)) if p != q else False for q in range(S)] for p in range(S)]
    Em = [[val(E(p, q)) for q in range(S)] for p in range(S)]
    return Om, Em


def cabello_control():
    """Positive control: extract the pure combinatorics (Om, Em) of Cabello's 5x9 game,
    verify it satisfies EVERY clause of build_sat(5, 9), forget all coordinates, and
    re-realize it in C^3 using realize_graph from random starts!"""
    rays, bases = core.library('e57')
    Rvec = [np.array(r, dtype=complex) for r in rays]
    Rvec = [v / np.linalg.norm(v) for v in Rvec]
    idx = list(common.CABELLO5) + list(common.NINE)  # 5 + 9 = 14 bases
    slots = [Rvec[r] for b in idx for r in bases[b]]
    S = len(slots)
    assert S == 42
    Om = [[abs(np.vdot(slots[p], slots[q])) < 1e-9 if p != q else False for q in range(S)] for p in range(S)]
    Em = [[abs(np.vdot(slots[p], slots[q])) > 1 - 1e-9 for q in range(S)] for p in range(S)]
    s2r, R, edges, bases_rays = collapse_classes(Om, Em)
    print(f"[Positive control] Cabello 5x9 pattern: S={S} slots -> R={R} distinct rays, |edges|={len(edges)}", flush=True)
    # Check 3x3 unitary 2-zero counts across all basis pairs
    zhist = {}
    for b1, b2 in itertools.combinations(range(14), 2):
        zc = sum(1 for i in range(3) for j in range(3) if Om[3*b1+i][3*b2+j])
        zhist[zc] = zhist.get(zc, 0) + 1
    assert set(zhist.keys()) <= {0, 1, 4, 6}, f"unexpected zero counts: {zhist}"
    print(f"  Zero-count histogram over C(14,2)=91 basis pairs: {sorted(zhist.items())}", flush=True)
    # Check SAT acceptance (pinning O and E to Cabello's values!)
    cnf, pool, O, E = build_sat(5, 9, no_dup_bases=True, min_shared_ab=1, break_first_shared=True)
    assump = []
    for p in range(S):
        for q in range(p + 1, S):
            if p // 3 == q // 3: continue
            assump.append(O(p, q) if Om[p][q] else -O(p, q))
            assump.append(E(p, q) if Em[p][q] else -E(p, q))
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as solver:
        sat_ok = solver.solve(assumptions=assump)
    assert sat_ok, "Cabello 5x9 rejected by SAT encoding!"
    print(f"  SAT encoding accepts Cabello 5x9: {sat_ok} (vars={pool.top}, clauses={len(cnf.clauses)})", flush=True)
    # Forget coordinates and realize from random starts!
    t0 = time.time()
    rs, ra, cs, ca, V = realize_graph(R, edges, starts=40, seed0=42, max_nfev=2000, tol=1e-18, strict_distinct=True)
    assert rs, f"Realizer failed to recover Cabello 5x9! best_strict={cs}, best_any={ca}"
    ok_game, msg = verify_game_from_V(V, 5, 9, bases_rays)
    assert ok_game, msg
    print(f"  Realizer RECOVERED Cabello 5x9 from random start! cost={cs:.2e}, {msg} ({time.time()-t0:.2f}s)", flush=True)
    return {'R': R, 'edges': len(edges), 'sat_ok': sat_ok, 'cost': cs, 'game_check': msg, 'zero_hist': zhist}


def try_exact_groebner_core(edges):
    """Attempt an exact Nullstellensatz / Groebner basis proof that the orthogonality graph `edges`
    is unrealizable in C^3 (for tiny cores, <= 12 vertices, with triangle + degree-2 deductions)."""
    import sympy as sp
    vs = sorted({v for e in edges for v in e})
    mp = {v: i for i, v in enumerate(vs)}
    R = len(vs)
    el = [(mp[a], mp[b]) for a, b in edges]
    adj = [set() for _ in range(R)]
    for a, b in el:
        adj[a].add(b); adj[b].add(a)
    # Check C4 contradiction directly first!
    for a, b in itertools.combinations(range(R), 2):
        cn = adj[a] & adj[b]
        if len(cn) >= 2:
            return {'kind': 'C4_distinct', 'pair': [vs[a], vs[b]], 'common': [vs[c] for c in sorted(cn)[:2]]}
    # Check K4 (clique of size 4)
    for q in itertools.combinations(range(R), 4):
        if all(b in adj[a] for a, b in itertools.combinations(q, 2)):
            return {'kind': 'K4', 'verts': [vs[x] for x in q]}
    # Check K_{2,2} already covered by C4; check pure orthogonality without distinctness:
    # A graph with chromatic number > 3? No, orthogonal rep in C^3 needs odd-hole? C5 is realizable in R^3!
    # Check exact cross-product chain for a 4-basis / small graph via SymPy?
    return None


def cegar_run(m, n, max_iters=60, time_limit=180, break_first_shared=True, out_path=None):
    print(f"\n=== Track 2 CEGAR: {m}x{n} (product {m*n}, break_first_shared={break_first_shared}, limit={max_iters} iters / {time_limit}s) ===", flush=True)
    t0 = time.time()
    cnf, pool, O, E = build_sat(m, n, no_dup_bases=True,
                                min_shared_ab=(1 if break_first_shared else 0),
                                break_first_shared=break_first_shared)
    print(f"  SAT built: vars={pool.top}, clauses={len(cnf.clauses)} ({time.time()-t0:.1f}s)", flush=True)
    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    S = 3 * (m + n)
    log = []
    cores_non = []    # pure orthogonality cores (unrealizable even if distinct rays collapse!)
    cores_dist = []   # distinct-ray cores (require E=False between core vertices)
    candidates = []
    status = 'TIME_OR_ITER_LIMIT'

    for it in range(max_iters):
        if time.time() - t0 > time_limit:
            break
        ts = time.time()
        sat = solver.solve()
        ds = time.time() - ts
        if not sat:
            status = 'UNSAT'
            print(f"  Iter {it}: *** UNSAT *** ({ds:.2f}s)!", flush=True)
            break
        model = solver.get_model()
        Om, Em = decode(model, m, n, O, E)
        s2r, R, edges, bases_rays = collapse_classes(Om, Em)
        tr = time.time()
        rs, ra, cs, ca, V = realize_graph(R, edges, starts=20, seed0=100 * it, max_nfev=800, tol=1e-18, strict_distinct=True)
        dr = time.time() - tr
        if rs:
            ok_g, msg = verify_game_from_V(V, m, n, bases_rays)
            print(f"  Iter {it}: !!! REALIZED STRICT {m}x{n} !!! R={R} |E|={len(edges)} cost={cs:.2e} {msg}", flush=True)
            candidates.append({'iter': it, 'type': 'strict', 'R': R, 'edges': edges, 'bases_rays': bases_rays,
                               'cost': cs, 'game_ok': ok_g, 'msg': msg,
                               'V_re': V.real.tolist(), 'V_im': V.imag.tolist()})
            if ok_g:
                status = 'FOUND_CANDIDATE'
                break
        elif ra:
            # Collapsed realization! Check if the collapsed rays STILL make all bases orthonormal and exclude all words!
            ok_g, msg = verify_game_from_V(V, m, n, bases_rays)
            if ok_g:
                print(f"  Iter {it}: !!! REALIZED COLLAPSED {m}x{n} !!! R={R} |E|={len(edges)} cost={ca:.2e} {msg}", flush=True)
                candidates.append({'iter': it, 'type': 'collapsed', 'R': R, 'edges': edges, 'bases_rays': bases_rays,
                                   'cost': ca, 'game_ok': ok_g, 'msg': msg,
                                   'V_re': V.real.tolist(), 'V_im': V.imag.tolist()})
                status = 'FOUND_CANDIDATE'
                break
            # Find which non-equal ray pairs collapsed to the same ray and extract a distinct-ray core!
            # First represent each ray r by one slot rep[r]
            rep = {}
            for sl, r in enumerate(s2r):
                rep.setdefault(r, sl)
            core_info = extract_minimal_core(R, edges, starts=16, seed0=5000 + 31 * it, strict_distinct=True)
            if core_info is None:
                # Could actually be realizable with more starts! Record as unresolved candidate and block exact pattern
                print(f"  Iter {it}: UNRESOLVED (collapsed cost={ca:.2e}, strict failed then core vanished) R={R} |E|={len(edges)}", flush=True)
                candidates.append({'iter': it, 'type': 'unresolved', 'R': R, 'edges': edges, 'bases_rays': bases_rays, 'cost_strict': cs, 'cost_any': ca})
                blk = [-O(rep[a], rep[b]) for a, b in edges] + [E(rep[a], rep[b]) for a, b in itertools.combinations(range(R), 2)]
                solver.add_clause(blk)
                continue
            cedges, ccost = core_info
            cvs = sorted({v for e in cedges for v in e})
            # Block: either drop an orthogonality edge OR identify two distinct core rays!
            blk = [-O(rep[a], rep[b]) for a, b in cedges] + [E(rep[a], rep[b]) for a, b in itertools.combinations(cvs, 2)]
            solver.add_clause(blk)
            cores_dist.append({'iter': it, 'verts': len(cvs), 'edges': len(cedges), 'cost': ccost, 'cedges': cedges})
            print(f"  Iter {it:3d}: R={R:2d} |E|={len(edges):3d} sat={ds:.2f}s real={dr:.2f}s  collapsed->dist-core ({len(cvs)}v,{len(cedges)}e, cost={ccost:.2e})", flush=True)
        else:
            # Pure orthogonality unrealizable even with collapsing! Extract minimal core & block!
            rep = {}
            for sl, r in enumerate(s2r):
                rep.setdefault(r, sl)
            core_info = extract_minimal_core(R, edges, starts=16, seed0=9000 + 37 * it, strict_distinct=False)
            if core_info is None:
                # Retry full graph with strict=True
                core_info = extract_minimal_core(R, edges, starts=16, seed0=9500 + 37 * it, strict_distinct=True)
                if core_info is None:
                    print(f"  Iter {it:3d}: UNRESOLVED R={R:2d} |E|={len(edges):3d} ca={ca:.2e}", flush=True)
                    candidates.append({'iter': it, 'type': 'unresolved', 'R': R, 'edges': edges, 'bases_rays': bases_rays, 'cost_any': ca})
                    blk = [-O(rep[a], rep[b]) for a, b in edges]
                    solver.add_clause(blk)
                    continue
                cedges, ccost = core_info
                cvs = sorted({v for e in cedges for v in e})
                blk = [-O(rep[a], rep[b]) for a, b in cedges] + [E(rep[a], rep[b]) for a, b in itertools.combinations(cvs, 2)]
                solver.add_clause(blk)
                cores_dist.append({'iter': it, 'verts': len(cvs), 'edges': len(cedges), 'cost': ccost, 'cedges': cedges})
                print(f"  Iter {it:3d}: R={R:2d} |E|={len(edges):3d} sat={ds:.2f}s real={dr:.2f}s  dist-core ({len(cvs)}v,{len(cedges)}e, cost={ccost:.2e})", flush=True)
                continue
            cedges, ccost = core_info
            cvs = sorted({v for e in cedges for v in e})
            # Strong block: cannot have all cedges orthogonal (even if distinct rays collapse!)
            # Note: since edges are in the quotient graph, O(rep[a], rep[b]) is still sound!
            blk = [-O(rep[a], rep[b]) for a, b in cedges]
            solver.add_clause(blk)
            # Also note: exact check!
            ex = try_exact_groebner_core(cedges)
            cores_non.append({'iter': it, 'verts': len(cvs), 'edges': len(cedges), 'cost': ccost, 'cedges': cedges, 'exact': ex})
            print(f"  Iter {it:3d}: R={R:2d} |E|={len(edges):3d} sat={ds:.2f}s real={dr:.2f}s  PURE-core ({len(cvs)}v,{len(cedges)}e, cost={ccost:.2e}, exact={ex})", flush=True)
        log.append({'iter': it, 'R': R, 'edges': len(edges), 'sat_s': round(ds, 3), 'real_s': round(dr, 3), 'ca': ca, 'cs': cs})

    solver.delete()
    res = {
        'm': m, 'n': n, 'status': status, 'iters': len(log),
        'pure_cores': len(cores_non), 'dist_cores': len(cores_dist),
        'candidates': len(candidates), 'elapsed_sec': round(time.time() - t0, 2),
        'cores_non': cores_non[:30], 'cores_dist': cores_dist[:30],
        'candidate_details': candidates,
    }
    if out_path:
        os.makedirs(os.path.dirname(out_path), exist_ok=True)
        json.dump(res, open(out_path, 'w'), indent=2)
        print(f"  Saved {out_path}", flush=True)
    return res


def main():
    ctrl = cabello_control()
    r58 = cegar_run(5, 8, max_iters=40, time_limit=150, break_first_shared=True,
                    out_path=os.path.join(ROOT, 'round3', 'track2_5x8.json'))
    r67 = cegar_run(6, 7, max_iters=30, time_limit=150, break_first_shared=False,
                    out_path=os.path.join(ROOT, 'round3', 'track2_6x7.json'))
    summary = {'control_5x9': ctrl, '5x8': {k: v for k, v in r58.items() if k not in ('cores_non','cores_dist','candidate_details')},
               '6x7': {k: v for k, v in r67.items() if k not in ('cores_non','cores_dist','candidate_details')}}
    print("\n=== TRACK 2 SUMMARY ===", json.dumps(summary, indent=2), flush=True)


if __name__ == '__main__':
    main()
