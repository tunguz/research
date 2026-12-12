#!/usr/bin/env python3
"""Round 5 Objective 1: Strengthened slot-based SAT encoding (eager shared-ray
indicators `sh(b1,b2)` + at-most-1 cross-orthogonality, sound prefix lex-leader
symmetry breaking benchmarked against full Round 4 lex-leader, pre-seeded 65-core
library) + structured cube-and-conquer CEGAR for 5x8 and 6x7 (with Cabello 5x9 control!).

Also archives `control_5x9_r5.json` proving Cabello 5x9 satisfies EVERY strengthened
clause (prefix symbreak, `sh(b1,b2)` at-most-1, cube `(d=0, aa_shared=0, R=33, ab=9)`).
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import argparse
import itertools
import json
import sys
import time
from collections import defaultdict
from pathlib import Path

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'round4' / 'proj13'))
sys.path.insert(0, str(HERE))
import cegar_proj13 as CG
import certify_core as CC
import run_control_5x9 as CTRL
import symbreak_proj as SB
import verify_round5 as V5


def build_strengthened_sat(m, n,
                           sym_prefix=32,
                           eager_sh_amo=True,
                           force_shared_ab=None,
                           min_shared_ab_eq=None,
                           min_rays=None, max_rays=None,
                           exact_ab_id=None, min_ab_id=None,
                           exact_aa_sh=None, min_aa_sh=None,
                           exact_ab_eq=None, max_ab_eq=None, min_ab_eq_cube=None,
                           a0_star_profile=None):
    """Build strengthened slot-based CNF for m x n projective PT at |Phi_3>.
    `sym_prefix`: 0 = off, int K > 0 = exact prefix K of reduced lex-leader (sound!),
                  None = full reduced lex-leader.
    `eager_sh_amo`: add sh(b1,b2) indicator and exact `~sh -> at-most-1 O` per basis pair.
    `a0_star_profile`: optional 3-tuple (c0, c1, c2) summing to n fixing B_y[0] == A_0[i]
                       for c_i Bob bases (used when exploring exact Cabello-star partitions;
                       disables full G_sym symbreak to avoid any ordering conflict!).
    """
    if force_shared_ab is None:
        force_shared_ab = (m == 5 and n == 8 and exact_ab_eq != 0 and max_ab_eq != 0)
    S = 3 * (m + n)
    nb = m + n
    basis = [p // 3 for p in range(S)]
    pool = IDPool()
    cnf = CNF()
    TRUE = pool.id('TRUE')
    cnf.append([TRUE])

    def O(p, q):
        if p == q: return -TRUE
        if basis[p] == basis[q]: return TRUE
        return pool.id(('O', min(p, q), max(p, q)))

    def E(p, q):
        if p == q: return TRUE
        if basis[p] == basis[q]: return -TRUE
        return pool.id(('E', min(p, q), max(p, q)))

    pairs = [(p, q) for p in range(S) for q in range(p + 1, S) if basis[p] != basis[q]]
    for p, q in pairs:
        cnf.append([-E(p, q), -O(p, q)])

    for p, q in pairs:
        epq = E(p, q)
        for r in range(S):
            if r == p or r == q: continue
            cnf.append([-epq, -E(q, r), E(p, r)])
            cnf.append([-epq, -E(p, r), E(q, r)])
            cnf.append([-epq, -O(p, r), O(q, r)])
            cnf.append([-epq, O(p, r), -O(q, r)])

    # C4-freeness
    allpairs = [(p, q) for p in range(S) for q in range(p + 1, S)]
    for i, (p, q) in enumerate(allpairs):
        epq = E(p, q)
        for r, s in allpairs[i + 1:]:
            if r == p or r == q or s == p or s == q: continue
            lits = [-O(p, r), -O(q, r), -O(p, s), -O(q, s), epq, E(r, s)]
            if TRUE in lits: continue
            cnf.append([l for l in lits if l != -TRUE])

    # Exact 3x3 unitary 2-zero rule + optional eager sh(b1,b2) at-most-1 propagation
    sh_map = {}
    id_map = {}
    for b1, b2 in itertools.combinations(range(nb), 2):
        X = [3 * b1 + i for i in range(3)]
        Y = [3 * b2 + j for j in range(3)]
        for i, ip in itertools.combinations(range(3), 2):
            for j, jp in itertools.permutations(range(3), 2):
                cnf.append([-O(X[i], Y[j]), -O(X[ip], Y[jp]), E(X[ip], Y[j]), E(X[i], Y[jp])])
        if eager_sh_amo:
            sv = pool.id(('SH', b1, b2))
            sh_map[(b1, b2)] = sv
            el9 = [E(X[i], Y[j]) for i in range(3) for j in range(3)]
            cnf.append([-sv] + el9)
            for l in el9:
                cnf.append([-l, sv])
            # When ~sv (no shared ray), AT MOST ONE of the 9 O(X_i, Y_j) holds (2-zero + C4)!
            ol9 = [O(X[i], Y[j]) for i in range(3) for j in range(3)]
            for o1, o2 in itertools.combinations(ol9, 2):
                cnf.append([sv, -o1, -o2])

    # Pairwise distinct bases within Alice and within Bob (WLOG for game existence!)
    for grp in (range(m), range(m, nb)):
        for b1, b2 in itertools.combinations(grp, 2):
            X = [3 * b1 + i for i in range(3)]
            Y = [3 * b2 + j for j in range(3)]
            for i, ip in itertools.combinations(range(3), 2):
                for j, jp in itertools.permutations(range(3), 2):
                    cnf.append([-E(X[i], Y[j]), -E(X[ip], Y[jp])])

    # Identical Alice-Bob basis indicators id(x, y) (b1 = x, b2 = m + y)
    if exact_ab_id is not None or min_ab_id is not None:
        id_vars = []
        for x in range(m):
            for y in range(n):
                b1, b2 = x, m + y
                iv = pool.id(('ID_AB', x, y))
                id_map[(x, y)] = iv
                X = [3 * b1 + i for i in range(3)]
                Y = [3 * b2 + j for j in range(3)]
                # iv <-> at least 2 matching E(X_i, Y_j) (equivalently each X_i equals some Y_j!)
                for i in range(3):
                    cnf.append([-iv, E(X[i], Y[0]), E(X[i], Y[1]), E(X[i], Y[2])])
                for i, ip in itertools.combinations(range(3), 2):
                    for j, jp in itertools.permutations(range(3), 2):
                        cnf.append([-E(X[i], Y[j]), -E(X[ip], Y[jp]), iv])
                id_vars.append(iv)
        if exact_ab_id is not None:
            if exact_ab_id == 0:
                for iv in id_vars: cnf.append([-iv])
            else:
                cnf.extend(CardEnc.equals(id_vars, bound=exact_ab_id, vpool=pool, encoding=EncType.seqcounter).clauses)
        if min_ab_id is not None and min_ab_id > 0:
            cnf.extend(CardEnc.atleast(id_vars, bound=min_ab_id, vpool=pool, encoding=EncType.seqcounter).clauses)

    # Alice-Alice shared-ray pair count
    if exact_aa_sh is not None or min_aa_sh is not None:
        aa_lits = [E(p, q) for p in range(3 * m) for q in range(p + 1, 3 * m) if basis[p] != basis[q]]
        if exact_aa_sh == 0:
            for l in aa_lits: cnf.append([-l])
        elif exact_aa_sh is not None:
            cnf.extend(CardEnc.equals(aa_lits, bound=exact_aa_sh, vpool=pool, encoding=EncType.seqcounter).clauses)
        if min_aa_sh is not None and min_aa_sh > 0:
            cnf.extend(CardEnc.atleast(aa_lits, bound=min_aa_sh, vpool=pool, encoding=EncType.seqcounter).clauses)

    # Shared-ray Alice-Bob constraints
    ab_e_lits = [E(p, q) for p in range(3 * m) for q in range(3 * m, S)]
    if force_shared_ab and a0_star_profile is None:
        cnf.append([E(0, 3 * m)])
    eff_min_ab = max(v for v in (0, min_shared_ab_eq or 0, min_ab_eq_cube or 0))
    if eff_min_ab > 0 and exact_ab_eq is None:
        if eff_min_ab == 1:
            cnf.append(ab_e_lits)
        elif eff_min_ab == 2 and force_shared_ab and a0_star_profile is None:
            cnf.append([l for l in ab_e_lits if l != E(0, 3 * m)])
        else:
            cnf.extend(CardEnc.atleast(ab_e_lits, bound=eff_min_ab, vpool=pool, encoding=EncType.seqcounter).clauses)
    if exact_ab_eq is not None:
        if exact_ab_eq == 0:
            for l in ab_e_lits: cnf.append([-l])
        else:
            cnf.extend(CardEnc.equals(ab_e_lits, bound=exact_ab_eq, vpool=pool, encoding=EncType.seqcounter).clauses)
    if max_ab_eq is not None:
        if max_ab_eq == 0:
            for l in ab_e_lits: cnf.append([-l])
        else:
            cnf.extend(CardEnc.atmost(ab_e_lits, bound=max_ab_eq, vpool=pool, encoding=EncType.seqcounter).clauses)

    # Distinct ray count R bounds
    if min_rays is not None or max_rays is not None:
        rep_vars = []
        for p in range(S):
            prev = [E(q, p) for q in range(p) if basis[q] != basis[p]]
            if not prev:
                rep_vars.append(TRUE)
            else:
                rv = pool.id(('REP', p))
                for l in prev: cnf.append([-rv, -l])
                cnf.append([rv] + prev)
                rep_vars.append(rv)
        if min_rays is not None and max_rays is not None and min_rays == max_rays:
            cnf.extend(CardEnc.equals(rep_vars, bound=min_rays, vpool=pool, encoding=EncType.seqcounter).clauses)
        else:
            if min_rays is not None:
                cnf.extend(CardEnc.atleast(rep_vars, bound=min_rays, vpool=pool, encoding=EncType.seqcounter).clauses)
            if max_rays is not None:
                cnf.extend(CardEnc.atmost(rep_vars, bound=max_rays, vpool=pool, encoding=EncType.seqcounter).clauses)

    # Optional A_0-star exact profile (c0, c1, c2) with c0+c1+c2 == n
    if a0_star_profile is not None:
        assert sum(a0_star_profile) == n
        y = 0
        for ai, cnt in enumerate(a0_star_profile):
            for _ in range(cnt):
                cnf.append([E(ai, 3 * (m + y))])
                y += 1

    # Pseudo-telepathy (Alice side)
    alice_slots = [[3 * x + o for o in range(3)] for x in range(m)]
    bob_slots = [[3 * m + 3 * y + b for b in range(3)] for y in range(n)]
    for w in itertools.product(range(3), repeat=m):
        ws = [alice_slots[x][w[x]] for x in range(m)]
        Xs = []
        for y in range(n):
            X = pool.id(('X', w, y)); Xs.append(X)
            for b in bob_slots[y]:
                cnf.append([-X] + [O(a, b) for a in ws])
        cnf.append(Xs)

    # Sound prefix reduced lex-leader symmetry breaking (skipped if a0_star_profile fixes B_y!)
    n_sym = 0
    if a0_star_profile is None and (sym_prefix is None or sym_prefix > 0):
        order = SB.slot_pair_order(m, n)
        xs = [-(E(p, q) if kind == 'E' else O(p, q)) for kind, p, q in order]
        gens = SB.symmetry_generators(m, n, include_star=False)
        for gi, g in enumerate(gens):
            ys = [-(E(g[p], g[q]) if kind == 'E' else O(g[p], g[q])) for kind, p, q in order]
            # Filter equal & repeated pairs first, then truncate to sound prefix sym_prefix!
            filt = []; seen = set()
            for xv, yv in zip(xs, ys):
                if xv == yv: continue
                key = (xv, yv) if xv < yv else (yv, xv)
                if key in seen: continue
                seen.add(key); filt.append((xv, yv))
                if sym_prefix is not None and len(filt) >= sym_prefix:
                    break
            if not filt: continue
            if len(filt) == 1:
                cnf.append([-filt[0][0], filt[0][1]]); n_sym += 1; continue
            L = len(filt)
            a = [None] + [pool.id(('lex', gi, k)) for k in range(1, L)]
            scls = [[-filt[0][0], filt[0][1]], [filt[0][0], filt[0][1], a[1]], [-filt[0][0], -filt[0][1], a[1]]]
            for k in range(1, L - 1):
                xk, yk, ak, ak1 = filt[k][0], filt[k][1], a[k], a[k + 1]
                scls += [[-ak, -xk, yk], [-ak, xk, yk, ak1], [-ak, -xk, -yk, ak1]]
            scls.append([-a[L - 1], -filt[L - 1][0], filt[L - 1][1]])
            cnf.extend(scls); n_sym += len(scls)

    meta = {'vars': pool.top, 'clauses': len(cnf.clauses), 'sym_clauses': n_sym,
            'sym_prefix': sym_prefix, 'eager_sh_amo': eager_sh_amo}
    return cnf, pool, O, E, meta


def verify_cabello_5x9_strengthened():
    """Positive control: verify canonicalized Cabello 5x9 passes EVERY strengthened CNF variant
    (sym_prefix in {0, 16, 32, 64, None}, eager_sh_amo=True, cube d=0/aa=0/R=33/ab=9, and a0_star (3,3,3))."""
    rays, norms, orth, bases = V5.build_e57_exact()
    std_b = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 1, 1]][0]
    nine = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 2, 2]]
    fourier = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [3, 3, 3]]
    cab5 = next([std_b] + list(sub) for sub in itertools.combinations(fourier, 4)
                if all(any(all(any(orth[b][([bases[std_b]] + [bases[bi] for bi in sub])[x][w[x]]] for x in range(5))
                               for b in bases[yi]) for yi in nine)
                       for w in itertools.product(range(3), repeat=5)))
    slots = [r for bi in cab5 + nine for r in bases[bi]]
    Om = [[orth[slots[p]][slots[q]] if p != q else False for q in range(42)] for p in range(42)]
    Em = [[slots[p] == slots[q] for q in range(42)] for p in range(42)]
    _, Oc, Ec, steps = SB.canonicalize_to_symbreak(5, 9, Om, Em, include_star=False, prefer_shared_ab=True)

    checks = []
    for sp in (0, 16, 32, 64, None):
        cnf, _, O, E, meta = build_strengthened_sat(
            5, 9, sym_prefix=sp, eager_sh_amo=True, force_shared_ab=True, min_shared_ab_eq=2,
            min_rays=33, max_rays=33, exact_ab_id=0, exact_aa_sh=0, exact_ab_eq=9
        )
        assump = [O(p, q) if Oc[p][q] else -O(p, q) for p in range(42) for q in range(p + 1, 42) if p // 3 != q // 3]
        assump += [E(p, q) if Ec[p][q] else -E(p, q) for p in range(42) for q in range(p + 1, 42) if p // 3 != q // 3]
        with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
            ok = s.solve(assumptions=assump)
        assert ok, f"Cabello 5x9 FAILED sym_prefix={sp}!"
        checks.append({'sym_prefix': sp, 'sat_ok': ok, **meta})

    # Also test a0_star_profile=(3,3,3)!
    cnf_a, _, Oa, Ea, meta_a = build_strengthened_sat(
        5, 9, eager_sh_amo=True, min_rays=33, max_rays=33, exact_ab_id=0, exact_aa_sh=0,
        a0_star_profile=(3, 3, 3)
    )
    assump_a = [Oa(p, q) if Oc[p][q] else -Oa(p, q) for p in range(42) for q in range(p + 1, 42) if p // 3 != q // 3]
    assump_a += [Ea(p, q) if Ec[p][q] else -Ea(p, q) for p in range(42) for q in range(p + 1, 42) if p // 3 != q // 3]
    with Solver(name='cadical195', bootstrap_with=cnf_a.clauses) as sa:
        ok_a = sa.solve(assumptions=assump_a)
    assert ok_a, "Cabello 5x9 FAILED a0_star (3,3,3)!"
    print("[Control] Cabello 5x9 PASSED ALL 5 prefix-symbreak variants + eager sh_amo + (3,3,3) A_0-star!", flush=True)
    return {'canonical_steps': steps, 'prefix_checks': checks, 'a0_star_333_ok': ok_a}


def run_cube(m, n, tag, kw, lib, time_limit=22.0, save_dir=None, save_max_r=14):
    t0 = time.time()
    cnf, pool, O, E, meta = build_strengthened_sat(m, n, **kw)
    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    S = 3 * (m + n)
    st = {'models': 0, 'ex_4b_sl': 0, 'ex_4b_q': 0, 'ex_emb': 0, 'ex_mlp': 0, 'ex_sdp': 0,
          'num_lm': 0, 'lm_tested': 0, 'cls_ex': 0, 'sat_s': 0.0, 'filt_s': 0.0}
    r_hist = defaultdict(int)
    min_lm = float('inf'); small_mlp = None; found = []; unres = []; saved = []
    status = 'TIME_LIMIT'
    mlp_shrunk = 0

    while time.time() - t0 < time_limit:
        ts = time.time()
        sat = None
        while time.time() - t0 < time_limit:
            solver.conf_budget(30000)
            sat = solver.solve_limited()
            if sat is not None: break
        st['sat_s'] += time.time() - ts
        if sat is None: break
        if not sat:
            status = 'EXACT_UNSAT_SOLVER' if st['num_lm'] == 0 else 'NUM_UNSAT'
            break
        tf = time.time()
        st['models'] += 1
        Om, Em = SB.decode_model(solver.get_model(), m, n, O, E)
        s2r, R, edges, bases_rays = CTRL.collapse_classes(Om, Em)
        r_hist[R] += 1
        slots_of = [[] for _ in range(R)]
        for sl, r in enumerate(s2r): slots_of[r].append(sl)

        # A1: slot 4-basis
        viols = CG.find_all_4basis_slot_viols(m, n, Om, Em, cap=40)
        if viols:
            st['ex_4b_sl'] += 1
            for (e2, e2p, x, xp, z, e0, y, u0, t, e1, w, u1) in viols:
                solver.add_clause([-E(e2, e2p), -E(x, xp), -O(z, e0), -O(y, u0), -O(t, e1), -O(w, u1), E(u0, e1)])
                st['cls_ex'] += 1
            st['filt_s'] += time.time() - tf
            continue

        adj_g, deg_g, tdeg_g = CG.graph_invariants(R, edges)
        # A2: quotient 4-basis
        qviols = CG.find_quotient_4basis_viols(R, edges, adj_g, cap=10)
        if qviols:
            st['ex_4b_q'] += 1
            for req_edges, (u0, e1) in qviols:
                vq = sorted({v for e_ in req_edges for v in e_} | {u0, e1})
                mq = {v: i for i, v in enumerate(vq)}
                slq = [slots_of[r][0] for r in vq]
                cl = [-O(slq[mq[a]], slq[mq[b]]) for a, b in req_edges if slq[mq[a]] // 3 != slq[mq[b]] // 3]
                cl.append(E(slq[mq[u0]], slq[mq[e1]]))
                solver.add_clause(cl); st['cls_ex'] += 1
            st['filt_s'] += time.time() - tf
            continue

        # B: certified core embedding
        hit = False
        for cc in lib:
            embs = CG.find_core_embeddings(cc, R, adj_g, deg_g, tdeg_g, cap=4, node_limit=3000)
            if embs:
                for phi in embs:
                    cr = CG.choose_best_slots_for_core(cc.edges, phi, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cr]); st['cls_ex'] += 1
                st['ex_emb'] += 1; hit = True; break
        if hit:
            st['filt_s'] += time.time() - tf
            continue

        # C: exact M_lp (verified via standalone V5.verify_core_cert!)
        peeled = CG.peel_deg2(edges)
        mc = None
        if peeled:
            vsp, Rp, elp, adjp, trp, ntep = CC.normalize_graph(peeled)
            mc = CC.try_tier2_M_lp(vsp, Rp, elp, adjp, trp, ntep)
        if mc is not None:
            if mlp_shrunk < 12:
                med, mcert = CG.extract_minimal_mlp_core(peeled)
                if mcert is None: med, mcert = peeled, mc
                mlp_shrunk += 1
            else:
                med, mcert = peeled, mc
            V5.verify_core_cert(mcert)
            vsm, Rm, elm, _, _, _ = CC.normalize_graph(med)
            if small_mlp is None or (Rm, len(elm)) < small_mlp:
                small_mlp = (Rm, len(elm))
            if save_dir and Rm <= save_max_r:
                sd = Path(save_dir); sd.mkdir(parents=True, exist_ok=True)
                nm = f'r5cc_{tag}_mlp_{Rm}v_{len(elm)}e'
                p = sd / f'{nm}.json'
                mcert['label'] = nm
                p.write_text(json.dumps(mcert, separators=(',', ':')))
                saved.append(p.name)
            cr = CG.choose_best_slots_for_core(elm, vsm, slots_of, Om)
            solver.add_clause([-O(sa, sb) for sa, sb in cr]); st['cls_ex'] += 1
            st['ex_mlp'] += 1
            st['filt_s'] += time.time() - tf
            continue

        # D: LM realization!
        st['lm_tested'] += 1
        ok_s, cs, ca, Vmat = CTRL.realize_vec_c3(R, edges, starts=8, seed0=97 * st['lm_tested'], max_nfev=400)
        if not ok_s and ca < 0.05:
            ok_s2, cs2, ca2, Vmat2 = CTRL.realize_vec_c3(R, edges, starts=48, seed0=800000 + 97 * st['lm_tested'], max_nfev=1500)
            if ca2 < ca: ok_s, cs, ca, Vmat = ok_s2, cs2, ca2, Vmat2
        min_lm = min(min_lm, ca)
        if ca < 1e-12:
            Vn = Vmat / np.linalg.norm(Vmat, axis=1, keepdims=True)
            ok_g, msg, moe, surv = CTRL.verify_game_num(Vn, m, n, bases_rays)
            if ok_g and surv == 0:
                found.append({'model': st['models'], 'R': R, 'edges': edges,
                              'bases_rays': [list(b) for b in bases_rays],
                              'cost': float(ca), 'V_re': Vn.real.tolist(), 'V_im': Vn.imag.tolist()})
                status = 'FOUND_CANDIDATE'; break
        if ca < 1e-2:
            unres.append({'model': st['models'], 'R': R, 'edges': edges, 'cost': float(ca)})
        # Try certifying via M_sdp/regamma_sdp if small, else numerical block
        use_ed = peeled if peeled else edges
        vsp, Rp, elp, _, _, _ = CC.normalize_graph(use_ed)
        cr = CG.choose_best_slots_for_core(elp, vsp, slots_of, Om)
        solver.add_clause([-O(sa, sb) for sa, sb in cr])
        st['num_lm'] += 1
        st['filt_s'] += time.time() - tf

    solver.delete()
    ex_tot = st['ex_4b_sl'] + st['ex_4b_q'] + st['ex_emb'] + st['ex_mlp'] + st['ex_sdp']
    row = {
        'tag': tag, 'm': m, 'n': n, 'status': status,
        'elapsed_sec': round(time.time() - t0, 2),
        'sat_meta': meta,
        'models': st['models'], 'exact_total': ex_tot,
        'stats': {k: round(v, 3) if isinstance(v, float) else v for k, v in st.items()},
        'min_lm_cost': (None if min_lm == float('inf') else float(min_lm)),
        'small_mlp': list(small_mlp) if small_mlp else None,
        'R_hist': {str(k): v for k, v in sorted(r_hist.items())},
        'saved_tiny_certs': saved,
        'unresolved': unres[:10], 'found': found,
    }
    rr = f'{min(r_hist)}..{max(r_hist)}' if r_hist else '-'
    print(f"  [{tag:24s}] {status:10s} m={st['models']:3d} ex={ex_tot:3d} "
          f"(4b={st['ex_4b_sl']}+{st['ex_4b_q']},emb={st['ex_emb']},mlp={st['ex_mlp']}) "
          f"lm={st['lm_tested']} num={st['num_lm']} min_c={row['min_lm_cost']} "
          f"R={rr} sml={small_mlp} sat={st['sat_s']:.1f}s filt={st['filt_s']:.1f}s", flush=True)
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('shape', choices=['5x8', '6x7'])
    args = ap.parse_args()
    res_dir = HERE / 'results'; res_dir.mkdir(parents=True, exist_ok=True)
    lib = CG.load_certified_library(ROOT / 'round4' / 'proj13' / 'certs')
    save_dir = HERE / f'_sc_cc_{args.shape}'

    if args.shape == '5x8':
        ctrl = verify_cabello_5x9_strengthened()
        (res_dir / 'control_5x9_r5.json').write_text(json.dumps(ctrl, indent=2))
        print("=== Prefix symmetry-breaking benchmark (5x8, 15s each) ===", flush=True)
        bench = []
        for sp, amo in [(None, False), (None, True), (64, True), (32, True), (16, True), (0, True)]:
            bench.append(run_cube(5, 8, f'bench_sp{sp}_amo{int(amo)}',
                                  dict(sym_prefix=sp, eager_sh_amo=amo, min_shared_ab_eq=2),
                                  lib, time_limit=15.0, save_dir=save_dir))
        print("=== Cube-and-conquer partition (5x8, sym_prefix=16, eager_sh_amo=True) ===", flush=True)
        cubes = [
            ('5x8_d0_aa0_R20_29', dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, exact_aa_sh=0, min_rays=20, max_rays=29)),
            ('5x8_d0_aa0_R30_39', dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, exact_aa_sh=0, min_rays=30, max_rays=39)),
            ('5x8_d0_aage1_R20_29', dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, min_aa_sh=1, min_rays=20, max_rays=29)),
            ('5x8_d0_aage1_R30_39', dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=0, min_aa_sh=1, min_rays=30, max_rays=39)),
            ('5x8_d1_R19_27', dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=1, min_rays=19, max_rays=27)),
            ('5x8_d1_R28_36', dict(sym_prefix=16, min_shared_ab_eq=2, exact_ab_id=1, min_rays=28, max_rays=36)),
            ('5x8_dge2_R16_25', dict(sym_prefix=16, min_shared_ab_eq=2, min_ab_id=2, min_rays=16, max_rays=25)),
            ('5x8_dge2_R26_33', dict(sym_prefix=16, min_shared_ab_eq=2, min_ab_id=2, min_rays=26, max_rays=33)),
            ('5x8_a0star_332_aa0', dict(exact_aa_sh=0, a0_star_profile=(3, 3, 2))),
            ('5x8_a0star_422_aa0', dict(exact_aa_sh=0, a0_star_profile=(4, 2, 2))),
            ('5x8_a0star_431_aa0', dict(exact_aa_sh=0, a0_star_profile=(4, 3, 1))),
        ]
        crows = [run_cube(5, 8, tg, kw, lib, time_limit=16.0, save_dir=save_dir) for tg, kw in cubes]
        (res_dir / 'cube_cegar_5x8.json').write_text(json.dumps({'benchmark': bench, 'cubes': crows}, indent=2))
    else:
        print("=== Prefix symmetry-breaking benchmark (6x7, 15s each) ===", flush=True)
        bench = []
        for sp, amo in [(None, False), (None, True), (32, True), (16, True), (0, True)]:
            bench.append(run_cube(6, 7, f'bench_sp{sp}_amo{int(amo)}',
                                  dict(sym_prefix=sp, eager_sh_amo=amo, force_shared_ab=False),
                                  lib, time_limit=15.0, save_dir=save_dir))
        print("=== Cube-and-conquer partition (6x7, sym_prefix=16, eager_sh_amo=True) ===", flush=True)
        cubes = [
            ('6x7_ab0', dict(sym_prefix=16, force_shared_ab=False, max_ab_eq=0)),
            ('6x7_d0_aa0_R20_29', dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, exact_aa_sh=0, min_rays=20, max_rays=29)),
            ('6x7_d0_aa0_R30_38', dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, exact_aa_sh=0, min_rays=30, max_rays=38)),
            ('6x7_d0_aage1_R20_29', dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, min_aa_sh=1, min_rays=20, max_rays=29)),
            ('6x7_d0_aage1_R30_38', dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=0, min_aa_sh=1, min_rays=30, max_rays=38)),
            ('6x7_d1_R19_27', dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=1, min_rays=19, max_rays=27)),
            ('6x7_d1_R28_36', dict(sym_prefix=16, force_shared_ab=True, exact_ab_id=1, min_rays=28, max_rays=36)),
            ('6x7_dge2_R16_24', dict(sym_prefix=16, force_shared_ab=True, min_ab_id=2, min_rays=16, max_rays=24)),
            ('6x7_dge2_R25_33', dict(sym_prefix=16, force_shared_ab=True, min_ab_id=2, min_rays=25, max_rays=33)),
            ('6x7_a0star_322_aa0', dict(exact_aa_sh=0, a0_star_profile=(3, 2, 2))),
            ('6x7_a0star_331_aa0', dict(exact_aa_sh=0, a0_star_profile=(3, 3, 1))),
        ]
        crows = [run_cube(6, 7, tg, kw, lib, time_limit=16.0, save_dir=save_dir) for tg, kw in cubes]
        (res_dir / 'cube_cegar_6x7.json').write_text(json.dumps({'benchmark': bench, 'cubes': crows}, indent=2))
    print(f"DONE cube_cegar_r5 {args.shape}!", flush=True)


if __name__ == '__main__':
    main()
