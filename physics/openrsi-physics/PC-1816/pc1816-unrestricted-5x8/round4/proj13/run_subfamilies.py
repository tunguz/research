#!/usr/bin/env python3
"""Structured sub-family CEGAR sweeps for 5x8 and 6x7 (with 5x9 Cabello control).

Tests:
  - For 5x8:
      1. Pure SAT confirmation of ab_shared_eq = 0 and ab_shared_eq = 1 (exact UNSAT,
         matching the exact arithmetic necessity theorem sum E(a,b) >= 2).
      2. Small distinct ray counts: R <= 24 (exact-only attempt!), R <= 26, R <= 28,
         exact R = 31 (Cabello-analog 39 - 8 = 31), R <= 33 (Cabello 5x9 is at R = 33).
      3. Shared-ray slices: exact ab_shared_eq = 2, min_ab_pairs = 8 (every Bob basis
         shares a ray with Alice), and Cabello-star (A_0 shares a ray with all 8 Bob bases,
         with Cabello 5x9 tested in the exact same A_0-star encoding as positive control!).
      4. Cabello 5x9 positive control at exact_rays = 33.
  - For 6x7:
      1. Zero Alice-Bob shared rays (max_ab_eq = 0 — the open regime where 7*125=875>=729!).
      2. Small shared rays (exact_ab_eq = 1) and high shared rays (min_ab_pairs = 7).
      3. Small distinct ray counts: R <= 18 (exact-only attempt!), R <= 20, R <= 22,
         R <= 24, R <= 26, R <= 28, R <= 30, R <= 32.
      4. A_0-star (A_0 shares a ray with all 7 Bob bases).
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')

import argparse
import itertools
import json
import sys
import time
from pathlib import Path

import numpy as np
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cegar_proj13 as CG
import run_control_5x9 as CTRL
import symbreak_proj as SB
import verify_proj13_certs as VER


def run_a0_star_control_5x9():
    """Confirm Cabello 5x9 belongs to the A_0-star family (every Bob basis shares a ray with A_0)."""
    rays, norms, orth, bases = VER.build_e57_exact()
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
    # Check every Bob basis shares a ray with A_0 (slots 0,1,2)
    counts = [sum(1 for y in range(9) if any(Em[i][15 + 3 * y + j] for j in range(3))) for i in range(3)]
    assert counts == [3, 3, 3], f"unexpected Cabello A_0-star counts {counts}"
    # Verify canonicalization keeps A_0 sharing with all 9 Bob bases (since A_0 is unique basis sharing with Bob)
    _, Oc, Ec, _ = SB.canonicalize_to_symbreak(5, 9, Om, Em, include_star=False, prefer_shared_ab=True)
    counts_c = [sum(1 for y in range(9) if any(Ec[i][15 + 3 * y + j] for j in range(3))) for i in range(3)]
    assert counts_c == [3, 3, 3], f"canonical Cabello A_0-star counts {counts_c}"
    # Also check B_y[0] == A_0[i] after canonicalization!
    cnf, pool, O, E, _ = SB.build_sat_sym(5, 9, force_shared_ab=True, min_shared_ab_eq=2,
                                          use_symbreak=True, include_star=False, exact_rays=33)
    for y in range(9):
        cnf.append([E(i, 15 + 3 * y + j) for i in range(3) for j in range(3)])
    assump = [O(p, q) if Oc[p][q] else -O(p, q) for p in range(42) for q in range(p + 1, 42) if p // 3 != q // 3]
    assump += [E(p, q) if Ec[p][q] else -E(p, q) for p in range(42) for q in range(p + 1, 42) if p // 3 != q // 3]
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        assert s.solve(assumptions=assump)
    # Also check exact monotone B_y[0] in A_0 encoding used in run_a0_star_cegar!
    cnf_m, _, Om_v, Em_v, _ = SB.build_sat_sym(5, 9, no_dup_bases=True, force_shared_ab=True,
                                               min_shared_ab_eq=9, use_symbreak=False, exact_rays=33)
    for y in range(9):
        b0 = 15 + 3 * y
        cnf_m.append([Em_v(0, b0), Em_v(1, b0), Em_v(2, b0)])
    for y in range(8):
        by, by1 = 15 + 3 * y, 15 + 3 * (y + 1)
        cnf_m.append([-Em_v(1, by), -Em_v(0, by1)])
        cnf_m.append([-Em_v(2, by), Em_v(2, by1)])
    assump_m = [Om_v(p, q) if Oc[p][q] else -Om_v(p, q) for p in range(42) for q in range(p + 1, 42) if p // 3 != q // 3]
    assump_m += [Em_v(p, q) if Ec[p][q] else -Em_v(p, q) for p in range(42) for q in range(p + 1, 42) if p // 3 != q // 3]
    with Solver(name='cadical195', bootstrap_with=cnf_m.clauses) as sm:
        assert sm.solve(assumptions=assump_m), "canonical Cabello failed monotone A_0-star encoding!"
    return {'cabello_5x9_a0_star_counts': counts_c, 'exact_rays': 33, 'sat_ok': True, 'monotone_ok': True}


def run_a0_star_cegar(m, n, time_limit, certs_dir, out_path, tag, exact_rays=None):
    """CEGAR restricted to A_0-star: every Bob basis y shares >= 1 ray with Alice basis A_0."""
    t0 = time.time()
    lib = CG.load_certified_library(certs_dir)
    cnf, pool, O, E, meta = SB.build_sat_sym(
        m, n, no_dup_bases=True, force_shared_ab=True,
        min_shared_ab_eq=n, use_symbreak=False, exact_rays=exact_rays
    )
    # Break Bob outcome symmetry WLOG inside A_0-star: B_y[0] is the shared ray in A_0!
    # Also sort B_y by which A_0 outcome i in {0,1,2} it shares (monotone non-decreasing c_y)!
    # Soundness: permute outcomes within each B_y so B_y[0] in A_0, then permute Bob bases
    # so c_0 <= c_1 <= ... <= c_{n-1}, then permute outcomes of A_0 so count(0) >= count(1) >= count(2).
    for y in range(n):
        b0 = 3 * (m + y)
        cnf.append([E(0, b0), E(1, b0), E(2, b0)])
    # Monotone c_y: if B_y[0] = A_0[1] then B_{y+1}[0] != A_0[0]; if B_y[0] = A_0[2] then B_{y+1}[0] = A_0[2]
    for y in range(n - 1):
        by, by1 = 3 * (m + y), 3 * (m + y + 1)
        cnf.append([-E(1, by), -E(0, by1)])
        cnf.append([-E(2, by), E(2, by1)])

    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    models = 0; ex_4b = 0; ex_emb = 0; ex_mlp = 0; ex_ext = 0; num_lm = 0
    min_cost = float('inf'); unres = []; found = []; new_certs = []
    status = 'TIME_LIMIT'
    n_ext = 0
    S = 3 * (m + n)
    while time.time() - t0 < time_limit:
        sat = None
        while time.time() - t0 < time_limit:
            solver.conf_budget(30000)
            sat = solver.solve_limited()
            if sat is not None:
                break
        if sat is None:
            break
        if not sat:
            status = 'EXACT_UNSAT' if num_lm == 0 else 'NUMERICAL_UNSAT'
            break
        models += 1
        Om, Em = SB.decode_model(solver.get_model(), m, n, O, E)
        s2r, R, edges, bases_rays = CTRL.collapse_classes(Om, Em)
        slots_of = [[] for _ in range(R)]
        for sl, r in enumerate(s2r):
            slots_of[r].append(sl)

        viols = CG.find_all_4basis_slot_viols(m, n, Om, Em, cap=40)
        if viols:
            ex_4b += 1
            for (e2, e2p, x, xp, z, e0, y, u0, t, e1, w, u1) in viols:
                solver.add_clause([-E(e2, e2p), -E(x, xp), -O(z, e0), -O(y, u0), -O(t, e1), -O(w, u1), E(u0, e1)])
            continue

        adj_g, deg_g, tdeg_g = CG.graph_invariants(R, edges)
        hit = False
        for cc in lib:
            embs = CG.find_core_embeddings(cc, R, adj_g, deg_g, tdeg_g, cap=6, node_limit=25000)
            if embs:
                ex_emb += 1
                for phi in embs:
                    cross = CG.choose_best_slots_for_core(cc.edges, phi, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cross])
                hit = True
                break
        if hit:
            continue

        peeled = CG.peel_deg2(edges)
        if peeled:
            vsp, Rp, elp, adjp, trisp, ntep = CG.CC.normalize_graph(peeled)
            mc = CG.CC.try_tier2_M_lp(vsp, Rp, elp, adjp, trisp, ntep)
            if mc is not None:
                min_ed, min_cert = CG.extract_minimal_mlp_core(peeled)
                if min_cert is None:
                    min_ed, min_cert = peeled, mc
                cc_n, _ = CG.register_new_cert(min_cert, lib, certs_dir, f'r4_{tag}_mlp_m{models}', new_certs)
                ex_mlp += 1
                vsm, _, elm, _, _, _ = CG.CC.normalize_graph(min_ed)
                cross = CG.choose_best_slots_for_core(elm, vsm, slots_of, Om)
                solver.add_clause([-O(sa, sb) for sa, sb in cross])
                continue

        ok_s, cs, ca, Vmat = CTRL.realize_vec_c3(R, edges, starts=6, seed0=77 * models, max_nfev=300)
        if not ok_s and ca < 0.05:
            ok_s2, cs2, ca2, Vmat2 = CTRL.realize_vec_c3(R, edges, starts=48, seed0=900000 + 77 * models, max_nfev=1500)
            if ca2 < ca:
                ok_s, cs, ca, Vmat = ok_s2, cs2, ca2, Vmat2
        min_cost = min(min_cost, ca)
        if ca < 1e-12:
            Vn = Vmat / np.linalg.norm(Vmat, axis=1, keepdims=True)
            ok_g, msg, moe, surv = CTRL.verify_game_num(Vn, m, n, bases_rays)
            if ok_g and surv == 0:
                found.append({'model': models, 'R': R, 'edges': edges, 'bases_rays': [list(b) for b in bases_rays],
                              'cost': float(ca), 'V_re': Vn.real.tolist(), 'V_im': Vn.imag.tolist()})
                status = 'FOUND_CANDIDATE'
                break
        if ca < 1e-2:
            unres.append({'model': models, 'R': R, 'edges': edges, 'cost': float(ca)})
        # Extract up to 2 cores per A_0-star run
        done_blk = False
        if n_ext < 2 and peeled and time.time() - t0 < time_limit - 8.0:
            n_ext += 1
            med, _ = CG.extract_minimal_lm_core(peeled, seed0=3333 + models, quick_starts=3, confirm_starts=16, time_cap=6.0)
            if med is not None:
                cert = CG.CC.certify_core(med, try_qab=False, verbose=False, label=f'r4_{tag}_c{n_ext}')
                if cert is not None:
                    vsm, Rm, elm, _, _, _ = CG.CC.normalize_graph(med)
                    CG.register_new_cert(cert, lib, certs_dir, f'r4_{tag}_{cert["method"]}_{Rm}v_{len(elm)}e', new_certs)
                    cross = CG.choose_best_slots_for_core(elm, vsm, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cross])
                    ex_ext += 1
                    done_blk = True
        if not done_blk:
            use_ed = peeled if peeled else edges
            vsp, _, elp, _, _, _ = CG.CC.normalize_graph(use_ed)
            cross = CG.choose_best_slots_for_core(elp, vsp, slots_of, Om)
            solver.add_clause([-O(sa, sb) for sa, sb in cross])
            num_lm += 1
    solver.delete()
    res = {
        'tag': tag, 'm': m, 'n': n, 'exact_rays': exact_rays, 'status': status,
        'all_blocks_exact': (num_lm == 0), 'elapsed_sec': round(time.time() - t0, 2),
        'models': models, 'ex_4b': ex_4b, 'ex_emb': ex_emb, 'ex_mlp': ex_mlp,
        'ex_ext': ex_ext, 'num_lm': num_lm,
        'min_lm_cost': (None if min_cost == float('inf') else float(min_cost)),
        'new_certs': new_certs, 'unresolved': unres, 'found': found,
    }
    print(f"  DONE [{tag}]: {status} models={models} ex={ex_4b+ex_emb+ex_mlp+ex_ext} "
          f"(4b={ex_4b},emb={ex_emb},mlp={ex_mlp},ext={ex_ext}) num={num_lm} "
          f"min_cost={res['min_lm_cost']} ({res['elapsed_sec']}s)", flush=True)
    if out_path:
        Path(out_path).write_text(json.dumps(res, indent=2))
    return res


def main():
    import numpy as np  # ensure available inside module scope if needed
    globals()['np'] = np
    ap = argparse.ArgumentParser()
    ap.add_argument('shape', choices=['5x8', '6x7'])
    ap.add_argument('--certs-dir', required=True)
    ap.add_argument('--out', required=True)
    args = ap.parse_args()

    out_dir = Path(args.out).parent
    out_dir.mkdir(parents=True, exist_ok=True)
    results = {}

    if args.shape == '5x8':
        results['control_5x9_a0_star'] = run_a0_star_control_5x9()
        print('[Control] 5x9 Cabello A_0-star:', results['control_5x9_a0_star'], flush=True)

        # Quick SAT checks for exact_ab_eq = 0 and 1 (without symbreak for fastest conflict refutation!)
        for ab in (0, 1):
            t0 = time.time()
            cnf, _, _, _, meta = SB.build_sat_sym(5, 8, force_shared_ab=False, exact_ab_shared_eq=ab, use_symbreak=False)
            with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
                s.conf_budget(60000)
                r = s.solve_limited()
            dt = round(time.time() - t0, 2)
            print(f'  [5x8 SAT check ab_eq={ab}]: res={r} ({dt}s)', flush=True)
            results[f'sat_ab_eq_{ab}'] = {'ab_shared_eq': ab, 'sat': r, 'elapsed_sec': dt}

        slices = [
            ('5x8_Rle24', dict(max_rays=24, time_limit=22, max_lm_extract=2)),
            ('5x8_Rle26', dict(max_rays=26, time_limit=22, max_lm_extract=2)),
            ('5x8_Rle28', dict(max_rays=28, time_limit=22, max_lm_extract=2)),
            ('5x8_Req31', dict(exact_rays=31, time_limit=22, max_lm_extract=2)),
            ('5x8_Req33', dict(exact_rays=33, time_limit=22, max_lm_extract=2)),
            ('5x8_ab_eq2', dict(exact_ab_shared_eq=2, time_limit=22, max_lm_extract=2)),
            ('5x8_min_ab_pairs8', dict(min_ab_shared_pairs=8, time_limit=22, max_lm_extract=2)),
        ]
        for tag, kw in slices:
            r = CG.run_cegar(
                5, 8, use_symbreak=True, include_star=False,
                force_shared_ab=True, min_shared_ab_eq=(None if 'exact_ab_shared_eq' in kw else 2),
                certs_dir=args.certs_dir, extract_time_cap=6.0,
                out_path=str(out_dir / f'{tag}.json'), run_tag=tag, **kw
            )
            results[tag] = {k: v for k, v in r.items() if k not in ('uncertified_cores',)}

        results['5x8_a0_star'] = run_a0_star_cegar(
            5, 8, time_limit=30, certs_dir=args.certs_dir,
            out_path=str(out_dir / '5x8_a0_star.json'), tag='5x8_a0_star'
        )
        results['5x8_a0_star_R31'] = run_a0_star_cegar(
            5, 8, time_limit=25, certs_dir=args.certs_dir,
            out_path=str(out_dir / '5x8_a0_star_R31.json'), tag='5x8_a0_star_R31', exact_rays=31
        )
    else:
        slices = [
            ('6x7_ab_eq0', dict(max_ab_shared_eq=0, force_shared_ab=False, time_limit=30, max_lm_extract=3)),
            ('6x7_ab_eq1', dict(exact_ab_shared_eq=1, force_shared_ab=True, time_limit=25, max_lm_extract=2)),
            ('6x7_min_ab_pairs7', dict(min_ab_shared_pairs=7, force_shared_ab=True, time_limit=25, max_lm_extract=2)),
            ('6x7_Rle18', dict(max_rays=18, force_shared_ab=False, time_limit=25, max_lm_extract=3)),
            ('6x7_Rle20', dict(max_rays=20, force_shared_ab=False, time_limit=22, max_lm_extract=2)),
            ('6x7_Rle22', dict(max_rays=22, force_shared_ab=False, time_limit=22, max_lm_extract=2)),
            ('6x7_Rle24', dict(max_rays=24, force_shared_ab=False, time_limit=22, max_lm_extract=2)),
            ('6x7_Rle28', dict(max_rays=28, force_shared_ab=False, time_limit=22, max_lm_extract=2)),
            ('6x7_Rle32', dict(max_rays=32, force_shared_ab=False, time_limit=22, max_lm_extract=2)),
        ]
        for tag, kw in slices:
            r = CG.run_cegar(
                6, 7, use_symbreak=True, include_star=False,
                certs_dir=args.certs_dir, extract_time_cap=6.0,
                out_path=str(out_dir / f'{tag}.json'), run_tag=tag, **kw
            )
            results[tag] = {k: v for k, v in r.items() if k not in ('uncertified_cores',)}

        results['6x7_a0_star'] = run_a0_star_cegar(
            6, 7, time_limit=25, certs_dir=args.certs_dir,
            out_path=str(out_dir / '6x7_a0_star.json'), tag='6x7_a0_star'
        )

    Path(args.out).write_text(json.dumps(results, indent=2))
    print(f"Saved combined sweep to {args.out}", flush=True)


if __name__ == '__main__':
    main()
