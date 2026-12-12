#!/usr/bin/env python3
"""High-throughput diversified CEGAR (preloaded with the certified core library).

Runs without heavy 12k-clause full lex-leader symmetry breaking (or with targeted
sub-family constraints: R=31, R=33, R=35, ab_eq=0 for 6x7, A_0-star for 5x8/6x7)
so CaDiCaL reaches MUCH higher model throughput (hundreds of models per minute),
exposing sparser / higher-R patterns that test whether ANY model survives the exact
4-basis + embed + M_lp cascade and reaches LM realization!

Every M_lp / M_sdp / regamma_sdp / pole_4basis block is strictly verified in exact
integer arithmetic via `verify_proj13_certs.verify_cert` BEFORE adding its clause.
Newly discovered small cores (R <= save_max_r) and any new SDP/pole cores are saved
to `--save-dir` as standalone verifiable JSON certificates.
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
from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cegar_proj13 as CG
import certify_core as CC
import run_control_5x9 as CTRL
import symbreak_proj as SB
import verify_proj13_certs as VER


def run_ht(m, n, tag, time_limit=120.0,
           use_symbreak=False, force_shared_ab=None, min_shared_ab_eq=None,
           max_rays=None, exact_rays=None, exact_ab_eq=None, max_ab_eq=None,
           min_rays=None, a0_star=False, no_ab_identical=False,
           certs_dir=None, save_dir=None, save_max_r=15, max_lib_size=120,
           max_lm_extract=6, skip_mlp_shrink_after=35,
           out_path=None):
    t0 = time.time()
    lib = CG.load_certified_library(certs_dir or (HERE / 'certs'))
    save_path = Path(save_dir) if save_dir else None
    if save_path:
        save_path.mkdir(parents=True, exist_ok=True)

    cnf, pool, O, E, meta = SB.build_sat_sym(
        m, n, no_dup_bases=True,
        force_shared_ab=force_shared_ab,
        min_shared_ab_eq=min_shared_ab_eq,
        use_symbreak=use_symbreak,
        include_star=False,
        max_rays=max_rays,
        exact_rays=exact_rays,
        exact_ab_shared_eq=exact_ab_eq,
        max_ab_shared_eq=max_ab_eq,
    )
    S = 3 * (m + n)
    if no_ab_identical:
        for x in range(m):
            for y in range(n):
                X = [3 * x + i for i in range(3)]
                Y = [3 * (m + y) + j for j in range(3)]
                for i, ip in itertools.combinations(range(3), 2):
                    for j, jp in itertools.permutations(range(3), 2):
                        cnf.append([-E(X[i], Y[j]), -E(X[ip], Y[jp])])
    if min_rays is not None:
        from pysat.card import CardEnc, EncType
        rep_vars = []
        for p in range(S):
            prev = [E(q, p) for q in range(p) if q // 3 != p // 3]
            if not prev:
                rv = pool.id(('MINR_T', p)); cnf.append([rv])
            else:
                rv = pool.id(('MINR', p))
                for l in prev:
                    cnf.append([-rv, -l])
                cnf.append([rv] + prev)
            rep_vars.append(rv)
        cnf.extend(CardEnc.atleast(lits=rep_vars, bound=min_rays, vpool=pool, encoding=EncType.seqcounter).clauses)
    if a0_star:
        for y in range(n):
            b0 = 3 * (m + y)
            cnf.append([E(0, b0), E(1, b0), E(2, b0)])
        for y in range(n - 1):
            by, by1 = 3 * (m + y), 3 * (m + y + 1)
            cnf.append([-E(1, by), -E(0, by1)])
            cnf.append([-E(2, by), E(2, by1)])

    solver = Solver(name='cadical195', bootstrap_with=cnf.clauses)
    stats = {
        'models': 0,
        'ex_4b_slot': 0, 'ex_4b_quot': 0, 'ex_embed': 0,
        'ex_mlp': 0, 'ex_msdp': 0, 'ex_extracted': 0,
        'num_lm': 0,
        'lm_tested': 0, 'lm_deep': 0,
        'clauses_exact': 0, 'clauses_num': 0,
        'sat_s': 0.0, 'embed_s': 0.0, 'mlp_s': 0.0, 'lm_s': 0.0, 'cert_s': 0.0,
    }
    min_lm_cost = float('inf')
    r_hist = defaultdict(int)
    ab_hist = defaultdict(int)
    smallest_mlp = None
    saved_certs = []
    lm_cores_uncert = []
    unresolved = []
    found = []
    status = 'TIME_LIMIT'
    n_ext = 0
    mlp_shrunk = 0

    def maybe_save(cert, prefix):
        VER.verify_cert(cert)
        cc = CG.CompiledCore(prefix, cert['R'], cert['edges'], method=cert['method'])
        for ex in lib:
            if cc.is_iso_to(ex):
                return ex, False
        if len(lib) < max_lib_size or (cc.R < lib[-1].R):
            lib.append(cc)
            lib.sort(key=lambda c: (c.R, len(c.edges)))
            if len(lib) > max_lib_size:
                lib.pop()
        did_save = False
        if save_path and (cert['method'] != 'M_lp' or cert['R'] <= save_max_r):
            p = save_path / f'{prefix}_{cert["R"]}v_{len(cert["edges"])}e.json'
            k = 1
            while p.exists():
                p = save_path / f'{prefix}_{cert["R"]}v_{len(cert["edges"])}e_{k}.json'
                k += 1
            cert['label'] = p.stem
            p.write_text(json.dumps(cert, separators=(',', ':')))
            saved_certs.append({'file': p.name, 'R': cert['R'], 'edges': len(cert['edges']),
                                'method': cert['method'], 'rhs': cert.get('exact_summary', {}).get('rhs')})
            did_save = True
        return cc, did_save

    while time.time() - t0 < time_limit:
        ts = time.time()
        sat = None
        while time.time() - t0 < time_limit:
            solver.conf_budget(40000)
            sat = solver.solve_limited()
            if sat is not None:
                break
        stats['sat_s'] += time.time() - ts
        if sat is None:
            break
        if not sat:
            status = 'EXACT_UNSAT' if stats['num_lm'] == 0 else 'NUMERICAL_UNSAT'
            print(f"  *** [{tag}] {status} after {stats['models']} models ({time.time()-t0:.2f}s)! ***", flush=True)
            break

        stats['models'] += 1
        Om, Em = SB.decode_model(solver.get_model(), m, n, O, E)
        s2r, R, edges, bases_rays = CTRL.collapse_classes(Om, Em)
        r_hist[R] += 1
        ab_eq = sum(1 for p in range(3 * m) for q in range(3 * m, S) if Em[p][q])
        ab_hist[ab_eq] += 1
        slots_of = [[] for _ in range(R)]
        for sl, r in enumerate(s2r):
            slots_of[r].append(sl)

        # A1: slot 4-basis
        viols = CG.find_all_4basis_slot_viols(m, n, Om, Em, cap=40)
        if viols:
            stats['ex_4b_slot'] += 1
            for (e2, e2p, x, xp, z, e0, y, u0, t, e1, w, u1) in viols:
                solver.add_clause([-E(e2, e2p), -E(x, xp), -O(z, e0), -O(y, u0), -O(t, e1), -O(w, u1), E(u0, e1)])
                stats['clauses_exact'] += 1
            continue

        adj_g, deg_g, tdeg_g = CG.graph_invariants(R, edges)

        # A2: quotient 4-basis
        qviols = CG.find_quotient_4basis_viols(R, edges, adj_g, cap=10)
        if qviols:
            stats['ex_4b_quot'] += 1
            for req_edges, (u0, e1) in qviols:
                verts_q = sorted({v for e in req_edges for v in e} | {u0, e1})
                mp_q = {v: i for i, v in enumerate(verts_q)}
                sl_q = [slots_of[r][0] for r in verts_q]
                cl = [-O(sl_q[mp_q[a]], sl_q[mp_q[b]]) for a, b in req_edges if sl_q[mp_q[a]] // 3 != sl_q[mp_q[b]] // 3]
                cl.append(E(sl_q[mp_q[u0]], sl_q[mp_q[e1]]))
                solver.add_clause(cl)
                stats['clauses_exact'] += 1
            continue

        # B: certified core embedding (fast node limit so embed stays <2ms!)
        te = time.time()
        hit = False
        for cc in lib:
            embs = CG.find_core_embeddings(cc, R, adj_g, deg_g, tdeg_g, cap=4, node_limit=4000)
            if embs:
                for phi in embs:
                    cross = CG.choose_best_slots_for_core(cc.edges, phi, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cross])
                    stats['clauses_exact'] += 1
                stats['ex_embed'] += 1
                hit = True
                break
        stats['embed_s'] += time.time() - te
        if hit:
            continue

        # C: exact M_lp Farkas LP
        tm = time.time()
        peeled = CG.peel_deg2(edges)
        mc = None
        if peeled:
            vsp, Rp, elp, adjp, trisp, ntep = CC.normalize_graph(peeled)
            mc = CC.try_tier2_M_lp(vsp, Rp, elp, adjp, trisp, ntep)
        if mc is not None:
            if mlp_shrunk < skip_mlp_shrink_after:
                min_ed, min_cert = CG.extract_minimal_mlp_core(peeled)
                if min_cert is None:
                    min_ed, min_cert = peeled, mc
                mlp_shrunk += 1
            else:
                min_ed, min_cert = peeled, mc
            VER.verify_cert(min_cert)
            vsm, Rm, elm, _, _, _ = CC.normalize_graph(min_ed)
            if smallest_mlp is None or (Rm, len(elm)) < smallest_mlp:
                smallest_mlp = (Rm, len(elm))
            if Rm <= 20:
                cc_n, did_s = maybe_save(min_cert, f'r4ht_{tag}_mlp')
                if did_s:
                    print(f"  [{tag}] m={stats['models']:4d} SAVED TINY EXACT M_lp CORE {Rm}v/{len(elm)}e! [{time.time()-t0:.1f}s]", flush=True)
            cross = CG.choose_best_slots_for_core(elm, vsm, slots_of, Om)
            solver.add_clause([-O(sa, sb) for sa, sb in cross])
            stats['clauses_exact'] += 1
            stats['ex_mlp'] += 1
            stats['mlp_s'] += time.time() - tm
            continue
        stats['mlp_s'] += time.time() - tm

        # D: LM realization!
        tl = time.time()
        stats['lm_tested'] += 1
        ok_s, cs, ca, Vmat = CTRL.realize_vec_c3(R, edges, starts=6, seed0=100 * stats['lm_tested'], max_nfev=300)
        if not ok_s and ca < 0.05:
            stats['lm_deep'] += 1
            ok_s2, cs2, ca2, Vmat2 = CTRL.realize_vec_c3(R, edges, starts=48, seed0=700000 + 100 * stats['lm_tested'], max_nfev=1500)
            if ca2 < ca:
                ok_s, cs, ca, Vmat = ok_s2, cs2, ca2, Vmat2
        stats['lm_s'] += time.time() - tl
        if ca < min_lm_cost:
            min_lm_cost = ca

        if ca < 1e-12:
            Vn = Vmat / np.linalg.norm(Vmat, axis=1, keepdims=True)
            ok_g, msg, moe, surv = CTRL.verify_game_num(Vn, m, n, bases_rays)
            if ok_g and surv == 0:
                print(f"  !!! [{tag}] REALIZED GAME m={stats['models']} R={R} |E|={len(edges)} ca={ca:.2e} {msg} !!!", flush=True)
                found.append({'model': stats['models'], 'R': R, 'edges': edges,
                              'bases_rays': [list(b) for b in bases_rays],
                              'cost': float(ca), 'max_orth_err': moe, 'surv': surv,
                              'V_re': Vn.real.tolist(), 'V_im': Vn.imag.tolist()})
                status = 'FOUND_CANDIDATE'
                break
        if ca < 1e-2:
            print(f"  [!] [{tag}] UNRESOLVED near-miss m={stats['models']} R={R} |E|={len(edges)} ca={ca:.3e}", flush=True)
            unresolved.append({'model': stats['models'], 'R': R, 'edges': edges,
                               'bases_rays': [list(b) for b in bases_rays], 'cost': float(ca)})

        # E: extract & certify up to max_lm_extract minimal cores
        done = False
        if n_ext < max_lm_extract and peeled and (time.time() - t0 < time_limit - 12.0):
            tc = time.time()
            n_ext += 1
            med, mca = CG.extract_minimal_lm_core(peeled, seed0=5500 + 41 * stats['models'],
                                                  quick_starts=3, confirm_starts=20, time_cap=7.0)
            if med is not None:
                vsm, Rm, elm, _, _, _ = CC.normalize_graph(med)
                cert = CC.certify_core(med, try_qab=False, verbose=False, label=f'r4ht_{tag}_c{n_ext}')
                if cert is not None:
                    maybe_save(cert, f'r4ht_{tag}_{cert["method"]}')
                    cross = CG.choose_best_slots_for_core(elm, vsm, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cross])
                    stats['clauses_exact'] += 1
                    stats['ex_extracted'] += 1
                    done = True
                    print(f"  [{tag}] m={stats['models']:4d} R={R:2d} ca={ca:.3f} -> NEW EXACT CORE "
                          f"{Rm}v/{len(elm)}e ({cert['method']}) [{time.time()-tc:.1f}s]", flush=True)
                else:
                    lm_cores_uncert.append({'model': stats['models'], 'R': Rm, 'edges': len(elm),
                                            'cost': mca, 'cedges': [list(e) for e in med]})
                    cross = CG.choose_best_slots_for_core(elm, vsm, slots_of, Om)
                    solver.add_clause([-O(sa, sb) for sa, sb in cross])
                    stats['clauses_num'] += 1
                    stats['num_lm'] += 1
                    done = True
                    print(f"  [{tag}] m={stats['models']:4d} R={R:2d} ca={ca:.3f} -> uncert core {Rm}v/{len(elm)}e [{time.time()-tc:.1f}s]", flush=True)
            stats['cert_s'] += time.time() - tc
        if not done:
            use_ed = peeled if peeled else edges
            vsp, _, elp, _, _, _ = CC.normalize_graph(use_ed)
            cross = CG.choose_best_slots_for_core(elp, vsp, slots_of, Om)
            solver.add_clause([-O(sa, sb) for sa, sb in cross])
            stats['clauses_num'] += 1
            stats['num_lm'] += 1

        if stats['models'] % 100 == 0:
            ex_t = stats['ex_4b_slot'] + stats['ex_4b_quot'] + stats['ex_embed'] + stats['ex_mlp'] + stats['ex_extracted']
            print(f"  [{tag}] m={stats['models']:4d} ex={ex_t} (4b={stats['ex_4b_slot']}+{stats['ex_4b_quot']},"
                  f"emb={stats['ex_embed']},mlp={stats['ex_mlp']},ext={stats['ex_extracted']}) "
                  f"num={stats['num_lm']} min_c={min_lm_cost if min_lm_cost<1e9 else None} [{time.time()-t0:.1f}s]", flush=True)

    solver.delete()
    ex_t = stats['ex_4b_slot'] + stats['ex_4b_quot'] + stats['ex_embed'] + stats['ex_mlp'] + stats['ex_extracted']
    res = {
        'tag': tag, 'm': m, 'n': n, 'status': status,
        'elapsed_sec': round(time.time() - t0, 2),
        'exact_total': ex_t,
        'all_blocks_exact': (stats['num_lm'] == 0),
        'stats': {k: round(v, 3) if isinstance(v, float) else v for k, v in stats.items()},
        'min_lm_cost': (None if min_lm_cost == float('inf') else float(min_lm_cost)),
        'smallest_mlp': list(smallest_mlp) if smallest_mlp else None,
        'R_hist': {str(k): v for k, v in sorted(r_hist.items())},
        'ab_hist': {str(k): v for k, v in sorted(ab_hist.items())},
        'saved_certs': saved_certs,
        'uncertified_cores': lm_cores_uncert,
        'unresolved_count': len(unresolved),
        'unresolved': unresolved[:20],
        'found_count': len(found),
        'found': found,
    }
    print(f"DONE [{tag}]: {status} models={stats['models']} ex={ex_t} "
          f"(4b={stats['ex_4b_slot']}+{stats['ex_4b_quot']},emb={stats['ex_embed']},mlp={stats['ex_mlp']},ext={stats['ex_extracted']}) "
          f"lm_tested={stats['lm_tested']} num={stats['num_lm']} min_c={res['min_lm_cost']} "
          f"small_mlp={smallest_mlp} R_range=({min(r_hist) if r_hist else None}..{max(r_hist) if r_hist else None}) "
          f"saved={len(saved_certs)} unres={len(unresolved)} found={len(found)} [{res['elapsed_sec']}s]", flush=True)
    if out_path:
        Path(out_path).parent.mkdir(parents=True, exist_ok=True)
        Path(out_path).write_text(json.dumps(res, indent=2))
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('job', choices=['5x8_ht', '6x7_ht', '5x8_slices', '6x7_slices'])
    args = ap.parse_args()
    res_dir = HERE / 'results'
    if args.job == '5x8_ht':
        run_ht(5, 8, '5x8_ht', time_limit=120.0, force_shared_ab=True, min_shared_ab_eq=2,
               save_dir=HERE / '_stage_ht_58', save_max_r=14, max_lm_extract=5,
               out_path=res_dir / 'ht_5x8.json')
    elif args.job == '6x7_ht':
        run_ht(6, 7, '6x7_ht', time_limit=120.0, force_shared_ab=False,
               save_dir=HERE / '_stage_ht_67', save_max_r=14, max_lm_extract=5,
               out_path=res_dir / 'ht_6x7.json')
    elif args.job == '5x8_slices':
        out = {}
        for tag, kw in [
            ('5x8_ht_minR30', dict(min_rays=30, force_shared_ab=True, min_shared_ab_eq=2, time_limit=28, max_lm_extract=2)),
            ('5x8_ht_minR32', dict(min_rays=32, force_shared_ab=True, min_shared_ab_eq=2, time_limit=28, max_lm_extract=2)),
            ('5x8_ht_minR34', dict(min_rays=34, force_shared_ab=True, min_shared_ab_eq=2, time_limit=22, max_lm_extract=1)),
            ('5x8_ht_no_ab_id', dict(no_ab_identical=True, force_shared_ab=True, min_shared_ab_eq=2, time_limit=24, max_lm_extract=2)),
            ('5x8_ht_ab_eq2', dict(exact_ab_eq=2, force_shared_ab=True, time_limit=20, max_lm_extract=1)),
        ]:
            out[tag] = run_ht(5, 8, tag, save_dir=HERE / '_stage_ht_s58', save_max_r=14,
                              out_path=res_dir / f'{tag}.json', **kw)
        (res_dir / 'ht_slices_5x8.json').write_text(json.dumps(out, indent=2))
    elif args.job == '6x7_slices':
        out = {}
        for tag, kw in [
            ('6x7_ht_ab0', dict(max_ab_eq=0, force_shared_ab=False, time_limit=30, max_lm_extract=2)),
            ('6x7_ht_minR30', dict(min_rays=30, force_shared_ab=False, time_limit=25, max_lm_extract=2)),
            ('6x7_ht_minR33', dict(min_rays=33, force_shared_ab=False, time_limit=25, max_lm_extract=2)),
            ('6x7_ht_minR36', dict(min_rays=36, force_shared_ab=False, time_limit=20, max_lm_extract=1)),
            ('6x7_ht_no_ab_id', dict(no_ab_identical=True, force_shared_ab=False, time_limit=22, max_lm_extract=2)),
        ]:
            out[tag] = run_ht(6, 7, tag, save_dir=HERE / '_stage_ht_s67', save_max_r=14,
                              out_path=res_dir / f'{tag}.json', **kw)
        (res_dir / 'ht_slices_6x7.json').write_text(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
