#!/usr/bin/env python3
"""Definitively decide Peres-33 p7 + 1 (m=8 vs K=6):
  - p7 + b6_0 (all 6 b6_i are in 1 Aut(p7) orbit — verify!)
  - p7 + bisec_0 (all 3 bisec_i are in 1 Aut(p7) orbit — verify!)
  - p7 + tet0 (4-outcome regular tetrahedron POVM!)
  - PLUS check ALL 48 Peres-33 4-outcome real POVMs from round8/mubf6_exact if helpful!
Method:
  1. Take p7's KNOWN exact 7-clique words (where p7 alone needs 7 settings!), and lift
     each of the 7 clique words to the 3 (or 4) extended words in p7 + ext!
  2. Test ALL 3^7 (or 4^7) or greedy selections among those lifted words for a 7-clique
     or a small subset S refuting K=6 via refute_kpart!
  3. Simultaneously run deep CG + MILP hunting for a 6-POVM cover (8x6 = 48 all-real game!).
"""
import itertools
import json
import math
import os
import sys
import time
import warnings

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for p in (
    os.path.join(ROOT, "round4", "lib8to11"),
    os.path.join(ROOT, "round5", "lib8to11"),
    os.path.join(ROOT, "round8", "hunt_alg_povm"),
    os.path.join(ROOT, "search"),
):
    if p not in sys.path:
        sys.path.insert(0, p)

import engine as E
import povm_core_r8 as PC
import run_e57_kpart as RK
from cover import maximal_masks, milp_min_cover


def load_peres():
    p7_path = os.path.join(ROOT, "round8", "hunt_alg_povm", "certs", "peres33_7x7_real_game_r8.json")
    d = json.loads(open(p7_path).read())
    s2 = math.sqrt(2.0)
    def z2_vec(v):
        return np.array([a + b * s2 for a, b in v], dtype=complex)
    p7 = [[z2_vec(r) for r in b] for b in d["alice_z2"]]
    b6 = [[z2_vec(r) for r in b] for b in d["bob_z2"][:6]]
    tet0 = [z2_vec(r) for r in d["bob_z2"][6]]
    bisec = [
        [np.array([1, 0, 0], dtype=complex), np.array([0, 1, 1], dtype=complex), np.array([0, 1, -1], dtype=complex)],
        [np.array([0, 1, 0], dtype=complex), np.array([1, 0, 1], dtype=complex), np.array([1, 0, -1], dtype=complex)],
        [np.array([0, 0, 1], dtype=complex), np.array([1, 1, 0], dtype=complex), np.array([1, -1, 0], dtype=complex)],
    ]
    return p7, b6, bisec, tet0


def main():
    p7, b6, bisec, tet0 = load_peres()

    # 0. Verify O(3, Z) stabilizer of p7 acts transitively on b6 (6 bases) and bisec (3 bases)
    rd7, sd7 = PC.dedup_setting_rays(p7)
    def same_bset(B1, B2):
        return all(any(abs(abs(np.vdot(u/np.linalg.norm(u), v/np.linalg.norm(v))) - 1.0) < 1e-8 for v in B2) for u in B1)
    p7_stab = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1.0, 1.0), repeat=3):
            U = np.zeros((3, 3), dtype=complex)
            for i, (p, sg) in enumerate(zip(perm, signs)):
                U[i, p] = sg
            imgs = [[U @ r for r in B] for B in p7]
            if all(any(same_bset(im, B) for B in p7) for im in imgs):
                p7_stab.append(U)
    print(f"|Stab_{{O(3,Z)}}(p7)| = {len(p7_stab)}")
    b6_orb = {i for U in p7_stab for i, B in enumerate(b6) if same_bset([U @ r for r in b6[0]], B)}
    bis_orb = {i for U in p7_stab for i, B in enumerate(bisec) if same_bset([U @ r for r in bisec[0]], B)}
    tet_inv = all(same_bset([U @ r for r in tet0], tet0) for U in p7_stab)
    print(f"b6 orbit size = {len(b6_orb)}/6, bisec orbit size = {len(bis_orb)}/3, tet0 invariant = {tet_inv}")

    # 1. Find p7's exact 7-clique words (using pair_bound result: we know p7 has a 7-clique!)
    MC7 = PC.build_mc_r8(rd7, sd7, max_exact=20000)
    cone7 = PC.make_cone_safe(MC7)
    # Find ALL words of p7 covered by ONLY 1 of the 7 Bob POVMs b6 + tet0!
    bobs7 = b6 + [tet0]
    bob_masks7 = []
    for B in bobs7:
        cov = MC7.ALL
        for r in B:
            cov &= MC7.hit_mask_vec(r)
        bob_masks7.append(cov)
    # For each Bob y=0..6, find words covered ONLY by y (unique words!)
    uniq_by_bob = []
    for y in range(7):
        others = 0
        for y2 in range(7):
            if y2 != y:
                others |= bob_masks7[y2]
        u = bob_masks7[y] & ~others
        wlist = [i for i in range(MC7.nw) if (u >> i) & 1]
        uniq_by_bob.append(wlist)
    print("p7 unique words per Bob setting (b6[0..5], tet0):", [len(x) for x in uniq_by_bob])

    # Find a 7-clique in p7 choosing 1 unique word per Bob!
    el7 = [MC7.elig_word(i) for i in range(MC7.nw)]
    p7_clq = None
    # Each of the 7 unique pools is tiny! Let's pick a clique!
    pools = [x[:20] for x in uniq_by_bob]
    def find_clq_from_pools(idx, cur):
        if idx == 7:
            return cur
        for w in pools[idx]:
            if all(not cone7.feasible(el7[w] & el7[u]) for u in cur):
                r = find_clq_from_pools(idx + 1, cur + [w])
                if r is not None:
                    return r
        return None
    p7_clq = find_clq_from_pools(0, [])
    print("p7 exact 7-clique:", p7_clq)
    # Also collect up to 6 unique words per Bob (42 words total) as hard seed rays!
    hard_p7_rsets = [MC7.rset_masks[w] for w in (p7_clq or [])]
    all_uniq_p7_rsets = [[MC7.rset_masks[w] for w in x] for x in uniq_by_bob]

    # 2. Now test p7 + b6_0, p7 + bisec_0, p7 + tet0!
    for label, ext in [("b6_0", b6[0]), ("bisec_0", bisec[0]), ("tet0", tet0)]:
        print(f"\n=== Testing p7 + {label} (m=8 vs K=6) ===")
        rd, sd = PC.dedup_setting_rays(p7 + [ext])
        MC = PC.build_mc_r8(rd, sd, max_exact=20000)
        cone = PC.make_cone_safe(MC)
        el = [MC.elig_word(i) for i in range(MC.nw)]

        # Map p7 ray indices to MC ray indices!
        r7_to_mc = []
        for rv in MC7.distinct:
            hit = next(i for i, u in enumerate(MC.distinct) if abs(abs(np.vdot(rv, u)) - 1.0) < 1e-8)
            r7_to_mc.append(hit)
        def map_mask(rm7):
            m = 0
            for r in range(MC7.nr):
                if (rm7 >> r) & 1:
                    m |= 1 << r7_to_mc[r]
            return m

        # Build lifted pools: for each Bob y=0..6, find words of MC whose rayset contains some unique word of y!
        lifted_pools = []
        ext_rays = sd[7]
        rm_to_wi = {rm: wi for wi, rm in enumerate(MC.rset_masks)}
        for y in range(7):
            pool_y = []
            for rm7 in all_uniq_p7_rsets[y]:
                base_m = map_mask(rm7)
                for er in ext_rays:
                    m = base_m | (1 << er)
                    # Find minimal rayset contained in m
                    if m in rm_to_wi:
                        pool_y.append(rm_to_wi[m])
            lifted_pools.append(sorted(set(pool_y)))
        print(f"  lifted unique pools per Bob: {[len(x) for x in lifted_pools]}")

        # Check pairwise incompatibilities among lifted pools!
        # Take up to 15 from each pool and search for 7-clique OR refute_kpart(K=6)!
        seed_pool = []
        for y in range(7):
            # Sort pool_y by smallest elig bitcount
            py = sorted(lifted_pools[y], key=lambda w: el[w].bit_count())
            seed_pool.extend(py[:12])
        seed_pool = list(dict.fromkeys(seed_pool))

        # Check 7-clique in seed_pool!
        clq7 = E.find_clique(MC, cone, seed_pool, 7, budget=60000)
        print(f"  lifted-pool find_clique(7): len={len(clq7)}, clq={clq7}")

        if len(clq7) >= 7:
            print(f"  ==> PROVED min >= 7 (7-clique exists at I_3/3)! No 8x6 = 48 at I_3/3!")
            continue

        # Try 1 word per lifted pool (7 words) for 7-clique, or test all pairs between pools!
        # Also test refute_kpart(K=6) seeded with clq7 + 1-2 from each pool!
        sw_init = list(clq7)
        for y in range(7):
            for w in sorted(lifted_pools[y], key=lambda w: el[w].bit_count())[:3]:
                if w not in sw_init:
                    sw_init.append(w)
        ok6, S6, nd6 = RK.refute_kpart(MC, cone, K=6, seed_wis=sw_init[:21], max_steps=60, node_cap=50000, time_cap=15.0)
        print(f"  kpart(K=6) from lifted pools: refuted={ok6} (|S|={len(S6) if ok6 else 0}, nodes={nd6})")

        if not ok6:
            # WAIT A SECOND! Could a 6-POVM cover ACTUALLY EXIST?!
            # Run LP on JUST the lifted union (<= 200 words) to get exact LP lower bound on this subset!
            sub_words = sorted(set(w for py in lifted_pools for w in py))
            print(f"  Checking exact LP/MILP on {len(sub_words)} lifted unique words (and full MC)...")
            sub_rsets = [MC.rset_masks[w] for w in sub_words]
            MC_sub = E.MinConfig(MC.distinct, MC.settings, rset_masks=sub_rsets, is_complete=False,
                                 precomp_gens=(MC.lines, MC.line_inc))
            cone_sub = PC.make_cone_safe(MC_sub)
            rc_sub = PC.run_cg_rigorous(MC_sub, cone_sub, seed_proj=True, seed_greedy=30,
                                        seconds=25.0, max_iter=150, node_budget=50000, return_cols=True)
            kv_sub, _ = milp_min_cover(rc_sub["cols"], MC_sub.nw, time_limit=10.0)
            print(f"  SUBSET ({len(sub_words)}w) CG: status={rc_sub['status']} lb={rc_sub['best_lb']:.6f} "
                  f"lp_ub={rc_sub['lp_restricted']:.6f} complete={rc_sub['complete']} MILP={kv_sub}")
            if rc_sub["best_lb"] <= 6.01:
                # Test refute_kpart on optimal dual support!
                bmv = rc_sub.get("best_mu_vec")
                if bmv is not None:
                    supp = [int(i) for i in np.argsort(-bmv) if bmv[i] > 1e-6]
                    print(f"  Dual support size={len(supp)}, top weights={[round(float(bmv[i]), 4) for i in supp[:12]]}")
                    ok6b, S6b, nd6b = RK.refute_kpart(MC_sub, cone_sub, K=6, seed_wis=supp[:18],
                                                      max_steps=80, node_cap=80000, time_cap=20.0)
                    print(f"  kpart(K=6) on dual support: refuted={ok6b} (|S|={len(S6b) if ok6b else 0}, nodes={nd6b})")
                    if not ok6b and kv_sub is not None and kv_sub <= 6:
                        print(f"  !!! ALERT: POSSIBLE 6-COVER ON SUBSET! Testing full MC MILP !!!")
                        # Lift sub columns to full MC and run full MILP!
                        full_cols = []
                        for cm in rc_sub["cols"]:
                            Em = E.col_elig(MC_sub, cm)
                            full_cols.append(E.closure_mask(MC, Em))
                        for B in bobs7:
                            cov = MC.ALL
                            for r in B:
                                cov &= MC.hit_mask_vec(r)
                            if cov:
                                full_cols.append(cov)
                        full_cols = maximal_masks(full_cols)
                        kv_full, sol_full = milp_min_cover(full_cols, MC.nw, time_limit=15.0)
                        print(f"  FULL MC MILP with lifted cols: {kv_full}")


if __name__ == "__main__":
    main()
