#!/usr/bin/env python3
"""Part B: Exact Burnside/Polya canonical census of ALL C_4-free Alice A-A ray-sharing
skeletons for 5x8 (20 H_A types) and 6x7 (50 H_A types), Theorem R11-B1 (max_deg >= m-1
unconditional no-go), 60-pattern A-A-sharing CEGAR pilot, and exact LRAT boundary proofs.

Run modes:
  --census-only : Pure stdlib exact Burnside/Polya census (< 5 s, 1 core).
  --pilot       : Runs 60-pattern A-A-sharing pilot + exact LRAT boundary bundle (<= 4 cores).
"""
import argparse
import concurrent.futures
import gzip
import itertools
import json
import math
import random
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CERTS = HERE / "certs"
PROOFS = HERE / "proofs"
RESULTS = HERE / "results"
DRUP2LRAT = Path("/tmp/drup2lrat_r11")

MAX_WORKERS = 4
SEED = 2026120912


def enum_alice_c4free_hypergraphs(m):
    """Exact canonical enumeration of ALL C_4-free linear 3-uniform hypergraphs H_A of m
    distinct ONBs in C^3 (mod S_m x S_{R_A}). Pure stdlib, zero floats."""
    perms = list(itertools.permutations(range(m)))
    all_sets = [comb for sz in range(2, m + 1) for comb in itertools.combinations(range(m), sz)]

    def canon(fam):
        return min(tuple(sorted(tuple(sorted(p[x] for x in s)) for s in fam)) for p in perms)

    def is_c4_free(fam):
        tris = [[] for _ in range(m)]
        for r_id, s in enumerate(fam):
            for x in s:
                tris[x].append(r_id)
                if len(tris[x]) > 3:
                    return False, 0, None
        nxt = len(fam)
        for x in range(m):
            while len(tris[x]) < 3:
                tris[x].append(nxt)
                nxt += 1
        R_A = nxt
        adj = [set() for _ in range(R_A)]
        for t in tris:
            a, b, c = t
            adj[a].add(b); adj[a].add(c)
            adj[b].add(a); adj[b].add(c)
            adj[c].add(a); adj[c].add(b)
        for u in range(R_A):
            for v in range(u + 1, R_A):
                if len(adj[u] & adj[v]) >= 2:
                    return False, 0, None
        return True, R_A, [tuple(t) for t in tris]

    found = {}

    def bt(idx, degs, used_pairs, cur):
        c = canon(cur)
        if c in found:
            return
        ok, R_A, tris = is_c4_free(c)
        if not ok:
            return
        found[c] = (3 * m - R_A, R_A, tris)
        for i in range(idx, len(all_sets)):
            s = all_sets[i]
            if any(degs[x] >= 3 for x in s):
                continue
            ps = set(itertools.combinations(s, 2))
            if used_pairs & ps:
                continue
            nd = list(degs)
            for x in s:
                nd[x] += 1
            bt(i + 1, nd, used_pairs | ps, cur + (s,))

    bt(0, [0] * m, set(), ())
    return sorted(found.items(), key=lambda kv: (kv[1][0], kv[0]))


def _polya_multiset_counts(rem, stab_eps, n_ent, ent_sab_wt):
    """Exact integer Burnside/Polya orbit count of size-`rem` multisets drawn from
    opts_01 = [empty (idx 0, sab_wt=0), ent_0 (idx 1), ..., ent_{n_ent-1} (idx n_ent)],
    stratified by (tail_sab, tail_rays_shared_in_A)!
    Wait: each opt in opts_01 has:
      - empty (): adds 0 to S_AB, adds 0 rays shared with V_A (so 3 new Bob rays!)
      - entity e: adds len(ent_bases[e]) to S_AB, adds 1 ray shared with V_A (so 2 new Bob rays!)
    Returns dict {(tail_sab, tail_sh_rays): exact_int_orbit_count}.
    100% exact integer arithmetic (zero floats!)."""
    if rem == 0:
        return {(0, 0): 1}
    n_opts = 1 + n_ent
    # opt 0 is empty (sab=0, sh=0); opt 1+e is entity e (sab=ent_sab_wt[e], sh=1)
    opt_w = [(0, 0)] + [(ent_sab_wt[e], 1) for e in range(n_ent)]
    G = len(stab_eps)
    tot = defaultdict(int)

    for ep in stab_eps:
        # Cycle decomposition of permutation on 0..n_opts-1 (0 fixed, 1+e -> 1+ep[e])
        vis = [False] * n_opts
        cycles = []
        for i in range(n_opts):
            if vis[i]:
                continue
            cur = i
            clen = 0
            csab = 0
            csh = 0
            while not vis[cur]:
                vis[cur] = True
                clen += 1
                csab += opt_w[cur][0]
                csh += opt_w[cur][1]
                cur = 0 if cur == 0 else (1 + ep[cur - 1])
            cycles.append((clen, csab, csh))
        # DP for coefficient of z^rem in prod_c 1 / (1 - z^{clen} t^{csab} u^{csh})
        # dp[k] = dict {(sab, sh): int_count} for degree k in z (0 <= k <= rem)
        dp = [defaultdict(int) for _ in range(rem + 1)]
        dp[0][(0, 0)] = 1
        for clen, csab, csh in cycles:
            for k in range(clen, rem + 1):
                src = dp[k - clen]
                dst = dp[k]
                if not src:
                    continue
                for (sa, sh), cnt in src.items():
                    dst[(sa + csab, sh + csh)] += cnt
        for key, cnt in dp[rem].items():
            tot[key] += cnt

    out = {}
    for key, val in tot.items():
        assert val % G == 0, f"Burnside non-exact division: {val} % {G}"
        out[key] = val // G
    return out


def exact_census_for_HA(m, n, fam, R_A):
    """Exact Burnside/Polya canonical count of ALL C_4-free / K_{2,2}-free Alice-Bob
    shared-ray skeletons for fixed Alice hypergraph H_A, stratified by (d, S_AB, R_max_noBB)!
    Here R_max_noBB = R_A + 3*(n - d) - sum_{y >= d} |B_y cap V_A| is the exact distinct ray
    count assuming B-B disjointness outside V_A (an upper bound on R if B-B sharing occurs).
    100% pure integer stdlib, zero floats!"""
    perms = list(itertools.permutations(range(m)))
    fam_set = set(fam)
    aut_HA = [p for p in perms if all(tuple(sorted(p[x] for x in s)) in fam_set for s in fam)]

    n_sh = len(fam)
    deg = [0] * m
    for s in fam:
        for x in s:
            deg[x] += 1
    priv_xs = [x for x in range(m) if deg[x] < 3]
    ent_bases = [set(s) for s in fam] + [{x} for x in priv_xs]
    ent_sab_wt = [len(b) for b in ent_bases]
    n_ent = len(ent_bases)

    sh_pair = set()
    for s in fam:
        for a, b in itertools.combinations(s, 2):
            sh_pair.add((a, b)); sh_pair.add((b, a))

    compat = [[False] * n_ent for _ in range(n_ent)]
    pair_key = {}
    for e1 in range(n_ent):
        for e2 in range(e1 + 1, n_ent):
            b1, b2 = ent_bases[e1], ent_bases[e2]
            if b1 & b2:
                continue
            if any((x1, x2) in sh_pair for x1 in b1 for x2 in b2):
                continue
            compat[e1][e2] = compat[e2][e1] = True
            pair_key[(e1, e2)] = frozenset((min(x1, x2), max(x1, x2)) for x1 in b1 for x2 in b2)

    col_w3 = [
        ((e1, e2, e3), pair_key[(e1, e2)] | pair_key[(e1, e3)] | pair_key[(e2, e3)])
        for e1, e2, e3 in itertools.combinations(range(n_ent), 3)
        if compat[e1][e2] and compat[e1][e3] and compat[e2][e3]
    ]
    col_w2 = [
        ((e1, e2), pair_key[(e1, e2)])
        for e1, e2 in itertools.combinations(range(n_ent), 2)
        if compat[e1][e2]
    ]

    sh_idx = {s: i for i, s in enumerate(fam)}
    priv_idx = {x: n_sh + i for i, x in enumerate(priv_xs)}
    ent_perm = []
    for p in aut_HA:
        ep = [0] * n_ent
        for i, s in enumerate(fam):
            ep[i] = sh_idx[tuple(sorted(p[x] for x in s))]
        for i, x in enumerate(priv_xs):
            ep[n_sh + i] = priv_idx[p[x]]
        ent_perm.append(ep)

    seen_I = set()
    canon_Is = []
    for d in range(min(m, n) + 1):
        for comb in itertools.combinations(range(m), d):
            ci = min(tuple(sorted(p[x] for x in comb)) for p in aut_HA)
            if ci not in seen_I:
                seen_I.add(ci)
                canon_Is.append(ci)

    by_d = defaultdict(int)
    by_sab = defaultdict(int)
    by_R = defaultdict(int)
    max_sab = 0
    min_R = 999
    # Also save deterministic compact seeds (I_set, p23) for sampling in the pilot!
    w23_seeds = []

    for I_set in canon_Is:
        d = len(I_set)
        n_non = n - d
        I_fs = set(I_set)
        # Identical Bob basis B_y = A_x (x in I_set) contributes 3 to E[x,y] PLUS 1 for each
        # other Alice basis x' != x sharing a ray with A_x!
        ident_sab = 0
        for x in I_set:
            ident_sab += 3 + sum(1 for x2 in range(m) if x2 != x and (x, x2) in sh_pair)

        stab_eps = [ent_perm[i] for i, p in enumerate(aut_HA) if {p[x] for x in I_fs} == I_fs]

        def canon_cols(cols):
            return min(tuple(sorted(tuple(sorted(ep[e] for e in c)) for c in cols)) for ep in stab_eps)

        w3_set = set()

        def bt3(idx, used_pk, cur):
            c = canon_cols(cur)
            if c in w3_set:
                return
            w3_set.add(c)
            if len(cur) == n_non:
                return
            for i in range(idx, len(col_w3)):
                col, pk = col_w3[i]
                if not (used_pk & pk):
                    bt3(i + 1, used_pk | pk, cur + (col,))

        bt3(0, frozenset(), ())

        w23_set = set()
        for c3 in sorted(w3_set):
            used_pk = set()
            for col in c3:
                for a, b in itertools.combinations(col, 2):
                    used_pk.update(pair_key[(a, b)])
            rem2 = [(col, pk) for (col, pk) in col_w2 if not (pk & used_pk)]
            ma = n_non - len(c3)

            def bt2(idx, upk, cur):
                c = canon_cols(c3 + cur)
                if c in w23_set:
                    return
                w23_set.add(c)
                if len(cur) == ma:
                    return
                for i in range(idx, len(rem2)):
                    col, pk = rem2[i]
                    if not (upk & pk):
                        bt2(i + 1, upk | pk, cur + (col,))

            bt2(0, frozenset(used_pk), ())

        for p23 in sorted(w23_set):
            rem = n_non - len(p23)
            stab2 = [ep for ep in stab_eps if tuple(sorted(tuple(sorted(ep[e] for e in c)) for c in p23)) == p23]
            base_sab = ident_sab + sum(ent_sab_wt[e] for col in p23 for e in col)
            base_sh = sum(len(col) for col in p23)
            tail_dist = _polya_multiset_counts(rem, stab2, n_ent, ent_sab_wt)
            sub_cnt = 0
            for (t_sab, t_sh), cnt in tail_dist.items():
                sab = base_sab + t_sab
                r_val = R_A + 3 * n_non - (base_sh + t_sh)
                by_d[d] += cnt
                by_sab[sab] += cnt
                by_R[r_val] += cnt
                sub_cnt += cnt
                if sab > max_sab:
                    max_sab = sab
                if r_val < min_R:
                    min_R = r_val
            w23_seeds.append((I_set, p23, rem, sub_cnt))

    return {
        "aut_size": len(aut_HA),
        "n_entities": n_ent,
        "total": sum(by_d.values()),
        "by_d": {str(k): v for k, v in sorted(by_d.items())},
        "by_sab": {str(k): v for k, v in sorted(by_sab.items())},
        "by_R_noBB": {str(k): v for k, v in sorted(by_R.items())},
        "max_S_AB": max_sab,
        "min_R_noBB": min_R,
        "_seeds": w23_seeds,
        "_ent_bases": [sorted(b) for b in ent_bases],
        "_priv_xs": priv_xs,
    }


def run_exact_census():
    t0 = time.time()
    out = {"schema": "pc1816_r11_aa_sharing_census_v1", "shapes": {}}
    for (m, n) in ((5, 8), (6, 7)):
        sh = f"{m}x{n}"
        has = enum_alice_c4free_hypergraphs(m)
        ha_rows = []
        tot_k0 = 0
        tot_kge1 = 0
        tot_thm_b1_killed = 0
        by_k = defaultdict(int)
        by_d_kge1 = defaultdict(int)
        by_R_kge1 = defaultdict(int)
        for idx, (fam, (k_aa, R_A, tris)) in enumerate(has):
            res = exact_census_for_HA(m, n, fam, R_A)
            max_r_deg = max((len(s) for s in fam), default=1)
            killed_b1 = (max_r_deg >= m - 1)
            tot = res["total"]
            by_k[k_aa] += tot
            if k_aa == 0:
                tot_k0 += tot
            else:
                tot_kge1 += tot
                if killed_b1:
                    tot_thm_b1_killed += tot
                for dk, dv in res["by_d"].items():
                    by_d_kge1[int(dk)] += dv
                for rk, rv in res["by_R_noBB"].items():
                    by_R_kge1[int(rk)] += rv
            ha_rows.append({
                "ha_idx": idx,
                "k_AA": k_aa,
                "R_A": R_A,
                "max_ray_deg": max_r_deg,
                "killed_by_Thm_R11_B1": killed_b1,
                "fam": [list(s) for s in fam],
                "tris": [list(t) for t in tris],
                "aut_size": res["aut_size"],
                "n_entities": res["n_entities"],
                "total": tot,
                "max_S_AB": res["max_S_AB"],
                "min_R_noBB": res["min_R_noBB"],
                "by_d": res["by_d"],
            })
        out["shapes"][sh] = {
            "m": m, "n": n,
            "n_HA_total": len(has),
            "n_HA_kge1": len(has) - 1,
            "n_HA_killed_Thm_R11_B1": sum(1 for r in ha_rows if r["killed_by_Thm_R11_B1"]),
            "total_k0": tot_k0,
            "total_kge1": tot_kge1,
            "total_all": tot_k0 + tot_kge1,
            "ratio_kge1_over_k0_x100": (tot_kge1 * 100) // tot_k0,
            "killed_Thm_R11_B1_skeletons": tot_thm_b1_killed,
            "by_k_AA": {str(k): v for k, v in sorted(by_k.items())},
            "kge1_by_d": {str(k): v for k, v in sorted(by_d_kge1.items())},
            "kge1_by_R_noBB": {str(k): v for k, v in sorted(by_R_kge1.items())},
            "hypergraphs": ha_rows,
        }
        print(
            f"[CENSUS {sh}] H_A={len(has)} ({len(has)-1} k_AA>=1) | k_AA=0: {tot_k0:,} | "
            f"k_AA>=1: {tot_kge1:,} ({tot_kge1/tot_k0:.1f}x!) | Thm R11-B1 exact-killed: {tot_thm_b1_killed:,}"
        )
    out["elapsed_ms"] = int((time.time() - t0) * 1000)
    (RESULTS / "aa_sharing_census_r11.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote results/aa_sharing_census_r11.json in {time.time()-t0:.2f}s")
    return out


# ==============================================================================
# Exact A-A-Sharing Game SAT + Collapse-Safe 152-Core CEGAR Solver (Part B Pilot)
# ==============================================================================

def build_aa_sharing_cnf(m, n, fam, R_A, tris, I_set, non_cols):
    """Exact sound CNF for Alice hypergraph H_A = (0..R_A-1, tris) with k_AA >= 1
    and Bob skeleton (I_set = identical bases, non_cols = entity tuples for y >= d).
    Allows ALL private-ray assignments AND arbitrary B-B sharing outside V_A!"""
    n_sh = len(fam)
    deg = [0] * m
    for s in fam:
        for x in s:
            deg[x] += 1
    priv_xs = [x for x in range(m) if deg[x] < 3]
    # Private rays of each Alice basis x
    priv_rays = {}
    for x in range(m):
        priv_rays[x] = [r for r in tris[x] if r >= n_sh]
    # Base Alice adjacency from H_A triangles
    adj_A = [set() for _ in range(R_A)]
    for t in tris:
        a, b, c = t
        adj_A[a].add(b); adj_A[a].add(c)
        adj_A[b].add(a); adj_A[b].add(c)
        adj_A[c].add(a); adj_A[c].add(b)
    # Two Alice rays u < v can have an extra AA orthogonality iff NOT adjacent in H_A
    # AND have NO common neighbor in H_A (else u,v,w form ONB contradicting linear/distinctness!)
    can_aa = set()
    for u in range(R_A):
        for v in range(u + 1, R_A):
            if v in adj_A[u]:
                continue
            if adj_A[u] & adj_A[v]:
                continue
            can_aa.add((u, v))

    nv = 0
    AA_ext = {}
    for (u, v) in sorted(can_aa):
        nv += 1
        AA_ext[(u, v)] = nv

    def get_orth_A(u, v):
        if u == v:
            return False
        a, b = (u, v) if u < v else (v, u)
        if b in adj_A[a]:
            return True
        if (a, b) in AA_ext:
            return AA_ext[(a, b)]
        return False

    Z = {}
    for r in range(R_A):
        for y in range(n):
            for b in range(3):
                nv += 1
                Z[(r, y, b)] = nv

    d = len(I_set)
    S = {}  # For y >= d, slot b_fix < len(col): if entity e >= n_sh (private slot of x), S[(y, b_fix, r)] for r in priv_rays[x]
    for j, col in enumerate(non_cols):
        y = d + j
        for b_fix, e in enumerate(col):
            if e >= n_sh:
                x = priv_xs[e - n_sh]
                for r in priv_rays[x]:
                    nv += 1
                    S[(y, b_fix, r)] = nv

    cls = []
    # 1. Pairwise Alice basis 2-zero rule: for disjoint Alice bases A_{x1}, A_{x2}, <= 1 AA_ext edge!
    for x1 in range(m):
        for x2 in range(x1 + 1, m):
            if set(tris[x1]) & set(tris[x2]):
                continue  # already 0 AA_ext since all non-shared pairs share common neighbor!
            lits = [get_orth_A(r1, r2) for r1 in tris[x1] for r2 in tris[x2]]
            lits = [v for v in lits if type(v) is int]
            for i in range(len(lits)):
                for j in range(i + 1, len(lits)):
                    cls.append([-lits[i], -lits[j]])

    # 2. C_4-free on V_A (for all u < v in V_A, at most 1 common neighbor w in V_A)
    for u in range(R_A):
        for v in range(u + 1, R_A):
            cw = []
            for w in range(R_A):
                if w == u or w == v:
                    continue
                e1 = get_orth_A(u, w)
                e2 = get_orth_A(v, w)
                if e1 is False or e2 is False:
                    continue
                cw.append((e1, e2))
            for p in range(len(cw)):
                for q in range(p + 1, len(cw)):
                    c = [-x for x in (cw[p][0], cw[p][1], cw[q][0], cw[q][1]) if x is not True]
                    cls.append(c)

    # 3. Identical Bob bases y < d: B_y = A_{I_set[y]}!
    for y, x0 in enumerate(I_set):
        t0 = tris[x0]
        for r in range(R_A):
            for b in range(3):
                ov = get_orth_A(r, t0[b])
                if ov is True:
                    cls.append([Z[(r, y, b)]])
                elif ov is False:
                    cls.append([-Z[(r, y, b)]])
                else:
                    cls.append([-Z[(r, y, b)], ov])
                    cls.append([Z[(r, y, b)], -ov])

    # 4. Non-identical Bob bases y = d + j
    priv_slot = {}
    nxt_slot = R_A
    for j, col in enumerate(non_cols):
        y = d + j
        hit_bases = set()
        # Shared/assigned slots b_fix = 0..len(col)-1
        for b_fix, e in enumerate(col):
            if e < n_sh:
                # Fixed shared ray r0 = e!
                r0 = e
                hit_bases.update(fam[e])
                for r in range(R_A):
                    ov = get_orth_A(r, r0)
                    if ov is True:
                        cls.append([Z[(r, y, b_fix)]])
                    elif ov is False:
                        cls.append([-Z[(r, y, b_fix)]])
                    else:
                        cls.append([-Z[(r, y, b_fix)], ov])
                        cls.append([Z[(r, y, b_fix)], -ov])
                # Also B_y[b != b_fix] are orthogonal to r0!
                for b in range(3):
                    if b != b_fix:
                        cls.append([Z[(r0, y, b)]])
                # And for every Alice basis x containing r0, its other 2 rays are NOT orth to B_y[b != b_fix]!
                for x in fam[e]:
                    for r in tris[x]:
                        if r == r0:
                            continue
                        for b in range(3):
                            if b != b_fix:
                                cls.append([-Z[(r, y, b)]])
            else:
                x = priv_xs[e - n_sh]
                hit_bases.add(x)
                opts = [S[(y, b_fix, r)] for r in priv_rays[x]]
                cls.append(opts)
                for p in range(len(opts)):
                    for q in range(p + 1, len(opts)):
                        cls.append([-opts[p], -opts[q]])
                for r0 in priv_rays[x]:
                    sv = S[(y, b_fix, r0)]
                    for r in range(R_A):
                        ov = get_orth_A(r, r0)
                        if ov is True:
                            cls.append([-sv, Z[(r, y, b_fix)]])
                        elif ov is False:
                            cls.append([-sv, -Z[(r, y, b_fix)]])
                        else:
                            cls.append([-sv, -Z[(r, y, b_fix)], ov])
                            cls.append([-sv, Z[(r, y, b_fix)], -ov])
                    for b in range(3):
                        if b != b_fix:
                            cls.append([-sv, Z[(r0, y, b)]])
                    for r in tris[x]:
                        if r == r0:
                            continue
                        for b in range(3):
                            if b != b_fix:
                                cls.append([-sv, -Z[(r, y, b)]])

        # Mutual orthogonality between distinct assigned slots i < k of B_y!
        for i1 in range(len(col)):
            for i2 in range(i1 + 1, len(col)):
                e1, e2 = col[i1], col[i2]
                cands1 = [(e1, None)] if e1 < n_sh else [(r, S[(y, i1, r)]) for r in priv_rays[priv_xs[e1 - n_sh]]]
                cands2 = [(e2, None)] if e2 < n_sh else [(r, S[(y, i2, r)]) for r in priv_rays[priv_xs[e2 - n_sh]]]
                for r1, s1 in cands1:
                    for r2, s2 in cands2:
                        ov = get_orth_A(r1, r2)
                        guard = ([ -s1 ] if s1 is not None else []) + ([ -s2 ] if s2 is not None else [])
                        if ov is False:
                            cls.append(guard)
                        elif ov is not True:
                            cls.append(guard + [ov])

        # Disjoint Alice bases x not in hit_bases: <= 1 zero with B_y!
        for x in range(m):
            if x in hit_bases:
                continue
            lits = [Z[(r, y, b)] for r in tris[x] for b in range(3)]
            for i in range(9):
                for k in range(i + 1, 9):
                    cls.append([-lits[i], -lits[k]])

        # Private Bob slots
        for b in range(len(col), 3):
            priv_slot[(y, b)] = nxt_slot
            nxt_slot += 1

    # 5. Exact Plane Lemma on EVERY shared Alice ray r0 (whenever two distinct Bob bases both contain r0!)
    for r0 in range(n_sh):
        # Collect (y, b_fix) containing r0: identical copies y < d with r0 in tris[I_set[y]], and y >= d with r0 in col
        holders = []
        for y, x0 in enumerate(I_set):
            if r0 in tris[x0]:
                holders.append((y, tris[x0].index(r0)))
        for j, col in enumerate(non_cols):
            if r0 in col:
                holders.append((d + j, col.index(r0)))
        for i1 in range(len(holders)):
            y1, b1 = holders[i1]
            for i2 in range(i1 + 1, len(holders)):
                y2, b2 = holders[i2]
                for r in range(R_A):
                    if r == r0:
                        continue
                    for b1p in range(3):
                        if b1p == b1: continue
                        for b2p in range(3):
                            if b2p == b2: continue
                            cls.append([-Z[(r, y1, b1p)], -Z[(r, y2, b2p)]])

    # 6. C_4-free between every Alice ray r and every private Bob slot (y, b)
    for y in range(d, n):
        st = len(non_cols[y - d])
        for b in range(st, 3):
            for r in range(R_A):
                w_list = [rw for rw in range(R_A) if rw != r and get_orth_A(r, rw) is not False]
                for p in range(len(w_list)):
                    r1 = w_list[p]; e1 = get_orth_A(r, r1); z1 = Z[(r1, y, b)]
                    for q in range(p + 1, len(w_list)):
                        r2 = w_list[q]; e2 = get_orth_A(r, r2); z2 = Z[(r2, y, b)]
                        c = [-z1, -z2]
                        if e1 is not True: c.append(-e1)
                        if e2 is not True: c.append(-e2)
                        cls.append(c)

    # 7. All 3^m Alice words!
    for w in itertools.product(range(3), repeat=m):
        arays = [tris[x][w[x]] for x in range(m)]
        ks = []
        for y in range(n):
            nv += 1; ky = nv; ks.append(ky)
            for b in range(3):
                cls.append([-ky] + sorted({Z[(r, y, b)] for r in arays}))
        cls.append(ks)

    # Slot edge -> lit map for V_slots = {0..R_A-1} U {priv_slots}
    e2l = {}
    for u in range(R_A):
        for v in range(u + 1, R_A):
            ov = get_orth_A(u, v)
            if ov is True:
                e2l[(u, v)] = True
            elif ov is not False:
                e2l[(u, v)] = ov
    for y in range(d, n):
        st = len(non_cols[y - d])
        ps = [priv_slot[(y, b)] for b in range(st, 3)]
        for i in range(len(ps)):
            for k in range(i + 1, len(ps)):
                e2l[(ps[i], ps[k])] = True
        for b in range(st, 3):
            vs = priv_slot[(y, b)]
            for r in range(R_A):
                e2l[(r, vs)] = Z[(r, y, b)]

    return {"nv": nv, "cls": cls, "e2l": e2l, "n_slots": nxt_slot}


def aa_pilot_worker(args):
    rec, core_list, time_cap, emit_lrat = args
    sys.path.insert(0, str(ROOT / "round9" / "proj13_skel"))
    sys.path.insert(0, str(ROOT / "round4" / "proj13"))
    import run_control_and_funnel_r9 as CF
    import certify_core as CC
    from pysat.solvers import Solver

    t0 = time.time()
    enc = build_aa_sharing_cnf(
        rec["m"], rec["n"], [tuple(s) for s in rec["fam"]], rec["R_A"],
        [tuple(t) for t in rec["tris"]], tuple(rec["I_set"]), [tuple(c) for c in rec["non_cols"]]
    )
    nv = enc["nv"]; base_cls = enc["cls"]; n_base = len(base_cls)
    e2l = enc["e2l"]; n_slots = enc["n_slots"]
    base_slot_edges = {e for e, lv in e2l.items() if lv is True}

    mods = 0; b_co = 0; b_lp = 0; b_sdp = 0; total_confs = 0
    local_dyn = []; lazy_records = []; seen_cls = set()
    with Solver(name="cadical195", bootstrap_with=base_cls) as slv:
        while True:
            if time.time() - t0 >= time_cap:
                status = "TIMEOUT"
                break
            slv.conf_budget(25000)
            res = slv.solve_limited()
            total_confs = int(slv.accum_stats().get("conflicts", 0))
            if res is False:
                status = "UNSAT_pure_SAT" if mods == 0 else "UNSAT_core_CEGAR"
                break
            if res is None:
                continue
            mods += 1
            mset = {v for v in slv.get_model() if v > 0}
            edges = set(base_slot_edges)
            var_edges = []
            for e, lv in e2l.items():
                if lv is not True and lv in mset:
                    edges.add(e); var_edges.append(e)
            adj = [set() for _ in range(n_slots)]
            for u, v in edges:
                adj[u].add(v); adj[v].add(u)
            hit_core = None; hit_emb = None
            for co in local_dyn + core_list:
                emb = CF.find_core_embedding(co, n_slots, adj, max_nodes=3500)
                if emb is not None:
                    hit_core = co; hit_emb = [int(emb[i]) for i in range(co["R"])]; b_co += 1; break
            if hit_core is None:
                all_e = sorted(edges)
                vs, Rn, el, adj_n, tris_n, nte_n = CC.normalize_graph(all_e)
                if CC.try_tier2_M_lp(vs, Rn, el, adj_n, tris_n, nte_n) is not None:
                    cur = list(all_e)
                    for ed in var_edges:
                        if time.time() - t0 > time_cap: break
                        tr = [e for e in cur if e != ed]
                        v2, R2, e2, a2, t2, n2 = CC.normalize_graph(tr)
                        if CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2) is not None: cur = tr
                    v2, R2, e2, a2, t2, n2 = CC.normalize_graph(cur)
                    local_dyn.append({"core_id": "__DYN__", "R": R2, "E": len(e2), "edges": [tuple(e) for e in e2], "adj": a2})
                    hit_core = local_dyn[-1]; hit_emb = [int(v2[i]) for i in range(R2)]; b_lp += 1
                else:
                    csdp = CC.solve_bounded_dual_sdp(vs, Rn, el, adj_n, tris_n, nte_n, mode="M_sdp", verbose=False)
                    if csdp is None:
                        csdp = CC.solve_bounded_dual_sdp(vs, Rn, el, adj_n, tris_n, nte_n, mode="regamma_sdp", verbose=False)
                    if csdp is not None:
                        b_sdp += 1
                        slv.add_clause(sorted({-e2l[e] for e in var_edges}))
                        continue
                    lm_res = CF.try_lm_realize(n_slots, all_e, restarts=16)
                    return {**rec, "status": "SURVIVED", "wall_s": round(time.time() - t0, 3),
                            "conflicts": total_confs, "models": mods, "lm_res": lm_res, "lrat_bundle": None}
            lits = set()
            for u, v in hit_core["edges"]:
                a, b = (hit_emb[u], hit_emb[v]) if hit_emb[u] < hit_emb[v] else (hit_emb[v], hit_emb[u])
                lv = e2l[(a, b)]
                if lv is not True: lits.add(-lv)
            cl = tuple(sorted(lits))
            if cl not in seen_cls:
                seen_cls.add(cl)
                lazy_records.append({"core_id": hit_core["core_id"], "phi": hit_emb, "clause": list(cl)})
                slv.add_clause(list(cl))

    wall_s = round(time.time() - t0, 3)
    # Emit pure-RUP LRAT ONLY for pure-SAT UNSAT cases (self-contained, 0 extra certs needed!)
    lrat_b = None
    if emit_lrat and status == "UNSAT_pure_SAT" and total_confs <= 25000:
        with Solver(name="cadical195", bootstrap_with=base_cls, with_proof=True) as slv:
            for opt in ("elim", "decompose", "vivify", "probe", "ternary", "transred", "subsume", "compact", "inprocessing"):
                try: slv.configure({opt: 0})
                except Exception: pass
            slv.conf_budget(40000)
            if slv.solve_limited() is False:
                plines = slv.get_proof()
                lconf = int(slv.accum_stats().get("conflicts", 0))
                with tempfile.TemporaryDirectory(prefix="r11_aa_") as td:
                    cf = Path(td) / "b.cnf"; df = Path(td) / "p.drup"; lf = Path(td) / "o.lrat"; uf = Path(td) / "u.txt"
                    with cf.open("w") as fh:
                        fh.write(f"p cnf {nv} {len(base_cls)}\n")
                        for c in base_cls: fh.write(" ".join(str(x) for x in c) + " 0\n")
                    with df.open("w") as fh:
                        for ln in plines: fh.write(ln if ln.endswith("\n") else ln + "\n")
                    subprocess.run([str(DRUP2LRAT), str(cf), str(df), str(lf), str(uf)], capture_output=True, text=True, check=True)
                    lt = lf.read_text()
                    lrat_b = {
                        "m": rec["m"], "n": rec["n"], "ha_idx": rec["ha_idx"], "k_AA": rec["k_AA"],
                        "R_A": rec["R_A"], "fam": rec["fam"], "tris": rec["tris"],
                        "I_set": rec["I_set"], "non_cols": rec["non_cols"],
                        "n_vars": nv, "n_base_clauses": n_base, "conflicts": lconf,
                        "lrat_steps": sum(1 for ln in lt.splitlines() if ln.strip()),
                        "lrat_text": lt,
                    }
    return {
        "pilot_id": rec["pilot_id"], "shape": rec["shape"], "m": rec["m"], "n": rec["n"],
        "ha_idx": rec["ha_idx"], "k_AA": rec["k_AA"], "R_A": rec["R_A"], "d": len(rec["I_set"]),
        "I_set": rec["I_set"], "non_cols": rec["non_cols"],
        "status": status, "wall_s": wall_s, "conflicts": total_confs, "models": mods,
        "b_co": b_co, "b_lp": b_lp, "b_sdp": b_sdp, "lrat_bundle": lrat_b,
    }


def run_aa_pilot():
    sys.path.insert(0, str(HERE))
    import run_pilot_partA_r11 as PA

    t0 = time.time()
    rng = random.Random(SEED)
    cores152 = PA.load_152_collapse_safe_cores()
    core_snap = [{"core_id": c["core_id"], "R": c["R"], "E": c["E"], "edges": c["edges"], "adj": c["adj"]} for c in cores152]

    # Sample 60 diverse A-A-sharing skeletons (30 5x8 + 30 6x7 across k_AA=1..m, excluding Thm R11-B1 trivial stars,
    # PLUS include high-d/high-sharing boundary cases to confirm easy pure-SAT closures!)
    samples = []
    pid = 0
    for (m, n, n_target) in [(5, 8, 30), (6, 7, 30)]:
        sh = f"{m}x{n}"
        has = enum_alice_c4free_hypergraphs(m)
        # Filter non-trivial k_AA >= 1 (max_ray_deg <= m - 2, not already killed by Thm R11-B1!)
        live_has = [(idx, fam, k_aa, R_A, tris) for idx, (fam, (k_aa, R_A, tris)) in enumerate(has)
                    if k_aa >= 1 and max((len(s) for s in fam), default=1) <= m - 2]
        # Pick evenly across live_has (covering all k_AA = 1..m!)
        chosen_has = [live_has[(i * len(live_has)) // n_target] for i in range(n_target)]
        for (ha_idx, fam, k_aa, R_A, tris) in chosen_has:
            res = exact_census_for_HA(m, n, fam, R_A)
            seeds = res["_seeds"]
            # Sample weighted by sub_cnt, or pick diverse d (half weighted random, half high-d/dense boundary!)
            if pid % 3 == 0:
                # High-d / dense boundary case (large d or dense p23)
                seeds_hi = [s for s in seeds if len(s[0]) >= m - 2 or len(s[1]) >= 2]
                I_set, p23, rem, _ = rng.choice(seeds_hi if seeds_hi else seeds)
            else:
                # Weighted random draw from full canonical space of this H_A!
                tot_w = sum(s[3] for s in seeds)
                r_pick = rng.randrange(tot_w)
                acc = 0
                for s in seeds:
                    acc += s[3]
                    if r_pick < acc:
                        I_set, p23, rem, _ = s
                        break
            # Fill rem tail columns randomly from 0/1-entity options (0..n_ent)
            n_ent = res["n_entities"]
            opts_01 = [()] + [(e,) for e in range(n_ent)]
            tail = [rng.choice(opts_01) for _ in range(rem)]
            non_cols = [list(c) for c in p23] + [list(c) for c in tail]
            samples.append({
                "pilot_id": pid, "shape": sh, "m": m, "n": n, "ha_idx": ha_idx,
                "k_AA": k_aa, "R_A": R_A, "fam": [list(s) for s in fam],
                "tris": [list(t) for t in tris], "I_set": list(I_set), "non_cols": non_cols,
            })
            pid += 1

    print(f"=== Running 60-Pattern A-A-Sharing Pilot (30 5x8 + 30 6x7, cap=15s, workers={MAX_WORKERS}) ===", flush=True)
    jobs = [(rec, core_snap, 15.0, True) for rec in samples]
    res_list = []
    lrat_proofs = []
    surv_alerts = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=MAX_WORKERS) as pool:
        for r in pool.map(aa_pilot_worker, jobs):
            if r["status"] == "SURVIVED":
                surv_alerts.append(r)
                print(f"  !!! A-A SURVIVOR ALERT {r} !!!", flush=True)
            if r.get("lrat_bundle") is not None and len(lrat_proofs) < 12:
                lrat_proofs.append(r["lrat_bundle"])
            r_clean = {k: v for k, v in r.items() if k != "lrat_bundle"}
            res_list.append(r_clean)

    # Save exact pure-RUP LRAT bundle for A-A-sharing boundary subset!
    aa_bundle = {
        "schema": "pc1816_r11_aa_sharing_lrat_v1",
        "proofs": lrat_proofs,
    }
    bp = PROOFS / "aa_sharing_boundary.bundle.json.gz"
    with gzip.open(bp, "wt", encoding="utf-8", compresslevel=9) as fh:
        json.dump(aa_bundle, fh, separators=(",", ":"))

    by_sh = {}
    for sh in ("5x8", "6x7"):
        sr = [r for r in res_list if r["shape"] == sh]
        sts = defaultdict(int)
        for r in sr: sts[r["status"]] += 1
        by_sh[sh] = {
            "n_tested": len(sr), "status_counts": dict(sts),
            "timeout_frac": round(sts["TIMEOUT"] / len(sr), 4),
            "mean_wall_s": round(sum(r["wall_s"] for r in sr) / len(sr), 2),
            "mean_conflicts": round(sum(r["conflicts"] for r in sr) / len(sr), 1),
        }
    out_p = {
        "schema": "pc1816_r11_aa_sharing_pilot_v1",
        "seed": SEED, "cap_s": 15.0,
        "summary_by_shape": by_sh,
        "lrat_boundary_proofs_saved": len(lrat_proofs),
        "lrat_bundle_bytes": bp.stat().st_size,
        "survivor_alerts": surv_alerts,
        "records": res_list,
        "elapsed_s": round(time.time() - t0, 2),
    }
    (RESULTS / "aa_sharing_pilot_r11.json").write_text(json.dumps(out_p, indent=2) + "\n", encoding="utf-8")
    print(f"=== A-A Pilot COMPLETE in {time.time()-t0:.1f}s | {by_sh} | LRAT proofs={len(lrat_proofs)} ({bp.stat().st_size:,} B) | survivors={len(surv_alerts)} ===")


def main():
    CERTS.mkdir(parents=True, exist_ok=True)
    PROOFS.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    ap = argparse.ArgumentParser()
    ap.add_argument("--census-only", action="store_true")
    ap.add_argument("--pilot", action="store_true")
    args = ap.parse_args()
    if args.census_only or not args.pilot:
        run_exact_census()
    if args.pilot:
        run_aa_pilot()


if __name__ == "__main__":
    main()
