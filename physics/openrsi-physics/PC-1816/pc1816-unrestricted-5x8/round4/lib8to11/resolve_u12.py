#!/usr/bin/env python3
"""Deep full-word check of ALL u12 10- and 11-basis extensions of Cabello's NINE
(4 orbits = 58 ten-basis configs; 22 non-E57 + 4 E57 = 26 orbits = 1,653 eleven-basis
configs under Stab_{G1728}(NINE), order 432!) PLUS resolving the 19 huge-LP
u12_2mub_ext* / u12_mub_axis8 configs and u12_dualrev leftovers from u12_gauss2.jsonl!

For each u12 extension of Cabello's NINE:
  - Test full-word projective + POVM fractional cover LP (at G = I/3) on the
    EXACT set of inclusion-minimal ray sets (217..6,561 words; 100% complete!).
  - When LP == 4.0, run complementary slackness (tight sets + 4-splits) and
    split extension if splits > 0.
  - ALSO run direct disjoint 4-partition check at G = I/3 starting from the
    Cabello-9 11-word dual extended to the new basis(es) + adversarial greedy words!
  - If LP < 4.0 EVER occurs on the FULL word set, flag it immediately and search
    for a 4-setting cover (which would give a 10x4=40 or 11x4=44 game!).

NUMERICAL (Clarabel SOCP + HiGHS LP, float64 tol=1e-9).
"""
import itertools
import json
import os
import random
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import engine as E  # noqa: E402
import run_u12_gauss2 as RUG  # noqa: E402
from cover import maximal_masks, milp_min_cover  # noqa: E402


def direct_no_4cover_at_I(MC, cone, K=4, seed_wis=None, max_steps=30, node_cap=15000):
    """Exact (at G=I/3, numerical SOCP) adversarial disjoint K-partition refuter:
    builds a small finite test set S of minimal ray sets such that NO K POVMs at
    G = I/3 can cover S! Returns dict with status 'refuted' (and |S| + words)
    or 'open' (or 'CANDIDATE_COVER' if a K-cover of ALL MC.nw words is found!)."""
    t0 = time.time()
    # Precompute elig for all words lazily
    elig_cache = {}
    def get_e(wi):
        e = elig_cache.get(wi)
        if e is None:
            e = MC.elig_word(wi)
            elig_cache[wi] = e
        return e

    # Prioritize hard words (avoiding std basis [0]!)
    # Find indices of e_0, e_1, e_2 in MC.distinct
    axis_orth = []
    for k in range(3):
        axis_orth.append(sum((1 << r) for r, v in enumerate(MC.distinct) if abs(v[k]) < 1e-9))
    nonstd = [wi for wi in range(MC.nw) if any((MC.rset_masks[wi] & am) == 0 for am in axis_orth)]
    std_w = [wi for wi in range(MC.nw) if wi not in set(nonstd)]
    rng = random.Random(42)
    pool = list(seed_wis or [])
    pset = set(pool)
    # Add 1 std word (requiring e_0,e_1,e_2)
    if std_w and std_w[0] not in pset:
        pool.append(std_w[0]); pset.add(std_w[0])
    rng.shuffle(nonstd)
    for wi in nonstd[:600]:
        if wi not in pset:
            pool.append(wi); pset.add(wi)
    if len(pool) < 400:
        rng.shuffle(std_w)
        for wi in std_w[:200]:
            if wi not in pset:
                pool.append(wi); pset.add(wi)

    S = list(pool[:min(8, len(pool))])
    S_set = set(S)

    def find_part(s_list):
        es = [get_e(w) for w in s_list]
        nodes = [0]
        def dfs(rem, bins):
            nodes[0] += 1
            if nodes[0] > node_cap:
                return ("cap", bins)
            if not rem:
                return ("ok", list(bins))
            for wi in rem:
                ew = es[wi]
                for bE in bins:
                    if (bE & ~ew) == 0:
                        return dfs([x for x in rem if x != wi], bins)
            best_wi = None; best_opts = None
            for wi in rem:
                ew = es[wi]
                opts = []
                for r, bE in enumerate(bins):
                    nb = bE & ew
                    if nb and cone.feasible(nb):
                        opts.append((r, nb))
                if best_opts is None or len(opts) < len(best_opts):
                    best_wi = wi; best_opts = opts
                    if len(opts) == 0 and len(bins) == K:
                        return None
            nr = [x for x in rem if x != best_wi]
            for r, nb in best_opts:
                res = dfs(nr, bins[:r] + [nb] + bins[r+1:])
                if res is not None:
                    return res
            if len(bins) < K:
                res = dfs(nr, bins + [es[best_wi]])
                if res is not None:
                    return res
            return None
        return dfs(list(range(len(es))), []), nodes[0]

    for step in range(max_steps):
        res, nd = find_part(S)
        if res is None:
            return {"status": "refuted_4part", "n_S": len(S), "nodes": nd,
                    "S_words": [list(MC.rep_word(w)) for w in S], "sec": round(time.time() - t0, 2)}
        if res[0] == "cap":
            return {"status": "dfs_cap", "n_S": len(S), "nodes": nd, "sec": round(time.time() - t0, 2)}
        bins = res[1]
        # Find a word across ALL MC.nw (check pool first, then ALL MC.nw!) that kills ALL bins!
        best_w = None; best_k = -1
        for wi in pool:
            if wi in S_set:
                continue
            ew = get_e(wi)
            if any((bE & ~ew) == 0 for bE in bins):
                continue  # already covered by an existing bin!
            k = sum(1 for bE in bins if not cone.feasible(bE & ew))
            if k > best_k:
                best_k = k; best_w = wi
                if k == len(bins):
                    break
        if best_k < len(bins):
            # Scan ALL MC.nw to see if ANY word kills all bins (or if ALL words are already covered!)
            uncov = None
            for wi in range(MC.nw):
                if wi in S_set:
                    continue
                ew = get_e(wi)
                if any((bE & ~ew) == 0 for bE in bins):
                    continue
                uncov = wi
                k = sum(1 for bE in bins if not cone.feasible(bE & ew))
                if k > best_k:
                    best_k = k; best_w = wi
                    if k == len(bins):
                        break
            if best_w is None and uncov is None:
                return {"status": "CANDIDATE_COVER_FOUND", "n_S": len(S), "bins": [int(b) for b in bins],
                        "sec": round(time.time() - t0, 2)}
        if best_w is None:
            return {"status": "no_word_added", "n_S": len(S), "sec": round(time.time() - t0, 2)}
        S.append(best_w); S_set.add(best_w)
    return {"status": "max_steps", "n_S": len(S), "sec": round(time.time() - t0, 2)}


def eval_cab9_ext(args):
    tag, idx, orb_sz = args
    t0 = time.time()
    rays, bases = E.load_lib("u12")
    used = sorted({r for b in idx for r in bases[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [rays[r] for r in used]
    sridx = [tuple(rmap[r] for r in bases[b]) for b in idx]
    masks, total = E.compute_minimal_rayset_masks(sridx, max_total=12000)
    assert masks is not None, (idx, total)
    gens = E.build_generators(rvecs, tol=1e-9)
    MC = E.MinConfig(rvecs, sridx, rset_masks=masks, is_complete=True, precomp_gens=gens)
    cone = E.FastCone(MC, G=np.eye(3))

    # First check FULL-word projective LP & dual (fast: types i/ii/iv only, includes all 13 Cabello bases!)
    pm = MC.proj_masks(include_type_iii=False)
    cols = maximal_masks([1 << i for i in range(MC.nw)] + pm)
    val0, mu0 = E.lp_dual_highs(cols, MC.nw)
    supp0 = [int(i) for i in np.argsort(-mu0) if mu0[i] > 1e-9]
    # Check if projective dual mu0 is ALREADY optimal over ALL POVMs (pricing)!
    best, bestT, U, nodes, exact, _ = E.price_best_first(MC, mu0, cone, node_budget=40000, deadline=time.time() + 15.0)
    rec = {
        "tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz,
        "nw": MC.nw, "nr": MC.nr, "nl": MC.nl, "proj_cols": len(pm),
        "proj_lp": round(val0, 6), "price_best": round(best, 6), "price_U": round(U, 6),
        "price_exact": exact, "farley_lb0": round(float(mu0.sum() / max(1.0, U)), 6),
        "supp0_len": len(supp0),
    }
    if exact and best <= 1.0 + 1e-7:
        rec["full_lp"] = round(val0, 6)
        if abs(val0 - 4.0) < 1e-5:
            sp, tg, tp, pts = E.tight_sets_and_splits(MC, cone, mu0, 4)
            rec.update({"cs_supp": len(sp), "cs_tight": len(tg), "cs_splits": len(pts)})
            if len(pts) == 0:
                rec["status"] = "excluded_integrality"
                rec["sec"] = round(time.time() - t0, 2)
                return rec
    # Even if pricing didn't certify mu0 (e.g. an improving non-proj POVM column exists OR pricing hit budget!),
    # run CG on full MC (up to 45s) if best > 1 + 1e-6 to measure TRUE FULL LP!
    if best > 1.0 + 1e-6:
        rc = E.run_cg(MC, cone, init_cols=pm, stop_lb=None, seconds=35.0, max_iter=60, node_budget=30000, multi_col=4)
        rec["cg_lp"] = round(rc["lp_restricted"], 6)
        rec["cg_lb"] = round(rc["best_lb"], 6)
        rec["cg_complete"] = rc["complete"]
        rec["cg_iters"] = rc["iters"]
        if rc["complete"] and abs(rc["lp_restricted"] - 4.0) < 1e-5:
            sp, tg, tp, pts = E.tight_sets_and_splits(MC, cone, rc["last_mu"], 4)
            rec.update({"cs_supp": len(sp), "cs_tight": len(tg), "cs_splits": len(pts)})
            if len(pts) == 0:
                rec["status"] = "excluded_integrality"
                rec["sec"] = round(time.time() - t0, 2)
                return rec
        if rc["best_lb"] > 4.0 + 1e-4:
            rec["status"] = "excluded_lb"
            rec["sec"] = round(time.time() - t0, 2)
            return rec

    # Direct adversarial disjoint 4-partition refutation on FULL MC (works EVEN IF LP < 4.0!!)!
    d4 = direct_no_4cover_at_I(MC, cone, K=4, seed_wis=supp0[:10], max_steps=35, node_cap=20000)
    rec["direct4"] = {k: v for k, v in d4.items() if k != "S_words"}
    if d4["status"] == "refuted_4part":
        rec["status"] = "excluded_4part_at_I"
        rec["S_words"] = d4["S_words"]
    elif d4["status"] == "CANDIDATE_COVER_FOUND":
        rec["status"] = "CANDIDATE_4COVER_FOUND"
        rec["bins"] = d4["bins"]
    else:
        rec["status"] = "unresolved"
    rec["sec"] = round(time.time() - t0, 2)
    return rec


def eval_noncab_u12(args):
    tag, idx, target = args
    t0 = time.time()
    rays, bases = E.load_lib("u12")
    used = sorted({r for b in idx for r in bases[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [rays[r] for r in used]
    sridx = [tuple(rmap[r] for r in bases[b]) for b in idx]
    lines, line_inc = E.build_generators(rvecs, tol=1e-9)
    import run_e57_9to11 as R911
    hs = R911.hard_sample_words(rvecs, sridx, lines, line_inc, n_total=260, seed=19)
    MC = E.MinConfig(rvecs, sridx, rset_masks=hs, is_complete=False, precomp_gens=(lines, line_inc))
    cone = E.FastCone(MC, G=np.eye(3))
    for wi in range(min(100, MC.nw)):
        if not cone.in_K(MC.rset_masks[wi]):
            return {"tag": tag, "idx": list(idx), "m": len(idx), "target": target,
                    "status": "dead_at_I", "dead_word": list(MC.rep_word(wi)), "sec": round(time.time() - t0, 2)}
    # Rank by fewest high-incidence special lines and look for (target+1)-clique!
    hi_m = sum((1 << li) for li, inc in enumerate(line_inc) if inc.bit_count() >= 3)
    ld = [(MC.elig_word(i) & ((1 << MC.nl) - 1)).bit_count() for i in range(MC.nw)]
    hd = [(MC.elig_word(i) & hi_m).bit_count() for i in range(MC.nw)]
    ord_lo = sorted(range(MC.nw), key=lambda i: (hd[i], ld[i]))
    cl = E.find_clique(MC, cone, ord_lo[:90], target + 1, budget=80000)
    if len(cl) >= target + 1:
        return {"tag": tag, "idx": list(idx), "m": len(idx), "target": target,
                "status": "excluded_clique", "best_lb": float(len(cl)),
                "clique_words": [list(MC.rep_word(w)) for w in cl], "sec": round(time.time() - t0, 2)}
    # Try tiny 35-word CG on ord_lo[:35]
    MCt = E.MinConfig(rvecs, sridx, rset_masks=[hs[i] for i in ord_lo[:35]], is_complete=False, precomp_gens=(lines, line_inc))
    ct = E.FastCone(MCt, G=np.eye(3))
    rt = E.run_cg(MCt, ct, init_cols=MCt.proj_masks(include_type_iii=False), stop_lb=target + 0.05,
                  seconds=15.0, max_iter=60, node_budget=25000, multi_col=6)
    if rt["best_lb"] > target + 1e-4:
        return {"tag": tag, "idx": list(idx), "m": len(idx), "target": target,
                "status": "excluded_lb", "best_lb": round(rt["best_lb"], 6), "sec": round(time.time() - t0, 2)}
    # Larger random clique search
    rng = random.Random(99)
    extra = []
    seen = set(hs)
    for _ in range(1500):
        rm = 0
        for s in sridx: rm |= 1 << s[rng.randrange(len(s))]
        if rm not in seen: seen.add(rm); extra.append(rm)
    MC2 = E.MinConfig(rvecs, sridx, rset_masks=extra[:400], is_complete=False, precomp_gens=(lines, line_inc))
    c2 = E.FastCone(MC2, G=np.eye(3))
    hd2 = [(MC2.elig_word(i) & hi_m).bit_count() for i in range(MC2.nw)]
    ld2 = [(MC2.elig_word(i) & ((1 << MC2.nl) - 1)).bit_count() for i in range(MC2.nw)]
    o2 = sorted(range(MC2.nw), key=lambda i: (hd2[i], ld2[i]))
    cl2 = E.find_clique(MC2, c2, o2[:110], target + 1, budget=100000)
    if len(cl2) >= target + 1:
        return {"tag": tag, "idx": list(idx), "m": len(idx), "target": target,
                "status": "excluded_clique", "best_lb": float(len(cl2)),
                "clique_words": [list(MC2.rep_word(w)) for w in cl2], "sec": round(time.time() - t0, 2)}
    return {"tag": tag, "idx": list(idx), "m": len(idx), "target": target,
            "status": "unresolved", "best_lb": round(rt["best_lb"], 6), "max_clique": max(len(cl), len(cl2)),
            "sec": round(time.time() - t0, 2)}


def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    rays, bases = E.load_lib("u12")
    rays_e, bases_e = E.load_lib("e57")
    rk_u = {RUG.canon_key(r): i for i, r in enumerate(rays)}
    bk_u = {frozenset(b): i for i, b in enumerate(bases)}
    e57_in_u12 = [bk_u[frozenset(rk_u[RUG.canon_key(rays_e[r])] for r in bas)] for bas in bases_e]
    e57_set = set(e57_in_u12)
    cab9 = sorted(e57_in_u12[1:10])
    cab9_set = set(cab9)
    std_b = e57_in_u12[0]
    std, by_axis, other = RUG.classify_bases(rays, bases)
    non_e57_axis = [b for b in sorted(by_axis[0] + by_axis[1] + by_axis[2]) if b not in cab9_set]
    e57_four = sorted(e57_in_u12[10:22])
    non_e57_four = [b for b in other if b not in e57_set]

    g1728 = RUG.u12_monomial_group(rays, bases)
    stab9 = [bp for bp in g1728 if {bp[b] for b in cab9} == cab9_set]
    # ALL 58 ten-basis extensions + ALL 1,653 eleven-basis extensions of cab9 inside u12!
    o10 = RUG.orbits_of([cab9 + [b] for b in range(67) if b not in cab9_set], stab9)
    o11 = RUG.orbits_of([cab9 + list(c) for c in itertools.combinations([b for b in range(67) if b not in cab9_set], 2)], stab9)
    assert sum(s for _, s in o10) == 58 and sum(s for _, s in o11) == 1653
    print(f"EXACT u12 Cabello-9 extension orbits: m=10 -> {len(o10)} orbits (58 configs); m=11 -> {len(o11)} orbits (1,653 configs)", flush=True)

    cab_jobs = []
    for rep, sz in o10:
        ext = [b for b in rep if b not in cab9_set]
        tag = "ext10_e57" if all(b in e57_set for b in ext) else "ext10_u12new"
        cab_jobs.append((tag, rep, sz))
    for rep, sz in o11:
        ext = [b for b in rep if b not in cab9_set]
        if all(b in e57_set for b in ext):
            tag = "ext11_e57"
        elif std_b in ext:
            tag = "ext11_0_a" if any(b in non_e57_axis for b in ext) else "ext11_0_f"
        elif all(b in non_e57_axis for b in ext):
            tag = "ext11_aa"
        elif any(b in non_e57_axis for b in ext):
            tag = "ext11_af_e" if any(b in e57_four for b in ext) else "ext11_af_n"
        else:
            tag = "ext11_ff_en" if any(b in e57_four for b in ext) else "ext11_ff_nn"
        cab_jobs.append((tag, rep, sz))

    print(f"\n=== A. ALL {len(cab_jobs)} u12 CABELLO-9 EXTENSION ORBITS (1,711 CONFIGS TOTAL) ===", flush=True)
    out_cab = os.path.join(HERE, "results", "u12_cab9_all_orbits.jsonl")
    recs_cab = []
    with open(out_cab, "w") as out, Pool(procs) as pool:
        for r in pool.imap_unordered(eval_cab9_ext, cab_jobs):
            recs_cab.append(r)
            out.write(json.dumps(r) + "\n")
            out.flush()
            print(f"  [{r['tag']:12s}] m={r['m']} sz={r['orbit_size']:3d} nw={r['nw']:4d} nl={r['nl']:3d} "
                  f"proj_lp={r['proj_lp']} cg_lp={r.get('cg_lp')} lb0={r['farley_lb0']} "
                  f"cs={r.get('cs_splits')} d4={r.get('direct4',{}).get('n_S')} -> {r['status']} ({r['sec']}s)", flush=True)
    print("CAB9-u12 summary:", Counter(r["status"] for r in recs_cab),
          "configs:", {st: sum(r["orbit_size"] for r in recs_cab if r["status"] == st) for st in set(r["status"] for r in recs_cab)}, flush=True)

    # Now resolve the remaining non-cab9 u12 jobs from u12_gauss2.jsonl!
    prev = [json.loads(l) for l in open(os.path.join(HERE, "results", "u12_gauss2.jsonl"))]
    noncab_rem = [r for r in prev if r["lib"] == "u12" and not r["tag"].startswith("u12_cab9")
                  and r["status"] not in ("dead_at_I", "excluded_lb", "excluded_integrality", "excluded_split_extend")]
    print(f"\n=== B. RESOLVING {len(noncab_rem)} NON-CAB9 u12 LEFTOVERS ===", flush=True)
    nc_jobs = []
    for r in noncab_rem:
        if r["tag"].startswith("u12_dualrev"):
            # Could contain a conjugate of cab9! Run eval_cab9_ext on it!
            nc_jobs.append(("dual", r["tag"], tuple(r["idx"]), r["target"]))
        else:
            nc_jobs.append(("clq", r["tag"], tuple(r["idx"]), r["target"]))
    out_nc = os.path.join(HERE, "results", "u12_noncab_pass2.jsonl")
    hist_nc = Counter()
    with open(out_nc, "w") as out, Pool(procs) as pool:
        clq_args = [(t, idx, tgt) for k, t, idx, tgt in nc_jobs if k == "clq"]
        for r in pool.imap_unordered(eval_noncab_u12, clq_args):
            hist_nc[r["status"]] += 1
            out.write(json.dumps(r) + "\n"); out.flush()
            print(f"  [{r['tag']}] m={r['m']} -> {r['status']} lb={r.get('best_lb')} ({r['sec']}s)", flush=True)
        dual_args = [(t, idx, 1) for k, t, idx, tgt in nc_jobs if k == "dual"]
        for r in pool.imap_unordered(eval_cab9_ext, dual_args):
            hist_nc[r["status"]] += 1
            out.write(json.dumps(r) + "\n"); out.flush()
            print(f"  [{r['tag']}] m={r['m']} -> {r['status']} lp={r.get('cg_lp', r['proj_lp'])} ({r['sec']}s)", flush=True)
    print("NON-CAB9 u12 pass2 summary:", dict(hist_nc), flush=True)


if __name__ == "__main__":
    main()
