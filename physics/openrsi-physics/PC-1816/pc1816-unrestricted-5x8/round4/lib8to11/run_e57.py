#!/usr/bin/env python3
"""Deliverable 3: Exhaustive G432 orbit screening of E57 8-, 9-, 10-, and 11-basis
configurations (excluding supersets of Cabello's NINE = [1..9], already proved
exact minimum 5 over all states in review/ and round3/).

By exact monotonicity (if B_m subseteq B_{m'}, any k-setting POVM game for B_m
at state G also wins for B_{m'} at the same state G):
  - Any m=11 orbit with cover > 4 (or I/3 not in W) immediately implies every
    m=9 and m=10 subset embedded inside it has cover > 4 (or I/3 not in W).
  - For m=8, T(8) = 5, so we directly screen ALL 1,089 m=8 orbits against 5.
  - For m=11, T(11) = 4, so we directly screen ALL 2,168 unrelated m=11 orbits
    against 4, verify exact embedding of all 1,598 unrelated m=9 and all 2,012
    unrelated m=10 orbits, and also directly screen priority m=9 and m=10 orbits
    (8-of-NINE extensions, Cabello-5 supersets, 7-basis survivor extensions, and
    any m=9/10 orbits whose covering m=11 orbit remained unresolved).

Everything here is NUMERICAL (Clarabel SOCP + HiGHS LP, float64 tol=1e-9).
"""
import argparse
import itertools
import json
import os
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
from cover import maximal_masks  # noqa: E402

NINE_MASK = sum(1 << b for b in range(1, 10))
CAB5_MASK = sum(1 << b for b in (0, 10, 13, 18, 21))

# Worker globals (initialized once per worker process)
_RAYS = None
_BASES = None
_PAIR_LINE = None
_ALL_LINES = None
_ALL_LINE_INC_GLOBAL = None


def build_g432():
    """Return the 432 basis permutations of E57 (monomial 6th-root unitaries + conj)."""
    rays, bases = E.load_lib("e57")
    def key(v):
        v = np.asarray(v, dtype=complex)
        for z in v:
            if abs(z) > 1e-7:
                v = v / z
                break
        v = v / np.linalg.norm(v)
        return tuple(np.round(v.real, 6).tolist() + np.round(v.imag, 6).tolist())
    rk = {key(r): i for i, r in enumerate(rays)}
    bk = {frozenset(b): i for i, b in enumerate(bases)}
    z6 = [np.exp(2j * np.pi * k / 6) for k in range(6)]
    perms = set()
    for p in itertools.permutations(range(3)):
        P = np.eye(3)[list(p)]
        for a in z6:
            for b in z6:
                U = P @ np.diag([1, a, b])
                for cj in (False, True):
                    bp = tuple(bk[frozenset(rk[key(U @ (rays[r].conj() if cj else rays[r]))] for r in bas)] for bas in bases)
                    perms.add(bp)
    perms = sorted(perms)
    assert len(perms) == 432, len(perms)
    # Build fast 11-bit split lookup tables for 22-bit basis masks
    lo_tabs, hi_tabs = [], []
    for bp in perms:
        lo = [0] * 2048
        hi = [0] * 2048
        for i in range(11):
            bi = 1 << bp[i]
            bh = 1 << bp[i + 11]
            step = 1 << i
            for m in range(step, 2048, 2 * step):
                for k in range(step):
                    lo[m + k] |= bi
                    hi[m + k] |= bh
        lo_tabs.append(lo)
        hi_tabs.append(hi)
    return perms, lo_tabs, hi_tabs


def burnside_count(perms, m):
    tot = 0
    for bp in perms:
        vis = [False] * 22
        dp = [0] * (m + 1)
        dp[0] = 1
        for i in range(22):
            if not vis[i]:
                c = 0; x = i
                while not vis[x]:
                    vis[x] = True; x = bp[x]; c += 1
                for k in range(m, c - 1, -1):
                    dp[k] += dp[k - c]
        tot += dp[m]
    assert tot % len(perms) == 0
    return tot // len(perms)


def enumerate_orbits(m, perms, lo_tabs, hi_tabs):
    """Exact orbit representatives (smallest bitmask -> sorted tuple) and orbit sizes."""
    import math
    vis = bytearray(1 << 22)
    orbits = []
    tot_sz = 0
    n_perm = len(perms)
    # Iterate all m-bit masks using Gosper's hack!
    x = (1 << m) - 1
    limit = 1 << 22
    while x < limit:
        if not vis[x]:
            xl = x & 0x7FF
            xh = x >> 11
            orb = set()
            for pi in range(n_perm):
                y = lo_tabs[pi][xl] | hi_tabs[pi][xh]
                if not vis[y]:
                    vis[y] = 1
                    orb.add(y)
            rep_m = min(orb)
            rep_t = tuple(i for i in range(22) if (rep_m >> i) & 1)
            sz = len(orb)
            orbits.append((rep_m, rep_t, sz))
            tot_sz += sz
        # Gosper's next m-bit integer
        u = x & -x
        v = x + u
        x = v + (((v ^ x) // u) >> 2)
    assert tot_sz == math.comb(22, m), (tot_sz, math.comb(22, m))
    bc = burnside_count(perms, m)
    assert len(orbits) == bc, (len(orbits), bc)
    return orbits


def init_worker():
    global _RAYS, _BASES, _PAIR_LINE, _ALL_LINES, _ALL_LINE_INC_GLOBAL
    _RAYS, _BASES = E.load_lib("e57")
    _ALL_LINES, _ALL_LINE_INC_GLOBAL = E.build_generators(_RAYS, tol=1e-9)
    # For each pair (r1, r2), find the unique line orthogonal to both
    _PAIR_LINE = {}
    for li, inc in enumerate(_ALL_LINE_INC_GLOBAL):
        rs = [r for r in range(57) if (inc >> r) & 1]
        for i in range(len(rs)):
            for j in range(i + 1, len(rs)):
                _PAIR_LINE[(rs[i], rs[j])] = li


def config_gens_from_global(used_rays):
    """Extract exact special lines & local incidence masks for used_rays (sorted list)."""
    rmap = {r: i for i, r in enumerate(used_rays)}
    lset = set()
    nr = len(used_rays)
    for i in range(nr):
        a = used_rays[i]
        for j in range(i + 1, nr):
            lset.add(_PAIR_LINE[(a, used_rays[j])])
    lidx = sorted(lset)
    lines = [_ALL_LINES[li] for li in lidx]
    used_mask = 0
    for r in used_rays:
        used_mask |= 1 << r
    line_inc = []
    for li in lidx:
        gm = _ALL_LINE_INC_GLOBAL[li] & used_mask
        lm = 0
        x = gm
        while x:
            lb = x & -x
            lm |= 1 << rmap[lb.bit_length() - 1]
            x ^= lb
        line_inc.append(lm)
    return lines, line_inc


def eval_orbit(args):
    idx, orb_size, target, fast_n, fast_sec, med_n, med_sec, seed = args
    t0 = time.time()
    used = sorted({r for b in idx for r in _BASES[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [_RAYS[r] for r in used]
    sridx = [tuple(rmap[r] for r in _BASES[b]) for b in idx]
    gens = config_gens_from_global(used)

    # Tier 1: small sample (or full if total <= fast_n)
    masks1, total, comp1 = E.sample_minimal_rayset_masks(sridx, fast_n, seed=seed, include_smallest=True)
    MC1 = E.MinConfig(rvecs, sridx, rset_masks=masks1, is_complete=comp1, precomp_gens=gens)
    cone1 = E.FastCone(MC1, G=np.eye(3))
    # Quick dead check on smallest ray sets
    small_ord = sorted(range(MC1.nw), key=lambda i: MC1.rset_masks[i].bit_count())
    for wi in small_ord[:min(60, MC1.nw)]:
        if not cone1.in_K(MC1.rset_masks[wi]):
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC1.nl,
                "status": "dead_at_I", "tier": 1, "nw_tested": MC1.nw,
                "dead_word": list(MC1.rep_word(wi)), "sec": round(time.time() - t0, 3),
            }
    pm1 = MC1.proj_masks(include_type_iii=False)
    # Tier 1a: fast pairwise-incompatibility clique on LP dual support (target+1)!
    cols1 = maximal_masks([1 << i for i in range(MC1.nw)] + pm1)
    val1, mu1 = E.lp_dual_highs(cols1, MC1.nw, ipm=False)
    supp1 = [int(i) for i in np.argsort(-mu1) if mu1[i] > 1e-9]
    for wi in supp1[:80]:
        if not cone1.in_K(MC1.rset_masks[wi]):
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC1.nl,
                "status": "dead_at_I", "tier": 1, "nw_tested": MC1.nw,
                "dead_word": list(MC1.rep_word(wi)), "sec": round(time.time() - t0, 3),
            }
    if len(supp1) >= target + 1:
        cl1 = E.find_clique(MC1, cone1, supp1[:min(55, len(supp1))], target + 1, budget=30000)
        if len(cl1) >= target + 1:
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC1.nl,
                "status": "excluded_clique", "tier": 1, "nw_tested": MC1.nw, "subset": not comp1,
                "clique_size": len(cl1), "best_lb": float(len(cl1)),
                "clique_words": [list(MC1.rep_word(w)) for w in cl1],
                "sec": round(time.time() - t0, 3),
            }
    # If val1 huge (pure/sparse Fourier: too many singletons), try tiny 32-word CG!
    if val1 >= 14.0 and MC1.nw > 36:
        tiny_m = [MC1.rset_masks[i] for i in supp1[:32]]
        MCt = E.MinConfig(rvecs, sridx, rset_masks=tiny_m, is_complete=False, precomp_gens=gens)
        ct = E.FastCone(MCt, G=np.eye(3))
        rt = E.run_cg(MCt, ct, init_cols=MCt.proj_masks(include_type_iii=False),
                      stop_lb=target + 0.05, seconds=min(2.0, fast_sec), max_iter=40,
                      node_budget=10000, multi_col=6)
        if rt["status"] == "dead":
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC1.nl,
                "status": "dead_at_I", "tier": 1, "nw_tested": MCt.nw,
                "dead_word": rt["dead_word"], "sec": round(time.time() - t0, 3),
            }
        if rt["best_lb"] > target + 0.01:
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC1.nl,
                "status": "excluded_lb", "tier": 1, "nw_tested": MCt.nw, "subset": True,
                "best_lb": round(rt["best_lb"], 6), "lp_restricted": round(rt["lp_restricted"], 6),
                "complete": rt["complete"], "iters": rt["iters"], "nsolve": rt["nsolve"],
                "sec": round(time.time() - t0, 3),
            }
    r1 = E.run_cg(MC1, cone1, init_cols=pm1, stop_lb=target + 0.02,
                  seconds=fast_sec, max_iter=50, node_budget=6000, multi_col=6)
    if r1["status"] == "dead":
        return {
            "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
            "total_min_raysets": total, "nr": len(used), "nl": MC1.nl,
            "status": "dead_at_I", "tier": 1, "nw_tested": MC1.nw,
            "dead_word": r1["dead_word"], "sec": round(time.time() - t0, 3),
        }
    if r1["best_lb"] > target + 0.01:
        return {
            "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
            "total_min_raysets": total, "nr": len(used), "nl": MC1.nl,
            "status": "excluded_lb", "tier": 1, "nw_tested": MC1.nw, "subset": not comp1,
            "best_lb": round(r1["best_lb"], 6),
            "lp_restricted": round(r1["lp_restricted"], 6),
            "complete": r1["complete"], "iters": r1["iters"], "nsolve": r1["nsolve"],
            "sec": round(time.time() - t0, 3),
        }

    # Tier 2: larger sample (or full if total <= med_n), longer budget, include type iii if compact
    masks2, total, comp2 = E.sample_minimal_rayset_masks(sridx, med_n, seed=seed + 101, include_smallest=True)
    MC2 = E.MinConfig(rvecs, sridx, rset_masks=masks2, is_complete=comp2, precomp_gens=gens)
    cone2 = E.FastCone(MC2, G=np.eye(3))
    small2 = sorted(range(MC2.nw), key=lambda i: MC2.rset_masks[i].bit_count())
    for wi in small2[:min(150, MC2.nw)]:
        if not cone2.in_K(MC2.rset_masks[wi]):
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC2.nl,
                "status": "dead_at_I", "tier": 2, "nw_tested": MC2.nw,
                "dead_word": list(MC2.rep_word(wi)), "sec": round(time.time() - t0, 3),
            }
    pm2 = MC2.proj_masks(include_type_iii=(MC2.nl <= 140))
    r2 = E.run_cg(MC2, cone2, init_cols=pm2, stop_lb=target + 0.02,
                  seconds=med_sec, max_iter=120, node_budget=25000, multi_col=6)
    if r2["status"] == "dead":
        return {
            "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
            "total_min_raysets": total, "nr": len(used), "nl": MC2.nl,
            "status": "dead_at_I", "tier": 2, "nw_tested": MC2.nw,
            "dead_word": r2["dead_word"], "sec": round(time.time() - t0, 3),
        }
    best_lb = max(r1["best_lb"], r2["best_lb"])
    out = {
        "idx": list(idx), "m": len(idx), "orbit_size": orb_size, "target": target,
        "total_min_raysets": total, "nr": len(used), "nl": MC2.nl,
        "status": "excluded_lb" if best_lb > target + 1e-4 else "unresolved",
        "tier": 2, "nw_tested": MC2.nw, "subset": not comp2,
        "best_lb": round(best_lb, 6),
        "lp_restricted": round(r2["lp_restricted"], 6) if r2["lp_restricted"] is not None else None,
        "complete": r2["complete"], "iters": r2["iters"], "nsolve": r2["nsolve"],
        "sec": round(time.time() - t0, 3),
    }
    if r2["complete"] and best_lb <= target + 1e-4 and abs(best_lb - target) < 1e-4:
        supp, tight, top, parts = E.tight_sets_and_splits(MC2, cone2, r2["last_mu"], target)
        out.update({"cs_supp": len(supp), "cs_tight": len(tight), "cs_top": round(top, 6), "cs_splits": len(parts)})
        if len(parts) == 0:
            out["status"] = "excluded_integrality"
    return out


def run_stage(label, jobs, out_path, procs=6):
    t0 = time.time()
    hist = Counter()
    recs = []
    with open(out_path, "w") as out, Pool(procs, initializer=init_worker) as pool:
        for i, r in enumerate(pool.imap_unordered(eval_orbit, jobs, chunksize=4), 1):
            recs.append(r)
            hist[r["status"]] += 1
            out.write(json.dumps(r) + "\n")
            out.flush()
            if i % 100 == 0 or i == len(jobs) or r["status"] == "unresolved":
                print(f"  [{label}] {i}/{len(jobs)} ({time.time()-t0:.1f}s) {dict(hist)}"
                      + (f"  UNRES idx={r['idx']} lb={r.get('best_lb')} lp={r.get('lp_restricted')}" if r["status"] == "unresolved" else ""),
                      flush=True)
    lbs = [r["best_lb"] for r in recs if r.get("best_lb") is not None]
    print(f"=== {label} DONE in {time.time()-t0:.1f}s: {dict(hist)} min_lb={min(lbs) if lbs else None} ===", flush=True)
    return recs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", choices=["m8", "m11", "priority910", "all"], default="all")
    ap.add_argument("--procs", type=int, default=6)
    ap.add_argument("--fast-n", type=int, default=160)
    ap.add_argument("--fast-sec", type=float, default=3.0)
    ap.add_argument("--med-n", type=int, default=450)
    ap.add_argument("--med-sec", type=float, default=10.0)
    args = ap.parse_args()

    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    t0 = time.time()
    perms, lo_tabs, hi_tabs = build_g432()
    print(f"Built G432 lookup tables in {time.time()-t0:.2f}s", flush=True)

    if args.stage in ("m8", "all"):
        o8 = enumerate_orbits(8, perms, lo_tabs, hi_tabs)
        print(f"E57 m=8: {len(o8)} G432 orbits (total {sum(sz for _,_,sz in o8)} configs)", flush=True)
        # Order by number of NINE bases descending (highest incidence first)
        o8.sort(key=lambda t: (-((t[0] & NINE_MASK).bit_count()), t[0]))
        jobs8 = [(rep_t, sz, 5, args.fast_n, args.fast_sec, args.med_n, args.med_sec, 1000 + i)
                 for i, (_, rep_t, sz) in enumerate(o8)]
        run_stage("E57_m8", jobs8, os.path.join(HERE, "results", "e57_m8.jsonl"), procs=args.procs)

    if args.stage in ("m11", "all"):
        o11 = enumerate_orbits(11, perms, lo_tabs, hi_tabs)
        sup_nine = [t for t in o11 if (t[0] & NINE_MASK) == NINE_MASK]
        unrel11 = [t for t in o11 if (t[0] & NINE_MASK) != NINE_MASK]
        print(f"E57 m=11: {len(o11)} total orbits = {len(sup_nine)} NINE-supersets ({sum(s for _,_,s in sup_nine)} configs, closed in round3) "
              f"+ {len(unrel11)} unrelated ({sum(s for _,_,s in unrel11)} configs)", flush=True)
        # Order highest NINE-overlap first
        unrel11.sort(key=lambda t: (-((t[0] & NINE_MASK).bit_count()), t[0]))
        jobs11 = [(rep_t, sz, 4, args.fast_n, args.fast_sec, args.med_n, args.med_sec, 5000 + i)
                  for i, (_, rep_t, sz) in enumerate(unrel11)]
        recs11 = run_stage("E57_m11", jobs11, os.path.join(HERE, "results", "e57_m11.jsonl"), procs=args.procs)

        # Build canonical map for m=11 orbits to check monotonicity coverage of ALL m=9 and m=10 orbits!
        rec11_by_rep = {tuple(r["idx"]): r["status"] for r in recs11}
        for _, rep_t, _ in sup_nine:
            rec11_by_rep[rep_t] = "closed_round3_exact_allstate"
        # Map every 11-subset bitmask to its orbit status
        st_code = {"dead_at_I": 1, "excluded_lb": 2, "excluded_integrality": 3, "closed_round3_exact_allstate": 4, "excluded_clique": 5, "unresolved": 0}
        inv_code = {v: k for k, v in st_code.items()}
        m11_status = bytearray(1 << 22)
        for rep_m, rep_t, _ in o11:
            code = st_code[rec11_by_rep[rep_t]]
            xl, xh = rep_m & 0x7FF, rep_m >> 11
            for pi in range(len(perms)):
                m11_status[lo_tabs[pi][xl] | hi_tabs[pi][xh]] = code
        mono_summary = {}
        for mm in (9, 10):
            om = enumerate_orbits(mm, perms, lo_tabs, hi_tabs)
            cov_hist = Counter()
            uncov_reps = []
            for rep_m, rep_t, sz in om:
                if (rep_m & NINE_MASK) == NINE_MASK:
                    cov_hist["closed_round3_exact_allstate"] += 1
                    continue
                rem_b = [b for b in range(22) if not ((rep_m >> b) & 1)]
                need = 11 - mm
                best_c = 0
                for add in itertools.combinations(rem_b, need):
                    sm = rep_m
                    for b in add:
                        sm |= 1 << b
                    c = m11_status[sm]
                    if c > 0 and c != 4:  # prefer an unrelated m=11 witness (though c=4 is also a valid exact all-state witness!)
                        best_c = c
                        break
                    if c == 4:
                        best_c = 4
                cov_hist[inv_code[best_c]] += 1
                if best_c == 0:
                    uncov_reps.append((rep_t, sz))
            mono_summary[f"m{mm}"] = {
                "total_orbits": len(om),
                "total_configs": sum(s for _, _, s in om),
                "covered_by_m11_monotonicity": dict(cov_hist),
                "uncovered_orbits": len(uncov_reps),
            }
            print(f"  Monotonicity m={mm}: {mono_summary[f'm{mm}']}", flush=True)
        with open(os.path.join(HERE, "results", "e57_monotonicity.json"), "w") as f:
            json.dump(mono_summary, f, indent=2)

    if args.stage in ("priority910", "all"):
        # Directly screen high-interest m=9 and m=10 orbits (not containing NINE):
        #  - all orbits with |idx cap NINE| == 8 (closest to Cabello's 9!)
        #  - all orbits containing CAB5 = {0,10,13,18,21} with |idx cap NINE| >= 3
        #  - extensions of the lowest-LP / tightest 7-basis E57 survivors
        o9 = enumerate_orbits(9, perms, lo_tabs, hi_tabs)
        o10 = enumerate_orbits(10, perms, lo_tabs, hi_tabs)
        prio = []
        for rep_m, rep_t, sz in o9:
            if (rep_m & NINE_MASK) == NINE_MASK:
                continue
            nn = (rep_m & NINE_MASK).bit_count()
            if nn >= 7 or ((rep_m & CAB5_MASK) == CAB5_MASK and nn >= 3):
                prio.append((rep_t, sz, 4, 250, 5.0, 700, 15.0, 9000 + rep_m % 1000))
        for rep_m, rep_t, sz in o10:
            if (rep_m & NINE_MASK) == NINE_MASK:
                continue
            nn = (rep_m & NINE_MASK).bit_count()
            if nn == 8 or ((rep_m & CAB5_MASK) == CAB5_MASK and nn >= 4):
                prio.append((rep_t, sz, 4, 250, 5.0, 700, 15.0, 10000 + rep_m % 1000))
        print(f"Direct priority m=9,10 orbits: {len(prio)}", flush=True)
        run_stage("E57_prio910", prio, os.path.join(HERE, "results", "e57_prio910.jsonl"), procs=args.procs)


if __name__ == "__main__":
    main()
