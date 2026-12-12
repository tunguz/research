#!/usr/bin/env python3
"""Resumable greedy downward-cascade exact all-state Z[sqrt(-3)] certifier for
E57 m = 11 -> 10 -> 9 (K = 4, min >= 5), strictly disjoint from Round 3 (92 Cabello-9
supersets) and Round 5 exact bundles.

Shards outputs to round6/lib8to11/certs/e57_m{11,10,9}_r6_sXX.json.gz (<= 8.8 MiB each).
"""
import argparse
import glob
import gzip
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

R6 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R6))
R5 = os.path.join(ROOT, "round5", "lib8to11")
R4 = os.path.join(ROOT, "round4", "lib8to11")
for _p in (R6, R5, R4):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import certify_engine_r6 as R6E  # noqa: E402
from sweep_m8_complete import save_sharded_bundles  # noqa: E402

_G57 = None
def _init_w():
    global _G57
    _G57 = R6E.C.GlobalE57()


def _worker(args):
    m, idx, sz, nw, comp, ptag, ew, ghv, w_bud, t_bud, ncap, max_gd, max_gl, n_pool, pref_ref, seed_off = args
    sgr = [_G57.bases[b] for b in idx]
    gh = R6E.E.hmat9(np.array(ghv)) if ghv is not None else None
    cobj, info = R6E.certify_orbit_r6(
        _G57, sgr, K=4, max_exact=12000, n_pool=n_pool, extra_words=ew,
        w_budget=w_bud, total_budget=t_bud, local_node_cap=ncap,
        max_g_depth=max_gd, max_g_leaves=max_gl, use_voronoi=True,
        prefer_refute=pref_ref, seed=sum(idx) * 29 + m * 7 + seed_off, ref_G_hint=gh,
    )
    info["m"] = m; info["idx"] = idx; info["orbit_size"] = sz
    info["nw"] = nw; info["comp"] = comp; info["ptag"] = ptag
    ent = {"idx": idx, "orbit_size": sz, "proof": cobj} if cobj is not None else None
    return info, ent


def load_r5_set(m):
    s = set()
    for fn in (f"e57_m{m}_emptyW.json.gz", f"e57_m{m}_live_exact.json.gz"):
        p = os.path.join(R5, "certs", fn)
        if os.path.exists(p):
            d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
            for e in d["entries"]:
                s.add(tuple(e["idx"]))
    return s


def load_r6_entries(m):
    out = {}
    for p in sorted(glob.glob(os.path.join(R6, "certs", f"e57_m{m}_r6_s*.json.gz"))):
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        for e in d["entries"]:
            out[tuple(e["idx"])] = e
    return out


def expand_orbits(bperms, idx_iter):
    out = set()
    for idx in idx_iter:
        for bp in bperms:
            out.add(tuple(sorted(bp[b] for b in idx)))
    return out


def down1(cfgs):
    out = set()
    for c in cfgs:
        for i in range(len(c)):
            out.add(c[:i] + c[i + 1:])
    return out


def canon_orb(bperms, idx):
    return min(tuple(sorted(bp[b] for b in idx)) for bp in bperms)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=("m11", "m10", "m9", "all"), required=True)
    ap.add_argument("--procs", type=int, default=6)
    ap.add_argument("--w-budget", type=float, default=5.5)
    ap.add_argument("--t-budget", type=float, default=26.0)
    ap.add_argument("--node-cap", type=int, default=7000)
    ap.add_argument("--max-gd", type=int, default=0)
    ap.add_argument("--max-gl", type=int, default=16)
    ap.add_argument("--n-pool", type=int, default=1600)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--max-mb", type=float, default=55.0)
    ap.add_argument("--max-nw", type=int, default=0, help="If >0, restrict to comp==True and nw<=max_nw")
    ap.add_argument("--only-noni3", action="store_true", help="Restrict to clique or W_nonempty_missing_I3/inconclusive_dead_I3")
    ap.add_argument("--m11-subset", choices=("all", "priority", "comp", "smart"), default="smart")
    ap.add_argument("--prefer-refute", action="store_true")
    ap.add_argument("--seed-off", type=int, default=11)
    ap.add_argument("--save-every", type=int, default=30)
    ap.add_argument("--pass-tag", type=str, default="p1")
    args = ap.parse_args()
    assert 1 <= args.procs <= 6, "Concurrency cap <= 6 required!"

    G57 = R6E.C.GlobalE57()
    bperms = G57.g432_bperms
    cab9 = frozenset(range(1, 10))
    other13 = [b for b in range(22) if b not in cab9]
    r3_by_m = {
        9: {tuple(sorted(cab9))},
        10: {tuple(sorted(list(cab9) + [b])) for b in other13},
        11: {tuple(sorted(list(cab9) + list(p))) for p in itertools.combinations(other13, 2)},
    }

    r4_m11 = {tuple(r["idx"]): r for r in (json.loads(l) for l in open(os.path.join(R4, "results", "e57_m11_final.jsonl")))}
    # Top-50 tightest m=11 excluded_lb orbits (nearest min_lb = 4.013841)
    lb_m11 = sorted((r for r in r4_m11.values() if r["status"] == "excluded_lb"), key=lambda r: r.get("best_lb", 9.0))
    top50_tight = {tuple(r["idx"]) for r in lb_m11[:50]}

    def compute_cov():
        c11 = expand_orbits(bperms, load_r5_set(11) | set(load_r6_entries(11).keys())) | r3_by_m[11]
        c10 = expand_orbits(bperms, load_r5_set(10) | set(load_r6_entries(10).keys())) | r3_by_m[10] | down1(c11)
        c9  = expand_orbits(bperms, load_r5_set(9)  | set(load_r6_entries(9).keys()))  | r3_by_m[9]  | down1(c10)
        return c11, c10, c9

    def run_m(m):
        c11, c10, c9 = compute_cov()
        cov_cur = {11: c11, 10: c10, 9: c9}[m]
        cov_below = {11: c10, 10: c9, 9: set()}[m]
        r5_s = load_r5_set(m)
        r6_e = load_r6_entries(m)
        rows = [json.loads(l) for l in open(os.path.join(R5, "results", f"e57_m{m}_tier1_class.jsonl"))]

        # Build fast orbit-rep list and marginal downward gain heuristic (number of uncov (m-1)-subsets of rep * orbit_size)
        cands = []
        skipped_cov = 0
        for r in rows:
            k = tuple(r["idx"])
            if k in r5_s or k in r6_e or k in cov_cur:
                skipped_cov += 1
                continue
            comp = bool(r.get("comp", False))
            nw = int(r.get("nw", 999999))
            if args.max_nw > 0 and not (comp and nw <= args.max_nw):
                continue
            wp = r.get("witness_probe_K4") or {}
            is_noni3 = (r["w_class"] == "W_nonempty_missing_I3") or (m == 11 and r["w_class"] == "inconclusive_dead_I3")
            ew = ()
            if wp.get("clique_words"):
                ew = wp["clique_words"]
            elif m == 11 and k in r4_m11:
                ew = r4_m11[k].get("clique_words") or r4_m11[k].get("S_words") or ()
            # Compute fraction of rep's m subsets of size m-1 currently uncovered!
            uncov_sub = sum(1 for i in range(m) if (k[:i] + k[i + 1:]) not in cov_below) if m > 9 else 1
            marg_score = uncov_sub * r["orbit_size"]

            is_clq = bool(wp.get("clique_words")) or (m == 11 and k in r4_m11 and r4_m11[k]["status"] == "excluded_clique")
            if args.only_noni3 and not (is_clq or is_noni3):
                continue
            has0 = (0 in k)
            ncab = len(cab9.intersection(k))
            if m == 11:
                if is_clq:
                    ptag = "clique"; grp = 0
                elif is_noni3:
                    ptag = "nonI3"; grp = 1
                elif k in top50_tight:
                    ptag = "tight50"; grp = 2
                elif comp:
                    ptag = "comp_I3"; grp = 3
                else:
                    if args.m11_subset == "comp":
                        continue
                    ptag = "greedy_pool"; grp = 4
                if args.m11_subset == "priority" and grp == 4 and args.limit == 0:
                    continue
                if args.m11_subset == "smart":
                    prio = (0 if is_clq else 1, 0 if is_noni3 else 1, 0 if comp else 1,
                            0 if has0 else 1, nw if comp else 999999, -ncab, -marg_score, k)
                else:
                    prio = (0 if comp else 1, grp, nw if comp else 0, -marg_score, k)
            else:
                ptag = "clique" if is_clq else ("nonI3" if is_noni3 else ("comp_I3" if comp else "pool_I3"))
                prio = (0 if is_clq else 1, 0 if is_noni3 else 1, 0 if comp else 1,
                        0 if has0 else 1, nw if comp else 999999, -ncab, -marg_score, k)

            cands.append((prio, (m, r["idx"], r["orbit_size"], nw, comp, ptag, ew,
                                 r.get("witness_G_hvec9"), args.w_budget, args.t_budget,
                                 args.node_cap, args.max_gd, args.max_gl, args.n_pool,
                                 args.prefer_refute, args.seed_off)))
        cands.sort(key=lambda x: x[0])
        if args.limit > 0:
            cands = cands[:args.limit]
        task_args = [x[1] for x in cands]

        print(f"\n=== E57 m={m} R6 cascade [{args.pass_tag}]: {len(task_args)} tasks "
              f"(skipped_covered={skipped_cov}, R5={len(r5_s)}, R6_already={len(r6_e)}, "
              f"cov_cfgs={len(cov_cur):,}, procs={args.procs}) ===", flush=True)
        print("  by ptag:", dict(Counter(a[5] for a in task_args)), flush=True)
        if not task_args:
            return

        t0 = time.time()
        hc = Counter(); cc = Counter(); phit = Counter(); infos = []; alarms = []
        tot_nodes = 0; tot_nG = 0
        with Pool(args.procs, initializer=_init_w) as pool:
            for i, (info, ent) in enumerate(pool.imap_unordered(_worker, task_args), 1):
                infos.append(info)
                hc[info["tier"]] += 1; cc[info["tier"]] += info["orbit_size"]
                phit[(info["ptag"], info["tier"])] += 1
                if info.get("alarm_G"):
                    alarms.append({"m": m, "idx": info["idx"], "alarm_G": info["alarm_G"]})
                    print(f"  !!! ALARM potential <45 at m={m} {info['idx']}: {info['alarm_G']}", flush=True)
                if ent is not None:
                    r6_e[tuple(ent["idx"])] = ent
                    tot_nodes += info.get("nodes", 0); tot_nG += info.get("nG", 0)
                if i % 20 == 0 or i == len(task_args):
                    print(f"  [m{m}_{args.pass_tag}] {i}/{len(task_args)} ({time.time()-t0:.1f}s) "
                          f"{dict(hc)} cfgs={dict(cc)} R6_tot={len(r6_e)} (nodes={tot_nodes}, nG={tot_nG})", flush=True)
                if i % args.save_every == 0 and r6_e:
                    sh = save_sharded_bundles(r6_e, f"e57_m{m}_r6", m, 4, "r6_live_gsplit", level=6)
                    tb = sum(x[2] for x in sh)
                    print(f"    ckpt m={m}: {len(r6_e)} R6 certs ({len(sh)} shards, {tb:,} B gz)", flush=True)
                    if tb > args.max_mb * 1024 * 1024:
                        print(f"    hit max_mb={args.max_mb}, stopping m={m} cleanly!", flush=True)
                        pool.terminate()
                        break

        sh = save_sharded_bundles(r6_e, f"e57_m{m}_r6", m, 4, "r6_live_gsplit", level=9)
        tb = sum(x[2] for x in sh)
        with open(os.path.join(R6, "results", f"e57_m{m}_r6_{args.pass_tag}.jsonl"), "w", encoding="utf-8") as f:
            for info in sorted(infos, key=lambda x: x["idx"]):
                f.write(json.dumps(info) + "\n")
        if alarms:
            with open(os.path.join(R6, "results", f"e57_m{m}_r6_alarms_{args.pass_tag}.json"), "w") as f:
                json.dump(alarms, f, indent=2)
        c11n, c10n, c9n = compute_cov()
        print(f"DONE m={m} [{args.pass_tag}] in {time.time()-t0:.1f}s: R6={len(r6_e)} ({tb:,} B gz) "
              f"by_ptag={dict(sorted(phit.items()))}", flush=True)
        print(f"  CUMULATIVE (R3+R5+R6): m11={len(c11n):,}/705,432 ({100*len(c11n)/705432:.2f}%) "
              f"m10={len(c10n):,}/646,646 ({100*len(c10n)/646646:.2f}%) "
              f"m9={len(c9n):,}/497,420 ({100*len(c9n)/497420:.2f}%)", flush=True)

    modes = [11, 10, 9] if args.mode == "all" else [int(args.mode[1:])]
    for m in modes:
        run_m(m)


if __name__ == "__main__":
    main()
