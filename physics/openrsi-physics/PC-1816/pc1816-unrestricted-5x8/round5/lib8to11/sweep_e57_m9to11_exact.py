#!/usr/bin/env python3
"""Exact Z[sqrt(-3)] Tier 2 (CEGAR 5-clique) + Tier 3 (tree) all-state certifier
for COMPLETE-W (and clique-seeded) E57 m=11, m=10, and m=9 orbits (K=4, min >= 5),
skipping orbits already proved by exact downward monotonicity from higher m!
"""
import argparse
import gzip
import json
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R5 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R5))
R4 = os.path.join(ROOT, "round4", "lib8to11")
sys.path.insert(0, R5)
sys.path.insert(0, R4)

import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402
import sweep_e57_tier23_fast as T23  # noqa: E402
import sweep_e57_m8_priority as M8P  # noqa: E402


_G57 = None
def _init():
    global _G57
    _G57 = C.GlobalE57()


def expand_orbits(bperms, reps):
    s = set()
    for rep in reps:
        for bp in bperms:
            s.add(tuple(sorted(bp[b] for b in rep)))
    return s


def downward_subsets(cfgs):
    out = set()
    for c in cfgs:
        for i in range(len(c)):
            out.add(c[:i] + c[i+1:])
    return out


def _worker(args):
    m, idx, sz, w_class, extra_w, g_hint, w_bud, t_bud, ncap = args
    sgr = [_G57.bases[b] for b in idx]
    if len(extra_w) == 5:
        cobj, info, _, _, _ = M8P.try_cegar_clique(
            _G57, sgr, K=4, clique_words=extra_w, use_voronoi=True,
            w_budget=max(2.5, w_bud * 0.6), max_exact=10000, n_pool=1400, seed=sum(idx)*23 + m,
        )
        if cobj is not None:
            info["idx"] = idx; info["orbit_size"] = sz; info["w_class"] = w_class
            return info, {"idx": idx, "orbit_size": sz, "proof": cobj}
    gh = E.hmat9(np.array(g_hint)) if g_hint is not None else None
    cobj, info = T23.certify_orbit_v2(
        _G57, sgr, K=4, max_exact=10000, n_pool=1200, extra_words=extra_w,
        w_budget=w_bud, tree_budget=t_bud, node_cap=ncap,
        use_voronoi=True, seed=sum(idx)*31 + m, ref_G_hint=gh,
    )
    info["idx"] = idx; info["orbit_size"] = sz; info["w_class"] = w_class
    return info, ({"idx": idx, "orbit_size": sz, "proof": cobj} if cobj is not None else None)


def load_bundle_entries(path):
    if not os.path.exists(path):
        return {}
    d = json.loads(gzip.open(path, "rt").read())
    return {tuple(e["idx"]): e for e in d["entries"]}


def save_bundle_atomic(path, m, K, entries, level=6):
    tmp = path + ".tmp"
    out_list = [entries[k] for k in sorted(entries)]
    with gzip.open(tmp, "wt", encoding="utf-8", compresslevel=level) as f:
        json.dump({"kind": "e57_all_state_bundle_zsqrt3", "m": m, "K": K,
                   "tier": "live_clique_tree", "entries": out_list}, f, separators=(",", ":"))
    os.replace(tmp, path)
    return os.path.getsize(path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    ap.add_argument("--m11-max-nw", type=int, default=6561)
    ap.add_argument("--m10-max-nw", type=int, default=2200)
    ap.add_argument("--m9-max-nw", type=int, default=2200)
    ap.add_argument("--m11-mb", type=float, default=6.0)
    ap.add_argument("--m10-mb", type=float, default=5.0)
    ap.add_argument("--m9-mb", type=float, default=4.0)
    ap.add_argument("--w-budget", type=float, default=5.0)
    ap.add_argument("--t-budget", type=float, default=10.0)
    ap.add_argument("--node-cap", type=int, default=1800)
    args = ap.parse_args()

    G57 = C.GlobalE57()
    bperms = G57.g432_bperms
    cab9 = frozenset(range(1, 10))
    r4_m11 = {tuple(r["idx"]): r for r in (json.loads(l) for l in open(os.path.join(R4, "results", "e57_m11_final.jsonl")))}

    # Pre-seed exact covered m=11 configs: round3 Cabello-9 supersets (78) + emptyW + existing live
    emp11 = load_bundle_entries(os.path.join(R5, "certs", "e57_m11_emptyW.json.gz"))
    live11_p = os.path.join(R5, "certs", "e57_m11_live_exact.json.gz")
    live11 = load_bundle_entries(live11_p)

    # Also build Cabello-9 G432 orbit supersets (for monotonicity checking, careful: round3 proves Cabello-9 + 2 in exact Z[sqrt(-3)]!)
    import itertools
    other13 = [b for b in range(22) if b not in cab9]
    r3_m11_reps = [tuple(sorted(list(cab9) + list(p))) for p in itertools.combinations(other13, 2)]

    def run_level(m, max_nw, max_mb, mono_covered, extra_seed_map=None):
        t0 = time.time()
        emp = load_bundle_entries(os.path.join(R5, "certs", f"e57_m{m}_emptyW.json.gz"))
        live_p = os.path.join(R5, "certs", f"e57_m{m}_live_exact.json.gz")
        live = load_bundle_entries(live_p)
        rows = [json.loads(l) for l in open(os.path.join(R5, "results", f"e57_m{m}_tier1_class.jsonl"))]

        cands = []
        skipped_mono = 0
        for r in rows:
            k = tuple(r["idx"])
            if k in emp or k in live or r["w_class"] in ("exact_empty_W", "mono_empty_W", "inconclusive_dead_I3"):
                continue
            if k in mono_covered:
                skipped_mono += 1
                continue
            wp = r.get("witness_probe_K4") or {}
            is_noni3_cl = (r.get("comp") and r["w_class"] == "W_nonempty_missing_I3" and wp.get("status") == "excluded_clique")
            is_r4_cl = bool(r.get("comp") and extra_seed_map and k in extra_seed_map and extra_seed_map[k].get("status") == "excluded_clique")
            is_small_comp = bool(r.get("comp") and r["nw"] <= max_nw)
            if not (is_noni3_cl or is_r4_cl or is_small_comp):
                continue
            ew = ()
            if is_noni3_cl and wp.get("clique_words"):
                ew = wp["clique_words"]
            elif is_r4_cl and extra_seed_map[k].get("clique_words"):
                ew = extra_seed_map[k]["clique_words"]
            elif extra_seed_map and k in extra_seed_map and extra_seed_map[k].get("S_words"):
                ew = extra_seed_map[k]["S_words"]
            # Priority: smallest exact nw first (has0=True, cliques favored on ties!)
            prio = (0 if 0 in k else 1, r["nw"], 0 if (is_r4_cl or is_noni3_cl) else 1, -r["orbit_size"], k)
            cands.append((prio, (m, r["idx"], r["orbit_size"], r["w_class"], ew,
                                 r.get("witness_G_hvec9"), args.w_budget, args.t_budget, args.node_cap)))
        cands.sort(key=lambda x: x[0])
        task_args = [x[1] for x in cands]
        print(f"\n=== E57 m={m} exact live (K=4): {len(task_args)} tasks (already={len(live)}, emp={len(emp)}, mono_skip={skipped_mono}) ===", flush=True)
        hc = Counter(); cc = Counter(); infos = []
        if task_args:
            with Pool(args.procs, initializer=_init) as pool:
                for i, (info, ent) in enumerate(pool.imap_unordered(_worker, task_args), 1):
                    infos.append(info)
                    hc[info["tier"]] += 1; cc[info["tier"]] += info["orbit_size"]
                    if ent is not None:
                        live[tuple(ent["idx"])] = ent
                    if i % 25 == 0 or i == len(task_args):
                        print(f"  [m{m}_ex] {i}/{len(task_args)} ({time.time()-t0:.1f}s) {dict(hc)} cfgs={dict(cc)} saved={len(live)}", flush=True)
                    if i % 50 == 0 and live:
                        szb = save_bundle_atomic(live_p, m, 4, live, level=6)
                        print(f"    ckpt m={m}: {len(live)} certs ({szb:,} B gz)", flush=True)
                        if szb > max_mb * 1024 * 1024:
                            print(f"    hit m{m}_mb={max_mb}, stopping m={m} cleanly!", flush=True)
                            pool.terminate()
                            break
        if live:
            szb = save_bundle_atomic(live_p, m, 4, live, level=9)
        else:
            szb = 0
        with open(os.path.join(R5, "results", f"e57_m{m}_exact_log.jsonl"), "w") as f:
            for info in sorted(infos, key=lambda x: x["idx"]):
                f.write(json.dumps(info) + "\n")
        print(f"DONE m={m}: {len(live)} live exact certs ({sum(e['orbit_size'] for e in live.values())} cfgs, {szb:,} B gz) in {time.time()-t0:.1f}s", flush=True)
        return emp, live

    # Run m=11 -> propagate downward to m=10 -> run m=10 -> propagate downward to m=9 -> run m=9!
    emp11, live11 = run_level(11, args.m11_max_nw, args.m11_mb, set(), extra_seed_map=r4_m11)
    cov11 = expand_orbits(bperms, list(emp11.keys()) + list(live11.keys()) + r3_m11_reps)
    mono10 = downward_subsets(cov11)
    print(f"Downward monotonicity m=11 -> m=10: {len(mono10):,} covered m=10 configs (incl. Cab9 supersets)!", flush=True)

    emp10, live10 = run_level(10, args.m10_max_nw, args.m10_mb, mono10)
    r3_m10_reps = [tuple(sorted(list(cab9) + [b])) for b in other13]
    cov10 = mono10 | expand_orbits(bperms, list(emp10.keys()) + list(live10.keys()) + r3_m10_reps)
    mono9 = downward_subsets(cov10)
    print(f"Downward monotonicity m=10 -> m=9: {len(mono9):,} covered m=9 configs (incl. Cab9)!", flush=True)

    emp9, live9 = run_level(9, args.m9_max_nw, args.m9_mb, mono9)
    cov9 = mono9 | expand_orbits(bperms, list(emp9.keys()) + list(live9.keys()) + [tuple(sorted(cab9))])
    print(f"\nALL m=9..11 EXACT SWEEP DONE! Total covered (incl. round3): m11={len(cov11):,} m10={len(cov10):,} m9={len(cov9):,}", flush=True)


if __name__ == "__main__":
    main()
