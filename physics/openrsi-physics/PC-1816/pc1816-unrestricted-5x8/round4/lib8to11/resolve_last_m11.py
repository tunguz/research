#!/usr/bin/env python3
"""Targeted Pass 3 resolver for the single remaining E57 m=11 orbit
[3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 19] (orbit_size=432) at G = I/3 vs T(11) = 4.
Updates results/e57_m11_final.jsonl and results/e57_monotonicity_final.json if closed.
"""
import itertools
import json
import os
import sys
import time
from collections import Counter

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import engine as E  # noqa: E402
import run_e57 as R57  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
from cover import maximal_masks  # noqa: E402

IDX = [3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 19]
ORB_SZ = 432
NINE_MASK = sum(1 << b for b in range(1, 10))


def main():
    t0 = time.time()
    R57.init_worker()
    used = sorted({r for b in IDX for r in R57._BASES[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [R57._RAYS[r] for r in used]
    sridx = [tuple(rmap[r] for r in R57._BASES[b]) for b in IDX]
    lines, line_inc = R57.config_gens_from_global(used)

    res = None
    configs = [
        (1200, 120000, 35.0, 9001, False),
        (1600, 150000, 45.0, 17777, True),
        (2000, 180000, 60.0, 31415, False),
        (2500, 200000, 60.0, 42424, True),
    ]
    for attempt, (npool, ncap, tcap, sd, use_lp_seed) in enumerate(configs, 1):
        ta = time.time()
        pool = RK.build_hard_pool(rvecs, sridx, lines, line_inc, n_pool=npool, seed=sd)
        MC = E.MinConfig(rvecs, sridx, rset_masks=pool, is_complete=False, precomp_gens=(lines, line_inc))
        cone = E.FastCone(MC, G=np.eye(3))
        print(f"attempt {attempt}: npool={MC.nw} nr={MC.nr} nl={MC.nl}", flush=True)

        # Dead check
        for wi in range(min(300, MC.nw)):
            if not cone.in_K(MC.rset_masks[wi]):
                res = {"idx": IDX, "m": 11, "orbit_size": ORB_SZ, "target": 4,
                       "status": "dead_at_I", "pass": 3, "attempt": attempt,
                       "dead_word": list(MC.rep_word(wi)), "sec": round(time.time() - t0, 2)}
                break
        if res:
            break

        # 5-clique check
        cl = E.find_clique(MC, cone, list(range(min(140, MC.nw))), 5, budget=120000)
        print(f"  clique={len(cl)} ({time.time()-ta:.1f}s)", flush=True)
        if len(cl) >= 5:
            res = {"idx": IDX, "m": 11, "orbit_size": ORB_SZ, "target": 4,
                   "status": "excluded_clique", "pass": 3, "attempt": attempt, "best_lb": 5.0,
                   "clique_words": [list(MC.rep_word(w)) for w in cl], "sec": round(time.time() - t0, 2)}
            break

        # Direct 4-partition refutation
        seed_wis = list(cl)
        if use_lp_seed:
            pm = MC.proj_masks(include_type_iii=False)
            if pm:
                cols = maximal_masks([1 << i for i in range(MC.nw)] + pm)
                _, mu0 = E.lp_dual_highs(cols, MC.nw)
                supp = [int(i) for i in np.argsort(-mu0) if mu0[i] > 1e-9]
                for wi in supp[:10]:
                    if wi not in seed_wis:
                        seed_wis.append(wi)
        for wi in range(MC.nw):
            if len(seed_wis) >= 7:
                break
            if wi not in seed_wis:
                seed_wis.append(wi)
        ok, S, nd = RK.refute_kpart(MC, cone, K=4, seed_wis=seed_wis, max_steps=60,
                                    node_cap=ncap, time_cap=tcap)
        print(f"  kpart ok={ok} n_S={len(S)} nodes={nd} ({time.time()-ta:.1f}s)", flush=True)
        if ok:
            res = {"idx": IDX, "m": 11, "orbit_size": ORB_SZ, "target": 4,
                   "status": "excluded_4part_at_I", "pass": 3, "attempt": attempt,
                   "n_S": len(S), "nodes": nd,
                   "S_words": [list(MC.rep_word(w)) for w in S], "sec": round(time.time() - t0, 2)}
            break

        # Try Farley-stopped CG on smaller pool
        if attempt == 2:
            pm = MC.proj_masks(include_type_iii=False)
            if pm:
                rc = E.run_cg(MC, cone, init_cols=pm, stop_lb=4.02, seconds=30.0,
                              max_iter=100, node_budget=40000, multi_col=6)
                print(f"  cg best_lb={rc['best_lb']:.6f} status={rc['status']}", flush=True)
                if rc["best_lb"] > 4.0 + 1e-4:
                    res = {"idx": IDX, "m": 11, "orbit_size": ORB_SZ, "target": 4,
                           "status": "excluded_lb", "pass": 3, "attempt": attempt,
                           "best_lb": round(rc["best_lb"], 6), "sec": round(time.time() - t0, 2)}
                    break

    if res is None:
        res = {"idx": IDX, "m": 11, "orbit_size": ORB_SZ, "target": 4,
               "status": "unresolved", "pass": 3, "sec": round(time.time() - t0, 2)}

    p3_path = os.path.join(HERE, "results", "e57_m11_pass3.json")
    with open(p3_path, "w") as f:
        json.dump(res, f, indent=2)
    print("PASS 3 RESULT:", res["status"], f"({res['sec']}s)", flush=True)

    if res["status"] != "unresolved":
        f_path = os.path.join(HERE, "results", "e57_m11_final.jsonl")
        rows = [json.loads(l) for l in open(f_path) if l.strip()]
        assert len(rows) == 2168
        replaced = 0
        final = {}
        for r in rows:
            t = tuple(r["idx"])
            if t == tuple(IDX):
                assert r["status"] == "unresolved" and r["orbit_size"] == ORB_SZ
                final[t] = res
                replaced += 1
            else:
                final[t] = r
        assert replaced == 1
        fhist = Counter()
        chist = Counter()
        with open(f_path, "w") as out:
            for k in sorted(final):
                r = final[k]
                fhist[r["status"]] += 1
                chist[r["status"]] += r["orbit_size"]
                out.write(json.dumps(r) + "\n")
        print(f"UPDATED e57_m11_final.jsonl: orbits={dict(fhist)} configs={dict(chist)}", flush=True)

        # Recompute e57_monotonicity_final.json
        perms, lo_tabs, hi_tabs = R57.build_g432()
        o11 = R57.enumerate_orbits(11, perms, lo_tabs, hi_tabs)
        st_code = {"unresolved": 0, "dead_at_I": 1, "excluded_clique": 2, "excluded_lb": 3,
                   "excluded_4part_at_I": 4, "excluded_integrality": 5, "closed_round3_exact_allstate": 6}
        inv_code = {v: k for k, v in st_code.items()}
        m11_arr = bytearray(1 << 22)
        for rm, rt, _ in o11:
            code = 6 if (rm & NINE_MASK) == NINE_MASK else st_code[final[rt]["status"]]
            xl, xh = rm & 0x7FF, rm >> 11
            for pi in range(len(perms)):
                m11_arr[lo_tabs[pi][xl] | hi_tabs[pi][xh]] = code
        mono = {"m11": {"total_orbits": 2172, "round3_exact_orbits": 4, "round3_exact_configs": 78,
                        "unrelated_orbits": dict(fhist), "unrelated_configs": dict(chist)}}
        for mm in (9, 10):
            om = R57.enumerate_orbits(mm, perms, lo_tabs, hi_tabs)
            oh = Counter(); ch = Counter()
            uncov = []
            for rm, rt, sz in om:
                if (rm & NINE_MASK) == NINE_MASK:
                    oh["closed_round3_exact_allstate"] += 1; ch["closed_round3_exact_allstate"] += sz; continue
                rem_b = [b for b in range(22) if not ((rm >> b) & 1)]
                need = 11 - mm
                best_c = 0
                for add in itertools.combinations(rem_b, need):
                    sm = rm
                    for b in add: sm |= 1 << b
                    c = m11_arr[sm]
                    if c > 0 and c != 6:
                        best_c = c; break
                    if c == 6:
                        best_c = 6
                lbl = inv_code[best_c]
                oh[lbl] += 1; ch[lbl] += sz
                if best_c == 0:
                    uncov.append(list(rt))
            mono[f"m{mm}"] = {"total_orbits": len(om), "total_configs": sum(s for _, _, s in om),
                              "by_monotonicity_orbits": dict(oh), "by_monotonicity_configs": dict(ch),
                              "uncovered_orbits": len(uncov), "uncovered_sample": uncov[:10]}
            print(f"  Monotonicity m={mm}: orbits={dict(oh)} uncov={len(uncov)}", flush=True)
        with open(os.path.join(HERE, "results", "e57_monotonicity_final.json"), "w") as f:
            json.dump(mono, f, indent=2)


if __name__ == "__main__":
    main()
