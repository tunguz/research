#!/usr/bin/env python3
"""Offline generator for compact pure-RUP streaming LRAT proofs of fast EXACT_UNSAT
fixed-skeleton 5x8 and 6x7 game instances from Step 4 (including Zarankiewicz K_{2,2}-free
extreme skeletons and 5x8 A_0-star (4,4,0) if within the 150k-conflict pure-RUP cap)."""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import gzip
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
PROOFS = HERE / "proofs"
RESULTS = HERE / "results"
DRUP2LRAT = Path("/tmp/drup2lrat_r9")

sys.path.insert(0, str(HERE))
import run_control_and_funnel_r9 as CF
import run_high_slack_cegar_r9 as HS


def main():
    cores = CF.load_80_frozen_cores()
    kt = CF.exact_unitary_kill_tables()
    targets = HS.make_curated_targets(cores, kt)
    hunt = json.loads((RESULTS / "high_slack_hunt_r9.json").read_text(encoding="utf-8"))
    unsat_tags = {r["tag"] for r in hunt["runs"] if r["status"] == "EXACT_UNSAT"}
    print(f"Emitting pure-RUP LRAT proofs for fast EXACT_UNSAT game skeletons ({len(unsat_tags)} candidates)...")

    game_proofs = []
    for tgt in targets:
        tag = tgt["tag"]
        if tag not in unsat_tags:
            continue
        t0 = time.time()
        R = tgt["R"]
        At = [tuple(t) for t in tgt["A_tris"]]
        Bt = [tuple(t) for t in tgt["B_tris"]]
        nv, cls, ev, _ = CF.build_fixed_skeleton_game_cnf(R, At, Bt)
        with Solver(name="cadical195", bootstrap_with=cls, with_proof=True) as slv:
            for opt in ("elim", "decompose", "vivify", "probe", "ternary", "transred",
                        "subsume", "compact", "inprocessing"):
                try:
                    slv.configure({opt: 0})
                except Exception:
                    pass
            slv.conf_budget(150000)
            res = slv.solve_limited()
            if res is not False:
                print(f"  SKIP {tag:24s}: >150k confs with inprocessing=0 ({time.time()-t0:.2f}s)")
                continue
            plines = slv.get_proof()
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            cnf_f = td_p / "b.cnf"
            drup_f = td_p / "p.drup"
            lrat_f = td_p / "t.lrat"
            u_f = td_p / "u.txt"
            with open(cnf_f, "w", encoding="utf-8") as fh:
                fh.write(f"p cnf {nv} {len(cls)}\n")
                for c in cls:
                    fh.write(" ".join(str(x) for x in c) + " 0\n")
            with open(drup_f, "w", encoding="utf-8") as fh:
                for ln in plines:
                    fh.write(ln if ln.endswith("\n") else ln + "\n")
            proc = subprocess.run(
                [str(DRUP2LRAT), str(cnf_f), str(drup_f), str(lrat_f), str(u_f)],
                capture_output=True, text=True, check=True,
            )
            kv = dict(tok.split("=") for tok in proc.stdout.strip().split() if "=" in tok)
            raw_adds = int(kv["raw_adds"])
            trim_adds = int(kv["trimmed_adds"])
            body = lrat_f.read_text(encoding="utf-8")
            hdr = {
                "schema": "pc1816_r9_game_skel_lrat_v1",
                "name": tag,
                "shape": tgt["shape"],
                "R": R,
                "d": tgt["d"],
                "S_AB": tgt["S_AB"],
                "A_tris": tgt["A_tris"],
                "B_tris": tgt["B_tris"],
                "nvars": nv,
                "nclauses": len(cls),
                "raw_drup_adds": raw_adds,
                "trimmed_lrat_steps": trim_adds,
            }
            out_p = PROOFS / f"game_{tag}.lrat.gz"
            with gzip.open(out_p, "wt", encoding="utf-8", compresslevel=9) as gz:
                gz.write("c HDR " + json.dumps(hdr, separators=(",", ":")) + "\n")
                gz.write(body)
            sz = out_p.stat().st_size
            print(f"  OK   {tag:24s}: lrat={trim_adds:6d} size={sz:9,d} B ({time.time()-t0:.2f}s)")
            game_proofs.append({
                "name": tag,
                "file": f"proofs/game_{tag}.lrat.gz",
                "shape": tgt["shape"],
                "R": R,
                "d": tgt["d"],
                "S_AB": tgt["S_AB"],
                "nvars": nv,
                "nclauses": len(cls),
                "raw_drup_adds": raw_adds,
                "trimmed_lrat_steps": trim_adds,
                "bytes": sz,
                "gen_seconds": round(time.time() - t0, 3),
            })

    tot_b = sum(p["bytes"] for p in game_proofs)
    tot_s = sum(p["trimmed_lrat_steps"] for p in game_proofs)
    (RESULTS / "summary_game_lrat_r9.json").write_text(json.dumps({
        "schema": "pc1816_r9_game_lrat_summary_v1",
        "total_proofs": len(game_proofs),
        "total_bytes": tot_b,
        "total_lrat_steps": tot_s,
        "proofs": game_proofs,
    }, indent=2) + "\n", encoding="utf-8")
    print(f"DONE: {len(game_proofs)} game LRAT proofs, {tot_s:,} LRAT steps, {tot_b:,} B ({tot_b/1048576:.2f} MiB) total!")


if __name__ == "__main__":
    main()
