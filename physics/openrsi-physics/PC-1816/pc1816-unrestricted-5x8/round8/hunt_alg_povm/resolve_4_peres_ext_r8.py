#!/usr/bin/env python3
"""Resolve the 4 remaining Peres-33 p7+k (m=10, 11) orbits on complete minimal raysets (comp=True),
measure exact numerical W-span of Peres-33's 5 live m=6,7 orbits,
and write the exact Z[sqrt(2)] serialized witness `certs/peres33_7x7_real_game_r8.json`.

Concurrency strictly <= 4 processes.
"""
import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
for _p in (
    str(R8),
    str(ROOT / "round5" / "proj13"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
    str(ROOT / "search"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402
import povm_core_r8 as PC  # noqa: E402
import cover as COV  # noqa: E402

S2 = math.sqrt(2.0)


def build_peres33():
    p33_raw = []
    for p in set(itertools.permutations([1, 0, 0])):
        p33_raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])):
            p33_raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * S2])):
            p33_raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * S2])):
                p33_raw.append(p)
    V = HAG.dedup_rays(p33_raw)
    bs, _, _, _ = HAG.bases_from_rays(V)
    assert len(V) == 33 and len(bs) == 16
    return V, bs


def build_mc_complete(V, bs, tup):
    s_vecs = [[V[r] for r in bs[bi]] for bi in tup]
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    MC = PC.build_mc_r8(dv, sr, max_exact=30000)
    assert MC.is_complete, f"Expected complete MC for {tup}, got nw={MC.nw} total={MC.total_min_raysets}"
    return MC


def refute_at_state_deep(MC, hard, G, K, seed_base=1, kpart_time=24.0, cg_time=75.0, is_I=False):
    """Multi-restart K-partition refutation + rigorous CG (Farley LB > K) at state G."""
    t0 = time.time()
    ok_w, _ = E.check_in_W(MC, G, tol=1e-9)
    if not ok_w:
        return {"excluded": True, "method": "not_in_W", "sec": round(time.time() - t0, 3)}

    cone = PC.make_cone_safe(MC, G=G)
    rng = random.Random(seed_base)

    # 1) Multi-restart exact K-partition refutation on complete minimal raysets
    seed_sets = [
        hard[:K + 5],
        hard[:K + 8],
        hard[:K + 12],
        rng.sample(hard[:min(MC.nw, 400)], min(MC.nw, K + 6)),
        rng.sample(hard[:min(MC.nw, 1200)], min(MC.nw, K + 7)),
        rng.sample(hard[:min(MC.nw, 3000)], min(MC.nw, K + 7)),
    ]
    per_try = max(4.0, kpart_time / len(seed_sets))
    best_nd = 0; best_S = 0
    for ai, sw in enumerate(seed_sets):
        ok, Sr, nd = RK.refute_kpart(
            MC, cone, K=K, seed_wis=sw,
            max_steps=65, node_cap=120000, time_cap=per_try,
        )
        if ok:
            return {
                "excluded": True,
                "method": "kpart_refuted",
                "attempt": ai,
                "S_len": len(Sr),
                "nodes": int(nd),
                "sec": round(time.time() - t0, 3),
            }
        if int(nd) > best_nd:
            best_nd = int(nd); best_S = len(Sr)

    # 2) Rigorous CG with Farley lower bound (always filter_seeds=True away from I/3!)
    cg = PC.run_cg_rigorous(
        MC, cone,
        seed_proj=True,
        filter_seeds=(not is_I),
        seed_greedy=20,
        stop_lb=K + 0.015,
        seconds=cg_time,
        max_iter=90,
        node_budget=15000,
        multi_col=5,
        return_cols=True,
    )
    lb = float(cg["best_lb"])
    lp = cg["lp_restricted"]
    if lb > K + 1e-6:
        return {
            "excluded": True,
            "method": "cg_farley_lb",
            "best_lb": round(lb, 6),
            "lp_restricted": (None if lp is None else round(float(lp), 6)),
            "iters": int(cg["iters"]),
            "n_cols": int(cg["n_cols"]),
            "complete": bool(cg["complete"]),
            "sec": round(time.time() - t0, 3),
        }

    # 3) Check MILP on harvested columns (to catch any real <= K game immediately!)
    cols = cg.get("cols", [])
    milp_k = None; milp_uncov = None
    if cols:
        kv, chosen = COV.milp_min_cover(cols, MC.nw, time_limit=15.0)
        if kv is not None:
            milp_k = int(kv)
            um = 0
            for cm in chosen:
                um |= cm
            milp_uncov = MC.nw - (um & MC.ALL).bit_count()

    return {
        "excluded": False,
        "method": "unresolved",
        "best_lb": round(lb, 6),
        "lp_restricted": (None if lp is None else round(float(lp), 6)),
        "iters": int(cg["iters"]),
        "n_cols": int(cg["n_cols"]),
        "complete": bool(cg["complete"]),
        "milp_k": milp_k,
        "milp_uncov": milp_uncov,
        "kpart_best_nodes": best_nd,
        "kpart_best_S": best_S,
        "sec": round(time.time() - t0, 3),
    }


def _worker_orbit(args):
    idx, m, K, tup, ext, sz = args
    t0 = time.time()
    V, bs = build_peres33()
    MC = build_mc_complete(V, bs, tup)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    hard = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), MC.rset_masks[w].bit_count(), w))
    i3 = np.eye(3, dtype=complex) / 3.0

    # At G = I_3 / 3
    res_I = refute_at_state_deep(MC, hard, i3, K, seed_base=100 + idx * 31, kpart_time=28.0, cg_time=90.0, is_I=True)

    # Probe extreme non-maximal vertices G in W(MC)
    wst, verts = PC.sample_extreme_W(MC, n_dirs=4, seed=700 + idx)
    nm_rows = []
    max_dI = 0.0
    for vi, Gv in enumerate(verts):
        dI = float(np.linalg.norm(Gv - i3, "fro"))
        max_dI = max(max_dI, dI)
        rv = refute_at_state_deep(MC, hard, Gv, K, seed_base=500 + idx * 31 + vi * 7, kpart_time=24.0, cg_time=65.0, is_I=False)
        rv["dI"] = round(dI, 6)
        rv["eig"] = [round(float(x), 6) for x in np.linalg.eigvalsh(Gv)]
        nm_rows.append(rv)

    nm_all_excl = (wst == "W_empty") or all(r["excluded"] for r in nm_rows)
    alarm = (not res_I["excluded"]) or (not nm_all_excl)
    out = {
        "m": m,
        "target_T": K,
        "tuple": list(tup),
        "extra_from_rem9": list(ext),
        "orbit_size": sz,
        "nw": int(MC.nw),
        "nr": int(MC.nr),
        "nl": int(MC.nl),
        "comp": bool(MC.is_complete),
        "w_status": wst,
        "at_I": res_I,
        "nonmax_probed": len(nm_rows),
        "nonmax_excluded": sum(1 for r in nm_rows if r["excluded"]),
        "nonmax_max_dI": round(max_dI, 6),
        "nonmax_rows": nm_rows,
        "alarm": alarm,
        "sec": round(time.time() - t0, 2),
    }
    print(
        f"  [p7+k m={m} sz={sz:2d} ext={ext}] nw={MC.nw} at_I={res_I['method']}"
        f"(excl={res_I['excluded']}, lb={res_I.get('best_lb')}, nd={res_I.get('nodes')}) "
        f"nm={out['nonmax_excluded']}/{out['nonmax_probed']} max_dI={out['nonmax_max_dI']:.4f} "
        f"alarm={alarm} ({out['sec']}s)",
        flush=True,
    )
    return out


def check_w_span(V, bs, label, tup):
    """Measure numerical max ||G - I/3||_F over W(MC) across 30 real symmetric directions (no 5e-4 floor)."""
    MC = build_mc_complete(V, bs, tup)
    i3 = np.eye(3, dtype=complex) / 3.0
    in_w, _ = E.check_in_W(MC, i3, tol=1e-9)
    rng = np.random.default_rng(99)
    dirs = []
    for i in range(3):
        D = np.zeros((3, 3), dtype=complex); D[i, i] = 1.0
        dirs.append(D); dirs.append(-D)
    for i in range(3):
        for j in range(i + 1, 3):
            D = np.zeros((3, 3), dtype=complex); D[i, j] = D[j, i] = 1.0 / math.sqrt(2.0)
            dirs.append(D); dirs.append(-D)
    for _ in range(18):
        A = rng.normal(size=(3, 3))
        D = (A + A.T) / 2.0
        D -= np.trace(D) * np.eye(3) / 3.0
        dirs.append((D / np.linalg.norm(D, "fro")).astype(complex))
    shared_act = None
    max_dI = 0.0
    n_feas = 0
    for D in dirs:
        r = E.solve_W_active(MC, objective_D=D, init_words=shared_act, max_rounds=35, batch_add=14, tol=1e-9)
        if r["feasible"] is True:
            n_feas += 1
            shared_act = r["active"]
            G = (r["G"] + r["G"].conj().T) / 2.0
            G = G / np.trace(G).real
            dI = float(np.linalg.norm(G - i3, "fro"))
            if dI > max_dI:
                max_dI = dI
    return {
        "label": label,
        "tuple": list(tup),
        "m": len(tup),
        "nr": int(MC.nr),
        "nw": int(MC.nw),
        "at_I_in_W": bool(in_w),
        "n_dirs": len(dirs),
        "n_feas": n_feas,
        "max_dI_fro": round(max_dI, 9),
    }


def write_exact_peres33_7x7_cert():
    """Serialize & exact-verify the all-real 7x7 = 49 game over Q(sqrt(2))."""
    def z2_mul(x, y):
        return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def z2_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def v_dot(u, v):
        s = (0, 0)
        for a, b in zip(u, v):
            s = z2_add(s, z2_mul(a, b))
        return s

    alice_z2 = [
        [[[1, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 0]], [[0, 0], [0, 0], [1, 0]]],
        [[[1, 0], [1, 0], [0, 0]], [[1, 0], [-1, 0], [0, 1]], [[1, 0], [-1, 0], [0, -1]]],
        [[[1, 0], [-1, 0], [0, 0]], [[1, 0], [1, 0], [0, 1]], [[1, 0], [1, 0], [0, -1]]],
        [[[1, 0], [0, 0], [1, 0]], [[1, 0], [0, 1], [-1, 0]], [[1, 0], [0, -1], [-1, 0]]],
        [[[1, 0], [0, 0], [-1, 0]], [[1, 0], [0, 1], [1, 0]], [[1, 0], [0, -1], [1, 0]]],
        [[[0, 0], [1, 0], [1, 0]], [[0, 1], [1, 0], [-1, 0]], [[0, -1], [1, 0], [-1, 0]]],
        [[[0, 0], [1, 0], [-1, 0]], [[0, 1], [1, 0], [1, 0]], [[0, -1], [1, 0], [1, 0]]],
    ]
    alice_weights = [[[1, 1], [1, 1], [1, 1]] for _ in range(7)]

    bob_z2 = [
        [[[1, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 1]], [[0, 0], [0, 1], [-1, 0]]],
        [[[1, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, -1]], [[0, 0], [0, 1], [1, 0]]],
        [[[0, 0], [1, 0], [0, 0]], [[1, 0], [0, 0], [0, 1]], [[0, 1], [0, 0], [-1, 0]]],
        [[[0, 0], [1, 0], [0, 0]], [[1, 0], [0, 0], [0, -1]], [[0, 1], [0, 0], [1, 0]]],
        [[[0, 0], [0, 0], [1, 0]], [[1, 0], [0, 1], [0, 0]], [[0, 1], [-1, 0], [0, 0]]],
        [[[0, 0], [0, 0], [1, 0]], [[1, 0], [0, -1], [0, 0]], [[0, 1], [1, 0], [0, 0]]],
        [
            [[1, 0], [1, 0], [1, 0]],
            [[1, 0], [1, 0], [-1, 0]],
            [[1, 0], [-1, 0], [1, 0]],
            [[1, 0], [-1, 0], [-1, 0]],
        ],
    ]
    bob_unit_weights = [[[1, 1], [1, 1], [1, 1]] for _ in range(6)] + [[[3, 4], [3, 4], [3, 4], [3, 4]]]

    V, bs = build_peres33()
    def match_basis(s_z2):
        vs = [np.array([c[0] + c[1] * S2 for c in v], float) for v in s_z2]
        vs = [u / np.linalg.norm(u) for u in vs]
        rids = []
        for u in vs:
            hit = [i for i in range(len(V)) if abs(abs(np.dot(u, V[i])) - 1.0) < 1e-12]
            assert len(hit) == 1
            rids.append(hit[0])
        rs = tuple(sorted(rids))
        hits = [bi for bi, b in enumerate(bs) if tuple(sorted(b)) == rs]
        assert len(hits) == 1
        return hits[0]

    a_idx = [match_basis(s) for s in alice_z2]
    b_idx = [match_basis(s) for s in bob_z2[:6]]
    assert sorted(a_idx) == [0, 10, 11, 12, 13, 14, 15], f"bad alice idx {a_idx}"
    rem_dropped = sorted(set(range(16)) - set(a_idx) - set(b_idx))

    for label, sets, wts in (("alice", alice_z2, alice_weights), ("bob", bob_z2, bob_unit_weights)):
        for si, (s, ws) in enumerate(zip(sets, wts)):
            for r in range(3):
                for c in range(3):
                    sa = Fraction(0); sb = Fraction(0)
                    for v, (wn, wd) in zip(s, ws):
                        n2 = v_dot(v, v)
                        assert n2[1] == 0 and n2[0] > 0
                        p = z2_mul(v[r], v[c])
                        sa += Fraction(wn * p[0], wd * n2[0])
                        sb += Fraction(wn * p[1], wd * n2[0])
                    assert sa == (1 if r == c else 0) and sb == 0, f"{label}[{si}] ({r},{c})"

    words = list(itertools.product(range(3), repeat=7))
    assert len(words) == 2187
    cov_masks = []
    for s_b in bob_z2:
        orth_b = [[[v_dot(vb, alice_z2[x][a]) == (0, 0) for a in range(3)] for x in range(7)] for vb in s_b]
        bm = 0
        for wi, w in enumerate(words):
            if all(any(ob[x][w[x]] for x in range(7)) for ob in orth_b):
                bm |= 1 << wi
        cov_masks.append(bm)

    full = (1 << 2187) - 1
    union_all = 0
    for bm in cov_masks:
        union_all |= bm
    assert union_all == full, f"uncovered: {2187 - bin(union_all).count('1')}"
    per_setting_covered = [bin(bm).count("1") for bm in cov_masks]
    drop_one_uncov = []
    for y in range(7):
        u = 0
        for z in range(7):
            if z != y:
                u |= cov_masks[z]
        drop_one_uncov.append(2187 - bin(u).count("1"))

    cert = {
        "kind": "peres33_real_7x7_game_zsqrt2_r8",
        "shape": [7, 7],
        "product": 49,
        "field": "Q(sqrt(2))",
        "state": "Phi_3 = (|00> + |11> + |22>) / sqrt(3)",
        "marginal_G": "I_3 / 3",
        "winning_predicate": "accept (a, b | x, y) iff <u_{x,a}, v_{y,b}> != 0",
        "vector_encoding": "each entry is [a, b] representing a + b*sqrt(2) in Z[sqrt(2)]",
        "weight_encoding": "each entry is [num, den] giving positive rational weight w on the normalized projector (v v^T)/||v||^2 so sum_o w_o (v_o v_o^T)/||v_o||^2 = I_3",
        "alice_peres33_basis_indices": a_idx,
        "bob_peres33_basis_indices_first6": b_idx,
        "dropped_peres33_bisector_basis_indices": rem_dropped,
        "alice_z2": alice_z2,
        "alice_unit_weights": alice_weights,
        "bob_z2": bob_z2,
        "bob_unit_weights": bob_unit_weights,
        "alice_outcomes": [len(s) for s in alice_z2],
        "bob_outcomes": [len(s) for s in bob_z2],
        "total_alice_outcomes": sum(len(s) for s in alice_z2),
        "total_bob_outcomes": sum(len(s) for s in bob_z2),
        "n_alice_words": 2187,
        "uncovered_words": 0,
        "bob_per_setting_covered_words": per_setting_covered,
        "bob_drop_one_uncovered_words": drop_one_uncov,
        "classical_max_wins_out_of_49": 48,
        "note": "All-real two-qutrit zero-error game over Q(sqrt(2)) replacing the 3 45-degree Peres-33 bisector ONBs of Cabello's 7x9=63 game with a single 4-outcome regular tetrahedron POVM {(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)} (unit-ray weights 3/4 each). Strictly beats followup/real-analogue-game.json (5x11=55, real) by 6 settings and ties Fourier F7 (7x7=49, complex).",
    }
    cp = R8 / "certs" / "peres33_7x7_real_game_r8.json"
    cp.parent.mkdir(parents=True, exist_ok=True)
    cp.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"WROTE {cp.name}: {cp.stat().st_size:,} B | cov={per_setting_covered} | drop1={drop_one_uncov} | "
          f"a_idx={a_idx} b_idx={b_idx} dropped={rem_dropped}", flush=True)
    return cert


def main():
    t0 = time.time()
    cert = write_exact_peres33_7x7_cert()

    V, bs = build_peres33()
    spans = [
        check_w_span(V, bs, "Peres33_m6_live", [2, 3, 5, 6, 8, 9]),
        check_w_span(V, bs, "Peres33_m7_0235689", [0, 2, 3, 5, 6, 8, 9]),
        check_w_span(V, bs, "Peres33_m7_1235689", [1, 2, 3, 5, 6, 8, 9]),
        check_w_span(V, bs, "Peres33_m7_23568910", [2, 3, 5, 6, 8, 9, 10]),
        check_w_span(V, bs, "Peres33_m7_p7", [0, 10, 11, 12, 13, 14, 15]),
    ]
    print("=== W-span checks ===", flush=True)
    for sp in spans:
        print(f"  {sp['label']:22s} m={sp['m']} nw={sp['nw']:4d} max_dI={sp['max_dI_fro']:.9f} (feas={sp['n_feas']}/{sp['n_dirs']})", flush=True)

    orbits = [
        (0, 10, 4, [0, 2, 5, 8, 10, 11, 12, 13, 14, 15], [2, 5, 8], 8),
        (1, 11, 4, [0, 1, 2, 5, 8, 10, 11, 12, 13, 14, 15], [1, 2, 5, 8], 24),
        (2, 11, 4, [0, 2, 3, 5, 6, 10, 11, 12, 13, 14, 15], [2, 3, 5, 6], 3),
        (3, 11, 4, [0, 2, 3, 5, 8, 10, 11, 12, 13, 14, 15], [2, 3, 5, 8], 12),
    ]
    print(f"=== Resolving {len(orbits)} Peres-33 p7+k (m=10,11) orbits on 4 cores (comp=True) ===", flush=True)
    with Pool(4) as pool:
        rows = list(pool.map(_worker_orbit, orbits))

    out = {
        "peres33_7x7_cert_file": "certs/peres33_7x7_real_game_r8.json",
        "peres33_7x7_bob_covered": cert["bob_per_setting_covered_words"],
        "peres33_7x7_drop1_uncov": cert["bob_drop_one_uncovered_words"],
        "peres33_live_w_spans": spans,
        "resolved_orbits": rows,
        "n_orbits": len(rows),
        "n_configs": sum(r["orbit_size"] for r in rows),
        "n_excluded_all": sum(1 for r in rows if not r["alarm"]),
        "n_alarms": sum(1 for r in rows if r["alarm"]),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    op = R8 / "results" / "peres33_4_ext_resolved_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"DONE: {out['n_excluded_all']}/{out['n_orbits']} orbits excluded, alarms={out['n_alarms']} ({out['elapsed_sec']}s) -> {op.name}", flush=True)


if __name__ == "__main__":
    main()
