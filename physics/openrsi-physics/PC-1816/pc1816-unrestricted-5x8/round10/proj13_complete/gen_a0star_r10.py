#!/usr/bin/env python3
"""Generate Cabello 5x9 positive controls and COMPLETE 10/10 unconditional
5x8 A_0-star exact proofs (Theorem R10-T1) for PC-1816 Round 10.

Outputs inside round10/proj13_complete/:
  - results/control_cabello_r10.json
  - certs/r10_a0star_mlp_XX_<R>v<E>e.json  (newly harvested exact zero-float M_lp cores)
  - proofs/a0star_9pure.bundle.json.gz     (9 pure-RUP LRAT proofs)
  - proofs/a0star_332_uncond.bundle.json.gz (exact LRAT + verified lazy core embeddings)
  - results/a0star_r10.json
"""
import gzip
import itertools
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CERTS = HERE / "certs"
PROOFS = HERE / "proofs"
RESULTS = HERE / "results"
DRUP2LRAT = Path("/tmp/drup2lrat_r10")

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "round9" / "proj13_skel"))
sys.path.insert(0, str(ROOT / "round4" / "proj13"))

import enc_r10 as E10
import run_control_and_funnel_r9 as CF
import certify_core as CC
import verify_proj13_certs as V4


def load_74_frozen_pure_cores():
    """Load all 74 collapse-safe frozen pure-orthogonality cores (65 R4 + 3 R5 + 6 R9)."""
    all80 = CF.load_80_frozen_cores()
    cores = []
    for c in all80:
        if c["strict_distinct"]:
            continue
        rel = (
            f"round4/proj13/certs/{c['name']}"
            if c["round"] == "r4"
            else f"round5/proj13/certs/{c['name']}"
        )
        cores.append({
            "core_id": rel,
            "name": c["name"],
            "method": c["method"],
            "R": c["R"],
            "E": c["E"],
            "edges": [tuple(e) for e in c["edges"]],
            "adj": c["adj"],
        })
    for fp in sorted((ROOT / "round9" / "proj13_skel" / "certs").glob("r9_*.json")):
        obj = json.loads(fp.read_text(encoding="utf-8"))
        Rc = int(obj["R"])
        edges = [tuple(sorted((int(a), int(b)))) for a, b in obj["edges"]]
        adj = [set() for _ in range(Rc)]
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        cores.append({
            "core_id": f"round9/proj13_skel/certs/{fp.name}",
            "name": fp.name,
            "method": obj["method"],
            "R": Rc,
            "E": len(edges),
            "edges": edges,
            "adj": adj,
        })
    assert len(cores) == 74, f"Expected 74 pure-orth cores, got {len(cores)}"
    return cores


def compile_drup_to_lrat(nv, cls, extra_cls=None):
    """Solve `cls + (extra_cls or [])` with CaDiCaL pure-RUP DRUP proof and compile via drup2lrat.
    Returns (lrat_text, conflicts, used_orig_ids_set)."""
    from pysat.solvers import Solver
    all_cls = list(cls) + (list(extra_cls) if extra_cls else [])
    with Solver(name="cadical195", bootstrap_with=all_cls, with_proof=True) as slv:
        for opt in ("elim", "decompose", "vivify", "probe", "ternary", "transred",
                    "subsume", "compact", "inprocessing"):
            try:
                slv.configure({opt: 0})
            except Exception:
                pass
        sat = slv.solve()
        assert sat is False, f"Expected UNSAT, got {sat}!"
        proof_lines = slv.get_proof()
        conflicts = int(slv.accum_stats().get("conflicts", 0))
    with tempfile.TemporaryDirectory(prefix="r10_lrat_") as td:
        cnf_p = Path(td) / "in.cnf"
        drup_p = Path(td) / "in.drup"
        lrat_p = Path(td) / "out.lrat"
        used_p = Path(td) / "used.txt"
        with cnf_p.open("w", encoding="utf-8") as fh:
            fh.write(f"p cnf {nv} {len(all_cls)}\n")
            for c in all_cls:
                fh.write(" ".join(str(x) for x in c) + " 0\n")
        with drup_p.open("w", encoding="utf-8") as fh:
            for ln in proof_lines:
                fh.write(ln if ln.endswith("\n") else ln + "\n")
        subprocess.run(
            [str(DRUP2LRAT), str(cnf_p), str(drup_p), str(lrat_p), str(used_p)],
            capture_output=True, text=True, check=True,
        )
        lrat_text = lrat_p.read_text(encoding="utf-8")
        used_orig = {int(tok) for tok in used_p.read_text(encoding="utf-8").split() if tok.strip()}
    return lrat_text, conflicts, used_orig


def check_assignment_satisfies_cnf(cls, val_map):
    """Verify full Boolean assignment val_map (1..nv -> bool) satisfies every clause."""
    for idx, c in enumerate(cls):
        if not any((val_map[abs(lit)] if lit > 0 else not val_map[abs(lit)]) for lit in c):
            return False, idx, c
    return True, -1, None


def verify_cabello_controls():
    """Positive control: verify Cabello 5x9=45 (R=33) satisfies 100% of clauses of
    BOTH build_a0star_cnf(9, (3,3,3), add_symbreak=True) AND
    build_ematrix_cnf(5, 9, 0, E_cab, add_symbreak=True) via explicit group elements!"""
    from pysat.solvers import Solver

    cab = CF.build_cabello_5x9_exact()
    A_tris = cab["A_tris"]
    B_tris = cab["B_tris"]
    edges_cab = {tuple(sorted(e)) for e in cab["edges"]}

    # Reorder so A_0 is the star basis
    star_x = [x for x in range(5) if all(len(set(A_tris[x]) & set(B_tris[y])) == 1 for y in range(9))][0]
    A_ord = [list(A_tris[star_x])] + [list(A_tris[x]) for x in range(5) if x != star_x]
    groups = [[], [], []]
    for y in range(9):
        sh = list(set(A_ord[0]) & set(B_tris[y]))[0]
        p = A_ord[0].index(sh)
        groups[p].append([sh] + [r for r in B_tris[y] if r != sh])
    assert [len(g) for g in groups] == [3, 3, 3]
    B_ord = groups[0] + groups[1] + groups[2]

    def is_orth(r1, r2):
        return (min(r1, r2), max(r1, r2)) in edges_cab

    # 1) A_0-star positive control: find global lex-min of Cabello Z under Aut(S) by greedy descent!
    # An assignment Z_table[(x,a,y,b)] for x=1..4, a=0..2, y=0..8, b=0..2
    A_cur = [list(t) for t in A_ord]
    B_cur = [list(t) for t in B_ord]

    def a0star_zvec(Ab, Bb):
        return tuple(
            1 if is_orth(Ab[x][a], Bb[y][b]) else 0
            for y in range(9) for b in range(3) for x in range(1, 5) for a in range(3)
        )

    # Coordinate descent over Aut(S) generators until fixed point (local min is already lex-min
    # on EVERY generator of Aut(S)!)
    # Wait: to guarantee lex-min on ALL generators simultaneously, run hill-climbing over ALL
    # subgroup moves; since Aut(S) is finite, any strict descent terminates at a point satisfying
    # u <=_lex g(u) for ALL generators g!
    improved = True
    while improved:
        improved = False
        cur_v = a0star_zvec(A_cur, B_cur)
        # Try Alice basis swaps (1..4)
        for x0 in range(1, 4):
            A2 = [list(t) for t in A_cur]
            A2[x0], A2[x0 + 1] = A2[x0 + 1], A2[x0]
            if a0star_zvec(A2, B_cur) < cur_v:
                A_cur = A2; improved = True; break
        if improved: continue
        # Try Alice outcome swaps
        for x0 in range(1, 5):
            for a0 in (0, 1):
                A2 = [list(t) for t in A_cur]
                A2[x0][a0], A2[x0][a0 + 1] = A2[x0][a0 + 1], A2[x0][a0]
                if a0star_zvec(A2, B_cur) < cur_v:
                    A_cur = A2; improved = True; break
            if improved: break
        if improved: continue
        # Try Bob within-group swaps
        for y0 in (0, 1, 3, 4, 6, 7):
            B2 = [list(t) for t in B_cur]
            B2[y0], B2[y0 + 1] = B2[y0 + 1], B2[y0]
            if a0star_zvec(A_cur, B2) < cur_v:
                B_cur = B2; improved = True; break
        if improved: continue
        # Try Bob group swaps (0..2 <-> 3..5) and (3..5 <-> 6..8)
        for off in (0, 3):
            A2 = [list(t) for t in A_cur]
            p0 = off // 3
            A2[0][p0], A2[0][p0 + 1] = A2[0][p0 + 1], A2[0][p0]
            B2 = list(B_cur)
            B2[off:off + 3], B2[off + 3:off + 6] = B2[off + 3:off + 6], B2[off:off + 3]
            if a0star_zvec(A2, B2) < cur_v:
                A_cur, B_cur = A2, B2; improved = True; break
        if improved: continue
        # Try Bob private-slot swaps b=1 <-> b=2
        for y0 in range(9):
            B2 = [list(t) for t in B_cur]
            B2[y0][1], B2[y0][2] = B2[y0][2], B2[y0][1]
            if a0star_zvec(A_cur, B2) < cur_v:
                B_cur = B2; improved = True; break

    # Verify via SAT with ALL Z and AA0 literals forced as unit assumptions!
    enc_a0 = E10.build_a0star_cnf(9, (3, 3, 3), allow_a0_shared=True, add_symbreak=True)
    assump_a0 = []
    for x in range(1, 5):
        for a in range(3):
            for p in range(3):
                v = enc_a0["AA0"][(x, a, p)]
                assump_a0.append(v if is_orth(A_cur[x][a], A_cur[0][p]) else -v)
            for y in range(9):
                for b in range(3):
                    v = enc_a0["Z"][(x, a, y, b)]
                    assump_a0.append(v if is_orth(A_cur[x][a], B_cur[y][b]) else -v)
    with Solver(name="cadical195", bootstrap_with=enc_a0["cls"]) as slv:
        ok_a0 = slv.solve(assumptions=assump_a0)
        assert ok_a0 is True, "Cabello 5x9 FAILED A_0-star positive control!"
    print(f"[CONTROL PASS] Cabello 5x9 (3,3,3) satisfies 100% of build_a0star_cnf ({len(enc_a0['cls'])} clauses, {len(assump_a0)} forced Z/AA0 lits)!")

    # 2) E-matrix positive control on E_cab = [[1]*9, [0]*9, [0]*9, [0]*9, [0]*9]
    E_cab = [[1] * 9] + [[0] * 9 for _ in range(4)]
    A_em = [list(t) for t in A_ord]
    B_em = [list(t) for t in B_ord]

    def em_vec(Ab, Bb):
        # Match enc_r10.build_ematrix_cnf order_keys: S_flat, AA, Z
        s_v = []
        for y in range(9):
            sh = Bb[y][0]
            for a in range(3):
                s_v.append(1 if Ab[0][a] == sh else 0)
        aa_v = [
            1 if is_orth(Ab[x1][a1], Ab[x2][a2]) else 0
            for x1 in range(5) for x2 in range(x1 + 1, 5) for a1 in range(3) for a2 in range(3)
        ]
        z_v = [
            1 if is_orth(Ab[x][a], Bb[y][b]) else 0
            for y in range(9) for x in range(5) for a in range(3) for b in range(3)
        ]
        return tuple(s_v + aa_v + z_v)

    improved = True
    while improved:
        improved = False
        cur_v = em_vec(A_em, B_em)
        # S_3 on each Alice basis
        for x0 in range(5):
            for a0 in (0, 1):
                A2 = [list(t) for t in A_em]
                A2[x0][a0], A2[x0][a0 + 1] = A2[x0][a0 + 1], A2[x0][a0]
                if em_vec(A2, B_em) < cur_v:
                    A_em = A2; improved = True; break
            if improved: break
        if improved: continue
        # Private Bob-slot swap b=1 <-> b=2
        for y0 in range(9):
            B2 = [list(t) for t in B_em]
            B2[y0][1], B2[y0][2] = B2[y0][2], B2[y0][1]
            if em_vec(A_em, B2) < cur_v:
                B_em = B2; improved = True; break
        if improved: continue
        # Row swaps among identical rows 1..4
        for x1 in range(1, 5):
            for x2 in range(x1 + 1, 5):
                A2 = [list(t) for t in A_em]
                A2[x1], A2[x2] = A2[x2], A2[x1]
                if em_vec(A2, B_em) < cur_v:
                    A_em = A2; improved = True; break
            if improved: break
        if improved: continue
        # Column swaps among all 9 identical columns
        for y1 in range(9):
            for y2 in range(y1 + 1, 9):
                B2 = [list(t) for t in B_em]
                B2[y1], B2[y2] = B2[y2], B2[y1]
                if em_vec(A_em, B2) < cur_v:
                    B_em = B2; improved = True; break
            if improved: break

    enc_em = E10.build_ematrix_cnf(5, 9, 0, E_cab, add_symbreak=True, lex_limit=80)
    assump_em = []
    for x in range(5):
        for a in range(3):
            for y in range(9):
                for b in range(3):
                    v = enc_em["Z"][(x, a, y, b)]
                    assump_em.append(v if is_orth(A_em[x][a], B_em[y][b]) else -v)
    for y in range(9):
        for a in range(3):
            for b in range(3):
                v = enc_em["S"][(0, a, y, b)]
                assump_em.append(v if (b == 0 and A_em[0][a] == B_em[y][0]) else -v)
    for x1 in range(5):
        for x2 in range(x1 + 1, 5):
            for a1 in range(3):
                for a2 in range(3):
                    v = enc_em["AA"][(x1, a1, x2, a2)]
                    assump_em.append(v if is_orth(A_em[x1][a1], A_em[x2][a2]) else -v)
    with Solver(name="cadical195", bootstrap_with=enc_em["cls"]) as slv:
        ok_em = slv.solve(assumptions=assump_em)
        assert ok_em is True, "Cabello 5x9 FAILED E-matrix positive control!"
    print(f"[CONTROL PASS] Cabello 5x9 satisfies 100% of build_ematrix_cnf ({len(enc_em['cls'])} clauses, {len(assump_em)} forced S/AA/Z lits)!")

    ctrl = {
        "cabello_R": cab["R"],
        "cabello_E": cab["E"],
        "a0star_control": {
            "n_bob": 9,
            "part": [3, 3, 3],
            "n_vars": enc_a0["nv"],
            "n_clauses": len(enc_a0["cls"]),
            "A_ord": A_cur,
            "B_ord": B_cur,
            "sat_with_all_Z_AA0_forced": True,
        },
        "ematrix_control": {
            "m": 5, "n": 9, "d": 0,
            "E_mat": E_cab,
            "n_vars": enc_em["nv"],
            "n_clauses": len(enc_em["cls"]),
            "A_ord": A_em,
            "B_ord": B_em,
            "sat_with_all_S_AA_Z_forced": True,
        },
    }
    (RESULTS / "control_cabello_r10.json").write_text(json.dumps(ctrl, indent=2) + "\n", encoding="utf-8")
    return cab


def generate_a0star_9pure():
    """Compile pure-RUP LRAT proofs for all 9/10 pure-combinatorial unconditional 5x8 A_0-star partitions."""
    t0 = time.time()
    parts = [p for p in E10.a0star_partitions(8) if p != (3, 3, 2)]
    assert len(parts) == 9
    proofs_out = []
    for part in parts:
        tp = time.time()
        enc = E10.build_a0star_cnf(8, part, allow_a0_shared=True, add_symbreak=True)
        lrat_text, conflicts, _ = compile_drup_to_lrat(enc["nv"], enc["cls"])
        lrat_lines = [ln for ln in lrat_text.splitlines() if ln.strip()]
        proofs_out.append({
            "part": list(part),
            "allow_a0_shared": True,
            "add_symbreak": True,
            "n_vars": enc["nv"],
            "n_clauses": len(enc["cls"]),
            "conflicts": conflicts,
            "lrat_steps": len(lrat_lines),
            "lrat_text": lrat_text,
        })
        print(f"  [9pure] {part}: UNSAT conf={conflicts:6d} lrat_steps={len(lrat_lines):6d} dt={time.time()-tp:.2f}s")
    bundle = {
        "schema": "pc1816_r10_a0star_9pure_v1",
        "n_bob": 8,
        "proofs": proofs_out,
    }
    out_p = PROOFS / "a0star_9pure.bundle.json.gz"
    with gzip.open(out_p, "wt", encoding="utf-8", compresslevel=9) as fh:
        json.dump(bundle, fh, separators=(",", ":"))
    print(f"Wrote {out_p.name}: {out_p.stat().st_size:,} B in {time.time()-t0:.2f}s")
    return proofs_out


def generate_a0star_332_uncond(frozen_cores, cab):
    """Run CEGAR on 5x8 (3,3,2) UNCONDITIONAL GENERAL n, harvest exact zero-float M_lp cores,
    trim to actively-used lazy core lemmas, and emit self-contained LRAT bundle."""
    from pysat.solvers import Solver

    t0 = time.time()
    part = (3, 3, 2)
    enc = E10.build_a0star_cnf(8, part, allow_a0_shared=True, add_symbreak=True)
    Z = enc["Z"]
    AA0 = enc["AA0"]
    p_of_y = enc["p_of_y"]
    nv = enc["nv"]
    base_cls = enc["cls"]

    # 31-slot orthogonality graph: 0..2 = A0, 3..14 = A1..4, 15..30 = B0..7[1,2]
    R = 31
    base_edges = set()
    for x in range(5):
        for i in range(3):
            for j in range(i + 1, 3):
                base_edges.add((3 * x + i, 3 * x + j))
    for y in range(8):
        rs = [p_of_y[y], 15 + 2 * y, 15 + 2 * y + 1]
        for i in range(3):
            for j in range(i + 1, 3):
                base_edges.add((min(rs[i], rs[j]), max(rs[i], rs[j])))

    # Cabello adj for negative check on every harvested core
    cab_R = cab["R"]
    cab_adj = [set() for _ in range(cab_R)]
    for u, v in cab["edges"]:
        cab_adj[u].add(v)
        cab_adj[v].add(u)

    s4 = list(itertools.permutations(range(1, 5)))
    dyn_cores = []
    # Track every added lazy clause along with its exact provenance (core_id, phi: list[int])!
    lazy_records = []
    seen_clauses = set()

    def apply_sym_slot(slot, pm, sw01):
        """Apply symmetry (pm in S_4 on A1..4, sw01 swapping group 0 <-> group 1) to slot in 0..30."""
        if slot < 3:
            if sw01 and slot in (0, 1):
                return 1 - slot
            return slot
        if slot < 15:
            x = slot // 3  # 1..4
            a = slot % 3
            return 3 * pm[x - 1] + a
        idx = slot - 15
        y = idx // 2
        b = (idx % 2) + 1
        if sw01:
            if y < 3:
                y = y + 3
            elif y < 6:
                y = y - 3
        return 15 + 2 * y + (b - 1)

    def slot_pair_to_lit(u, v):
        """Return True if (u,v) in base_edges, else SAT var ID (Z or AA0) certifying u perp v."""
        a, b = (u, v) if u < v else (v, u)
        if (a, b) in base_edges:
            return True
        if a < 3 and 3 <= b < 15:
            return AA0[(b // 3, b % 3, a)]
        if 3 <= a < 15 and 15 <= b < 31:
            y = (b - 15) // 2
            slot_b = ((b - 15) % 2) + 1
            return Z[(a // 3, a % 3, y, slot_b)]
        raise RuntimeError(f"Unexpected edge ({a}, {b}) in A_0-star slot graph!")

    mods = 0
    b_co = 0
    b_lp = 0
    with Solver(name="cadical195", bootstrap_with=base_cls) as slv:
        while True:
            res = slv.solve()
            if res is False:
                break
            mods += 1
            mset = {v for v in slv.get_model() if v > 0}
            edges = set(base_edges)
            z_edge_set = set()
            for x in range(1, 5):
                for a in range(3):
                    for p in range(3):
                        if AA0[(x, a, p)] in mset:
                            e = (p, 3 * x + a)
                            edges.add(e)
                            z_edge_set.add(e)
                    for y in range(8):
                        for b in (1, 2):
                            if Z[(x, a, y, b)] in mset:
                                e = (3 * x + a, 15 + 2 * y + (b - 1))
                                edges.add(e)
                                z_edge_set.add(e)
            adj = [set() for _ in range(R)]
            for u, v in edges:
                adj[u].add(v)
                adj[v].add(u)

            hit_core = None
            hit_emb = None
            for co in dyn_cores + frozen_cores:
                emb = CF.find_core_embedding(co, R, adj, max_nodes=4000)
                if emb is not None:
                    hit_core = co
                    hit_emb = [int(emb[i]) for i in range(co["R"])]
                    b_co += 1
                    break

            if hit_core is None:
                all_e = sorted(edges)
                vs, Rn, el, adj_n, tris_n, nte_n = CC.normalize_graph(all_e)
                clp = CC.try_tier2_M_lp(vs, Rn, el, adj_n, tris_n, nte_n)
                assert clp is not None, f"Unexpected M_lp survivor at mod={mods}!"
                # Minimize dropping non-base edges first, then base edges
                cur = list(all_e)
                for ed in sorted(z_edge_set):
                    tr = [e for e in cur if e != ed]
                    v2, R2, e2, a2, t2, n2 = CC.normalize_graph(tr)
                    c2 = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                    if c2 is not None:
                        cur = tr
                        clp = c2
                for ed in sorted(base_edges):
                    if ed not in cur:
                        continue
                    tr = [e for e in cur if e != ed]
                    v2, R2, e2, a2, t2, n2 = CC.normalize_graph(tr)
                    c2 = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                    if c2 is not None:
                        cur = tr
                        clp = c2
                # Extract normalized graph and exact embedding into 0..30!
                v2, R2, e2, a2, t2, n2 = CC.normalize_graph(cur)
                clp = CC.try_tier2_M_lp(v2, R2, e2, a2, t2, n2)
                assert clp is not None
                # Verify zero-float cert immediately using Round 4 exact verifier!
                V4.verify_cert(clp)
                # Verify 0 embeddings in Cabello 5x9!
                co_tmp = {"R": R2, "E": len(e2), "edges": e2, "adj": a2}
                assert CF.find_core_embedding(co_tmp, cab_R, cab_adj, max_nodes=10000) is None, "Harvested core embedded in Cabello!"

                c_idx = len(dyn_cores) + 1
                fname = f"r10_a0star_mlp_{c_idx:02d}_{R2}v{len(e2)}e.json"
                clp["name"] = fname
                clp["source"] = "round10/proj13_complete/gen_a0star_r10.py (5x8 A_0-star (3,3,2) unconditional)"
                (CERTS / fname).write_text(json.dumps(clp, separators=(",", ":")) + "\n", encoding="utf-8")
                hit_core = {
                    "core_id": f"round10/proj13_complete/certs/{fname}",
                    "name": fname,
                    "method": clp["method"],
                    "R": R2,
                    "E": len(e2),
                    "edges": [tuple(e) for e in e2],
                    "adj": a2,
                }
                dyn_cores.append(hit_core)
                # v2[i] is the original vertex in 0..30 corresponding to normalized vertex i!
                hit_emb = [int(v2[i]) for i in range(R2)]
                b_lp += 1
                print(f"  [332] mod={mods:3d} harvested {fname} (cabello_emb=0) dt={time.time()-t0:.2f}s")

            # Add S_4 x {id, swap_g0_g1} orbit of this exact core embedding!
            for sw01 in (False, True):
                for pm in s4:
                    phi = [apply_sym_slot(s, pm, sw01) for s in hit_emb]
                    lits = set()
                    for u, v in hit_core["edges"]:
                        lv = slot_pair_to_lit(phi[u], phi[v])
                        if lv is not True:
                            lits.add(-lv)
                    cl = tuple(sorted(lits))
                    if cl not in seen_clauses:
                        seen_clauses.add(cl)
                        lazy_records.append({
                            "core_id": hit_core["core_id"],
                            "phi": phi,
                            "clause": list(cl),
                        })
                        slv.add_clause(list(cl))

    print(f"  [332] CEGAR UNSAT in {time.time()-t0:.2f}s: mods={mods} (cached={b_co}, harvested={b_lp}), raw_lazy={len(lazy_records)}")

    # Compile DRUP -> LRAT with all lazy_records, then trim to ONLY actively referenced lazy lemmas!
    t_lrat = time.time()
    n_base = len(base_cls)
    extra_cls = [rec["clause"] for rec in lazy_records]
    _, conf1, used_orig = compile_drup_to_lrat(nv, base_cls, extra_cls)
    used_lazy_idxs = sorted(cid - n_base - 1 for cid in used_orig if cid > n_base)
    trimmed_lazy = [lazy_records[i] for i in used_lazy_idxs]
    print(f"  [332] Pass 1 LRAT: conf={conf1}, used {len(trimmed_lazy)} / {len(lazy_records)} lazy lemmas")

    # Pass 2: re-compile with ONLY trimmed_lazy so stored IDs are contiguous n_base+1 .. n_base+K_used!
    # Also delete any harvested cert file that wasn't actually used in trimmed_lazy!
    used_core_ids = {rec["core_id"] for rec in trimmed_lazy}
    for co in list(dyn_cores):
        if co["core_id"] not in used_core_ids:
            fp = ROOT / co["core_id"]
            if fp.exists():
                fp.unlink()
                print(f"  [332] pruned unused harvested core {co['name']}")
    kept_dyn = [co for co in dyn_cores if co["core_id"] in used_core_ids]

    lrat_text, conf2, used_orig2 = compile_drup_to_lrat(nv, base_cls, [r["clause"] for r in trimmed_lazy])
    lrat_lines = [ln for ln in lrat_text.splitlines() if ln.strip()]
    bundle = {
        "schema": "pc1816_r10_a0star_332_uncond_v1",
        "n_bob": 8,
        "part": [3, 3, 2],
        "allow_a0_shared": True,
        "add_symbreak": True,
        "n_vars": nv,
        "n_base_clauses": n_base,
        "n_lazy_lemmas": len(trimmed_lazy),
        "conflicts": conf2,
        "lrat_steps": len(lrat_lines),
        "cores_referenced": sorted(used_core_ids),
        "lazy_lemmas": [{"core_id": r["core_id"], "phi": r["phi"]} for r in trimmed_lazy],
        "lrat_text": lrat_text,
    }
    out_p = PROOFS / "a0star_332_uncond.bundle.json.gz"
    with gzip.open(out_p, "wt", encoding="utf-8", compresslevel=9) as fh:
        json.dump(bundle, fh, separators=(",", ":"))
    print(f"  [332] Pass 2 LRAT: conf={conf2}, steps={len(lrat_lines)}, kept_dyn={len(kept_dyn)}, size={out_p.stat().st_size:,} B ({time.time()-t_lrat:.2f}s)")
    return {
        "cegar_models": mods,
        "cached_hits": b_co,
        "harvested_total": b_lp,
        "harvested_kept": len(kept_dyn),
        "kept_core_ids": sorted(used_core_ids),
        "lazy_lemmas_raw": len(lazy_records),
        "lazy_lemmas_used": len(trimmed_lazy),
        "lrat_conflicts": conf2,
        "lrat_steps": len(lrat_lines),
        "bundle_bytes": out_p.stat().st_size,
    }


def main():
    CERTS.mkdir(parents=True, exist_ok=True)
    PROOFS.mkdir(parents=True, exist_ok=True)
    RESULTS.mkdir(parents=True, exist_ok=True)
    assert DRUP2LRAT.exists(), f"Missing {DRUP2LRAT}"

    t0 = time.time()
    print("=== Step 1: Cabello 5x9 Positive Controls (A_0-star + E-matrix) ===")
    cab = verify_cabello_controls()

    print("\n=== Step 2: 9/10 Unconditional Pure-RUP 5x8 A_0-Star Proofs ===")
    p9 = generate_a0star_9pure()

    print("\n=== Step 3: 10th Partition (3,3,2) Unconditional General-n Proof ===")
    frozen = load_74_frozen_pure_cores()
    s332 = generate_a0star_332_uncond(frozen, cab)

    summary = {
        "theorem": "R10-T1: Complete 10/10 unconditional impossibility of 5x8 A_0-star projective games at |Phi_3>",
        "partitions_total": 10,
        "partitions_closed_exact": 10,
        "pure_combinatorial_partitions": [p["part"] for p in p9],
        "pure_combinatorial_stats": [
            {"part": p["part"], "conflicts": p["conflicts"], "lrat_steps": p["lrat_steps"]}
            for p in p9
        ],
        "partition_332_uncond": s332,
        "elapsed_s": round(time.time() - t0, 2),
    }
    (RESULTS / "a0star_r10.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE Theorem R10-T1 (10/10 = 100% UNCONDITIONAL 5x8 A_0-star!) in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
