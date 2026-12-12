#!/usr/bin/env python3
"""Offline generator for PC-1816 Round 9 (proj13_skel) Theorem T3 exact streaming LRAT proofs:
  Proves (combined with frozen Round 5+6 unconditional R <= 17 UNSAT):
    1. k = 6, R = 18 (unique skeleton: 6 pairwise disjoint ONBs) -> UNSAT (k6_R18_skel0.lrat.gz)
    2. k = 7, R in {18, 19, 20, 21} (ALL 12 canonical C4-free skeletons, exhaustively verified)
       -> UNSAT (k7_R18_skel0..6.lrat.gz, k7_R19_skel0..2.lrat.gz, k7_R20_skel0.lrat.gz, k7_R21_skel0.lrat.gz)

  Exact consequences [exact]:
    - Every 3D Kochen-Specker set in C^3 (and hence every projective two-qutrit PT game at |Phi_3>)
      requires at least k >= 8 pairwise distinct orthonormal bases!
    - Corollary (6x7): No projective 6x7 PT game at |Phi_3> can have d = |A_bases cap B*_bases| = 6
      (d <= 5 unconditionally).

Uses cadical195 with inprocessing disabled (100% pure RUP) and /tmp/drup2lrat_r9 (compiled from
read-only round6/proj13/drup2lrat.c) to emit compact backward-trimmed streaming .lrat.gz files.
Zero lazy lemmas required — every base CNF clause is 100% deterministically rebuilt by
verify_proj13_skel_r9.py in stock Python 3.9 stdlib!
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import gzip
import itertools
import json
import subprocess
import tempfile
import time
from pathlib import Path

from pysat.solvers import Solver

HERE = Path(__file__).resolve().parent
PROOFS = HERE / "proofs"
RESULTS = HERE / "results"
PROOFS.mkdir(parents=True, exist_ok=True)
RESULTS.mkdir(parents=True, exist_ok=True)
DRUP2LRAT = Path("/tmp/drup2lrat_r9")


# ==============================================================================
# Pure-stdlib deterministic skeleton enumerator & exact isomorphism checker
# (Identical algorithm will be replayed inside verify_proj13_skel_r9.py!)
# ==============================================================================

def find_hypergraph_iso(tris1, R1, tris2, R2):
    """Pure-stdlib exact isomorphism finder between two linear 3-uniform hypergraphs.
    Returns vertex map list p (p[u] in 0..R2-1) mapping tris1 -> tris2, or None."""
    if R1 != R2 or len(tris1) != len(tris2):
        return None
    R = R1
    tset2 = {tuple(sorted(t)) for t in tris2}
    # Degree & neighbor-degree signature
    def sigs(tris):
        tdeg = [0] * R
        adj = [set() for _ in range(R)]
        for a, b, c in tris:
            tdeg[a] += 1; tdeg[b] += 1; tdeg[c] += 1
            adj[a].update((b, c)); adj[b].update((a, c)); adj[c].update((a, b))
        s = []
        for u in range(R):
            ns = tuple(sorted(tdeg[v] for v in adj[u]))
            s.append((tdeg[u], ns))
        return tdeg, adj, s

    td1, adj1, s1 = sigs(tris1)
    td2, adj2, s2 = sigs(tris2)
    if sorted(s1) != sorted(s2):
        return None
    # Group vertices by signature
    cands = [[v for v in range(R) if s2[v] == s1[u]] for u in range(R)]
    # Order vertices: highest tri-deg first, then smallest candidate set
    order = sorted(range(R), key=lambda u: (-td1[u], len(cands[u]), u))
    # Map non-isolated vertices (td > 1) and their triangle neighbors first; isolated tris match trivially!
    # Actually backtracking on ordered vertices with triangle-incident pruning is instant for R <= 21!
    inc_tris1 = [[] for _ in range(R)]
    for t in tris1:
        for u in t:
            inc_tris1[u].append(t)
    # Build pos_in_order
    pos = {u: i for i, u in enumerate(order)}
    # Precompute for each step i: triangles whose max pos is i, and earlier adj neighbors
    finish_tris = [[] for _ in range(R)]
    for t in tris1:
        finish_tris[max(pos[u] for u in t)].append(t)
    prev_adj = [[] for _ in range(R)]
    for i, u in enumerate(order):
        prev_adj[i] = [v for v in adj1[u] if pos[v] < i]

    # Split isolated triangles (all 3 vertices td==1) to avoid factorial blowup!
    iso1 = [t for t in tris1 if all(td1[u] == 1 for u in t)]
    iso2 = [t for t in tris2 if all(td2[u] == 1 for u in t)]
    if len(iso1) != len(iso2):
        return None
    non_iso_u = [u for u in order if not any(u in t for t in iso1)]
    non_iso_v_set = {v for v in range(R) if not any(v in t for t in iso2)}
    # Re-index backtracking ONLY over non_iso_u!
    n_ni = len(non_iso_u)
    pos_ni = {u: i for i, u in enumerate(non_iso_u)}
    ni_tris1 = [t for t in tris1 if not all(td1[u] == 1 for u in t)]
    fin_ni = [[] for _ in range(n_ni)]
    for t in ni_tris1:
        fin_ni[max(pos_ni[u] for u in t)].append(t)
    pa_ni = [[v for v in adj1[u] if v in pos_ni and pos_ni[v] < i] for i, u in enumerate(non_iso_u)]
    cands_ni = [[v for v in cands[u] if v in non_iso_v_set] for u in non_iso_u]

    p = [-1] * R
    used = [False] * R

    def bt(i):
        if i == n_ni:
            return True
        u = non_iso_u[i]
        for v in cands_ni[i]:
            if used[v]:
                continue
            # Check adjacency to already mapped neighbors
            ok = True
            for u0 in pa_ni[i]:
                if p[u0] not in adj2[v]:
                    ok = False; break
            if not ok:
                continue
            p[u] = v
            # Check completed triangles
            for a, b, c in fin_ni[i]:
                if tuple(sorted((p[a], p[b], p[c]))) not in tset2:
                    ok = False; break
            if not ok:
                p[u] = -1
                continue
            used[v] = True
            if bt(i + 1):
                return True
            used[v] = False
            p[u] = -1
        return False

    if not bt(0):
        return None
    # Map isolated triangles 1-to-1
    for t1, t2 in zip(iso1, iso2):
        for a, b in zip(t1, t2):
            p[a] = b
    assert sorted(p) == list(range(R))
    assert {tuple(sorted((p[a], p[b], p[c]))) for a, b, c in tris1} == tset2
    return p


def enum_canonical_k7_R18_21():
    """Exact pure-stdlib exhaustive enumeration of ALL C4-free k=7 skeletons with R in 18..21."""
    k = 7
    R_min = 18
    # Step-by-step canonicalization (s_total <= 3 merges across 7 triangles!)
    prev = {3: [((0, 1, 2),)]}
    for step in range(2, k + 1):
        nxt = {}
        rem_after = k - step
        for R_cur, slist in prev.items():
            merges_used = 3 * (step - 1) - R_cur
            max_new_merges = (3 * k - R_min) - merges_used
            for tris in slist:
                adj0 = [set() for _ in range(R_cur)]
                for a, b, c in tris:
                    adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
                for m_sh in range(min(3, max_new_merges) + 1):
                    n_new = 3 - m_sh
                    R_new = R_cur + n_new
                    if R_new + 3 * rem_after < R_min:
                        continue
                    cands = [()] if m_sh == 0 else itertools.combinations(range(R_cur), m_sh)
                    for comb in cands:
                        ok = True
                        for i in range(m_sh):
                            for j in range(i + 1, m_sh):
                                u, v = comb[i], comb[j]
                                if v in adj0[u] or (adj0[u] & adj0[v]):
                                    ok = False; break
                            if not ok: break
                        if not ok: continue
                        nt = comb + tuple(range(R_cur, R_cur + n_new))
                        new_tris = tris + (nt,)
                        lst = nxt.setdefault(R_new, [])
                        if not any(find_hypergraph_iso(new_tris, R_new, t2, R_new) is not None for t2 in lst):
                            lst.append(new_tris)
        prev = nxt
    return {r: sorted(prev.get(r, [])) for r in range(R_min, 3 * k + 1)}


def get_aut_generators_stdlib(tris, R):
    """Pure-stdlib sound automorphism generators of (R, tris)."""
    tdeg = [0] * R
    for t in tris:
        for u in t: tdeg[u] += 1
    gens = []
    seen = set()
    def add_gen(p):
        tp = tuple(p)
        if tp == tuple(range(R)) or tp in seen:
            return
        tset = {tuple(sorted(t)) for t in tris}
        assert sorted(tp) == list(range(R))
        assert {tuple(sorted((tp[a], tp[b], tp[c]))) for a, b, c in tris} == tset
        seen.add(tp)
        gens.append(list(tp))

    # 1. Swaps of two degree-1 vertices inside the SAME triangle
    for t in tris:
        d1 = [u for u in t if tdeg[u] == 1]
        for i in range(len(d1) - 1):
            p = list(range(R)); p[d1[i]], p[d1[i+1]] = p[d1[i+1]], p[d1[i]]
            add_gen(p)
    # 2. Adjacent swaps of completely isolated triangles
    iso = [t for t in tris if all(tdeg[u] == 1 for u in t)]
    for i in range(len(iso) - 1):
        p = list(range(R))
        for a, b in zip(iso[i], iso[i+1]):
            p[a], p[b] = p[b], p[a]
        add_gen(p)
    # 3. Pairwise swaps of non-isolated triangles via small backtracking on non-isolated core
    non_iso = [t for t in tris if any(tdeg[u] > 1 for u in t)]
    if non_iso:
        used_v = sorted({u for t in non_iso for u in t})
        # Find up to 16 nontrivial automorphisms on used_v
        tset_ni = {tuple(sorted(t)) for t in non_iso}
        adj_ni = {u: set() for u in used_v}
        for a, b, c in non_iso:
            adj_ni[a].update((b, c)); adj_ni[b].update((a, c)); adj_ni[c].update((a, b))
        sig_ni = {u: (tdeg[u], tuple(sorted(tdeg[v] for v in adj_ni[u]))) for u in used_v}
        cands = {u: [v for v in used_v if sig_ni[v] == sig_ni[u]] for u in used_v}
        pos = {u: i for i, u in enumerate(used_v)}
        fin = [[] for _ in range(len(used_v))]
        for t in non_iso:
            fin[max(pos[u] for u in t)].append(t)
        pa = [[v for v in adj_ni[u] if pos[v] < i] for i, u in enumerate(used_v)]
        mp = {}
        used_set = set()
        found = []
        def bt(i):
            if len(found) >= 24:
                return
            if i == len(used_v):
                p = list(range(R))
                for u, nu in mp.items(): p[u] = nu
                if p != list(range(R)):
                    found.append(p)
                return
            u = used_v[i]
            for v in cands[u]:
                if v in used_set: continue
                if any(mp[u0] not in adj_ni[v] for u0 in pa[i]): continue
                mp[u] = v
                if any(tuple(sorted((mp[a], mp[b], mp[c]))) not in tset_ni for a, b, c in fin[i]):
                    del mp[u]; continue
                used_set.add(v)
                bt(i + 1)
                used_set.remove(v)
                del mp[u]
        bt(0)
        for p in found:
            add_gen(p)
    return gens


def build_fixed_skeleton_ks_cnf(tris, R, aut_gens):
    """100% deterministic CNF builder (must match verify_proj13_skel_r9.py clause-for-clause!).
    Encodes:
      - cross-orth variables ev[(u,v)] for u < v with v not in adj0[u] and adj0[u] cap adj0[v] == empty
      - <= 1 cross-edge per disjoint triangle pair
      - C4-free across all (u, v)
      - deg >= 3 for every vertex with tri_deg == 1 (sound by induction on k!)
      - reduced lex-leader xs <=_lex p(xs) for every p in aut_gens
      - all 3^k 01-coloring blocking clauses (uncolorability)
    Returns (nvars, clauses, ev)."""
    k = len(tris)
    tri_sets = [set(t) for t in tris]
    adj0 = [set() for _ in range(R)]
    for a, b, c in tris:
        adj0[a].update((b, c)); adj0[b].update((a, c)); adj0[c].update((a, b))
    ev = {}
    nv = 0
    for u in range(R):
        for v in range(u + 1, R):
            if v in adj0[u] or (adj0[u] & adj0[v]):
                continue
            nv += 1
            ev[(u, v)] = nv
    def E(u, v):
        return ev[(u, v)] if u < v else ev[(v, u)]

    cls = []
    # 1. <= 1 cross-edge per disjoint triangle pair
    for i in range(k):
        for j in range(i + 1, k):
            if tri_sets[i] & tri_sets[j]:
                continue
            lits = [E(u, v) for u in tris[i] for v in tris[j] if (min(u, v), max(u, v)) in ev]
            for p in range(len(lits)):
                for q in range(p + 1, len(lits)):
                    cls.append([-lits[p], -lits[q]])
    # 2. C4-free across all vertex pairs
    for u in range(R):
        for v in range(u + 1, R):
            cand_w = []
            for w in range(R):
                if w == u or w == v:
                    continue
                e1 = True if w in adj0[u] else ev.get((min(u, w), max(u, w)), None)
                e2 = True if w in adj0[v] else ev.get((min(v, w), max(v, w)), None)
                if e1 is None or e2 is None:
                    continue
                cand_w.append((e1, e2))
            for p in range(len(cand_w)):
                a1, a2 = cand_w[p]
                for q in range(p + 1, len(cand_w)):
                    b1, b2 = cand_w[q]
                    cls.append([-x for x in (a1, a2, b1, b2) if x is not True])
    # 3. deg >= 3 for every tri_deg == 1 vertex
    for u in range(R):
        if len(adj0[u]) == 2:
            cls.append([ev[(min(u, v), max(u, v))] for v in range(R) if (min(u, v), max(u, v)) in ev])
    # 4. Sound Aut(S) reduced lex-leader
    e_order = sorted(ev.keys())
    xs = [ev[e] for e in e_order]
    for perm in aut_gens:
        ys = [E(perm[u], perm[v]) for (u, v) in e_order]
        pairs = []
        seen = set()
        for a, b in zip(xs, ys):
            if a == b:
                continue
            key = (min(a, b), max(a, b))
            if key in seen:
                continue
            seen.add(key)
            pairs.append((a, b))
        prev = None
        for idx, (a, b) in enumerate(pairs):
            cls.append([-a, b] if prev is None else [-prev, -a, b])
            if idx + 1 < len(pairs):
                nv += 1
                nxt = nv
                if prev is None:
                    cls.append([-a, -b, nxt])
                    cls.append([a, b, nxt])
                else:
                    cls.append([-prev, -a, -b, nxt])
                    cls.append([-prev, a, b, nxt])
                prev = nxt
    # 5. All 3^k 01-coloring clauses
    for w in itertools.product(range(3), repeat=k):
        rays = [tris[i][w[i]] for i in range(k)]
        ok = False
        lits = set()
        for i in range(k):
            ui = rays[i]
            for j in range(i + 1, k):
                uj = rays[j]
                if ui == uj:
                    continue
                if uj in adj0[ui]:
                    ok = True
                    break
                eid = ev.get((min(ui, uj), max(ui, uj)), None)
                if eid is not None:
                    lits.add(eid)
            if ok:
                break
        if not ok:
            cls.append(sorted(lits))
    return nv, cls, ev


def prove_skeleton_lrat(name, tris, R):
    t0 = time.time()
    aut_gens = get_aut_generators_stdlib(tris, R)
    nv, cls, ev = build_fixed_skeleton_ks_cnf(tris, R, aut_gens)
    # Solve with cadical195 pure-RUP proof logging (inprocessing off so 100% pure RUP!)
    with Solver(name="cadical195", bootstrap_with=cls, with_proof=True) as slv:
        # Disable RAT/inprocessing rules that emit non-RUP clauses
        for opt in ("elim", "decompose", "vivify", "probe", "ternary", "transred",
                    "subsume", "compact", "inprocessing"):
            try:
                slv.configure({opt: 0})
            except Exception:
                pass
        res = slv.solve()
        assert res is False, f"{name} was NOT UNSAT! res={res}"
        proof_lines = slv.get_proof()

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cnf_f = td_p / "base.cnf"
        drup_f = td_p / "proof.drup"
        lrat_f = td_p / "trimmed.lrat"
        used_f = td_p / "used.txt"
        with open(cnf_f, "w", encoding="utf-8") as fh:
            fh.write(f"p cnf {nv} {len(cls)}\n")
            for c in cls:
                fh.write(" ".join(str(x) for x in c) + " 0\n")
        with open(drup_f, "w", encoding="utf-8") as fh:
            for ln in proof_lines:
                fh.write(ln if ln.endswith("\n") else (ln + "\n"))
        proc = subprocess.run(
            [str(DRUP2LRAT), str(cnf_f), str(drup_f), str(lrat_f), str(used_f)],
            capture_output=True, text=True, check=True,
        )
        # Parse stats from stdout: OK base=... raw_adds=... trimmed_adds=...
        st_line = proc.stdout.strip()
        kv = dict(tok.split("=") for tok in st_line.split() if "=" in tok)
        raw_adds = int(kv["raw_adds"])
        trimmed_adds = int(kv["trimmed_adds"])
        lrat_body = lrat_f.read_text(encoding="utf-8")

    # Package as self-describing .lrat.gz with JSON header comments (`c HDR ...`) followed by LRAT lines!
    header = {
        "schema": "pc1816_r9_fixed_skel_lrat_v1",
        "name": name,
        "k": len(tris),
        "R": R,
        "tris": [list(t) for t in tris],
        "aut_gens": aut_gens,
        "nvars": nv,
        "nclauses": len(cls),
        "raw_drup_adds": raw_adds,
        "trimmed_lrat_steps": trimmed_adds,
    }
    out_path = PROOFS / f"{name}.lrat.gz"
    with gzip.open(out_path, "wt", encoding="utf-8", compresslevel=9) as gz:
        gz.write("c HDR " + json.dumps(header, separators=(",", ":")) + "\n")
        gz.write(lrat_body)
    dt = round(time.time() - t0, 3)
    sz = out_path.stat().st_size
    print(f"  {name:18s}: R={R} vars={nv:4d} cls={len(cls):5d} raw={raw_adds:6d} lrat={trimmed_adds:6d} size={sz:8,d} B ({dt:.2f}s)")
    return {
        "name": name,
        "file": f"proofs/{name}.lrat.gz",
        "k": len(tris),
        "R": R,
        "tris": [list(t) for t in tris],
        "n_aut_gens": len(aut_gens),
        "nvars": nv,
        "nclauses": len(cls),
        "raw_drup_adds": raw_adds,
        "trimmed_lrat_steps": trimmed_adds,
        "bytes": sz,
        "gen_seconds": dt,
    }


def main():
    t0 = time.time()
    print("=== Generating Theorem T3 exact pure-RUP LRAT proofs (k=6 R=18 + ALL 12 k=7 R=18..21) ===")
    records = []
    # 1. k = 6, R = 18 (unique skeleton: 6 pairwise disjoint ONBs)
    t6_18 = tuple((3 * i, 3 * i + 1, 3 * i + 2) for i in range(6))
    records.append(prove_skeleton_lrat("k6_R18_skel0", t6_18, 18))

    # 2. ALL 12 canonical k = 7 skeletons for R in {18, 19, 20, 21}
    skels7 = enum_canonical_k7_R18_21()
    assert {r: len(v) for r, v in skels7.items()} == {18: 7, 19: 3, 20: 1, 21: 1}, f"Unexpected counts: { {r: len(v) for r, v in skels7.items()} }"
    for R in sorted(skels7):
        for idx, tris in enumerate(skels7[R]):
            records.append(prove_skeleton_lrat(f"k7_R{R}_skel{idx}", tris, R))

    total_bytes = sum(r["bytes"] for r in records)
    total_lrat = sum(r["trimmed_lrat_steps"] for r in records)
    summary = {
        "schema": "pc1816_r9_thm3_k7_summary_v1",
        "total_proofs": len(records),
        "total_bytes": total_bytes,
        "total_lrat_steps": total_lrat,
        "total_gen_seconds": round(time.time() - t0, 3),
        "proofs": records,
    }
    p_sum = RESULTS / "summary_thm3_k7_r9.json"
    p_sum.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nDONE Theorem T3: {len(records)} proofs, {total_lrat:,} LRAT steps, {total_bytes:,} B ({total_bytes/1048576:.2f} MiB) in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
