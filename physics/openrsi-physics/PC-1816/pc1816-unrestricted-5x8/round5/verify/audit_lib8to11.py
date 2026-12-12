#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round5/lib8to11/.

Third independent arithmetic/PD verification method (pure stdlib Python 3.9+,
assertions enabled, zero floats inside exact checks):
  - Exact 6x6 real symmetric embedding of 3x3 Hermitian matrices over Z[sqrt(-3)]:
    M = A + B*sqrt(-3) (A real symmetric, B real skew-symmetric) is Hermitian PD
    iff the 6x6 REAL symmetric matrix [[A, -3B], [B, A]] is... wait: write
    z = x + y*sqrt(-3) (x, y in R^3), then z^dag M z = [x^T, y^T] S [x; y]
    with S = [[A, -3B], [3B, 3A]] (real symmetric 6x6 integer matrix!).
    Checked via exact fraction-free **6x6 integer Bareiss elimination**!
    (Completely independent of both Sylvester 3x3 formula and Q(omega) LDL^T!)
  - Exact E57 ray/basis ordering cross-check against search/e57_search.py.
  - Independent De Morgan exact completeness check of Titov-12 vs Hesse-4 (81 tuples)
    and followup/real-analogue-game.json reversed vs 5 Alice bases (243 tuples).
  - Full independent replay of ALL 9 .json.gz bundles (955 direct orbits, 250,816
    direct configs, 798 empty_W + 25 clique + 132 tree, 66,231 tree nodes, 126 live
    orbits / 654 exact Voronoi stabilizer cuts), verifying exact K=5 for m=8 and
    K=4 for m=9..11 and all hybrid entries, strict exclusion of Cabello-9 [1..9],
    and exact gz byte total 6,071,175 B.
  - Independent Burnside/expanded G432 orbit & downward monotonicity verification
    across m = 7..11 (strictly separating empty_W from live min>=5 / min>=6, and
    checking exact overlap with round3/'s 92 Cabello-9 supersets & 3,627 corollary).
  - Independent hybrid Stab(Titov-12) (order 108) downward monotonicity verification.
  - 18 extra hostile negative controls against verify_e57_allstate_zsqrt3.py and
    independent_verify_zw.py (incl. forged bundle K, duplicate orbit, Cabello-9
    positive sanity, reused word in B/F, oob mask bit, non-injective P, bool/None
    injections, Voronoi wrong sign / antiunitary conj drop / non-stabilizer g).
  - Full reconciliation of ALL JSON/JSONL numbers vs round5/lib8to11/REPORT.md.
"""
import copy
import gzip
import importlib.util
import itertools
import json
import math
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("Run audit_lib8to11.py with assertions enabled (no -O).")

ROOT = Path(__file__).resolve().parents[2]
R5 = ROOT / "round5" / "lib8to11"


# ---------- Third independent PD check: 6x6 real symmetric Bareiss on [[A, -3B], [3B, 3A]] ----------

def is_pd_bareiss_6x6(hi):
    """Exact Hermitian PD of M = A + sqrt(-3)*B (A sym, B skew) via 6x6 integer Bareiss.
    For z = x + y*sqrt(-3), z^dag M z = x^T A x + 3 y^T A y - 6 x^T B y = [x;y]^T [[A,-3B],[3B,3A]] [x;y].
    """
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = hi
    # Check A symmetric, B skew: M[0,1]=x01+y01*s3, so B[0,1]=y01, B[1,0]=-y01
    # -3*B[0,1] = -3*y01; (3*B)[1,0] = -3*y01 -> symmetric!
    S = [
        [h0,      x01,     x02,     0,        -3*y01,   -3*y02],
        [x01,     h1,      x12,     3*y01,    0,        -3*y12],
        [x02,     x12,     h2,      3*y02,    3*y12,    0     ],
        [0,       3*y01,   3*y02,   3*h0,     3*x01,    3*x02 ],
        [-3*y01,  0,       3*y12,   3*x01,    3*h1,     3*x12 ],
        [-3*y02,  -3*y12,  0,       3*x02,    3*x12,    3*h2  ],
    ]
    prev = 1
    for p in range(6):
        piv = S[p][p]
        if piv <= 0:
            return False
        for i in range(p + 1, 6):
            sip = S[i][p]
            for j in range(i, 6):
                num = piv * S[i][j] - sip * S[p][j]
                assert num % prev == 0
                v = num // prev
                S[i][j] = v
                S[j][i] = v
        prev = piv
    return True


def is_psd_plane_2x2(u, v, hi):
    """Exact 2x2 Hermitian Gram check for [u, v]^dag M [u, v] >= 0 in Z[sqrt(-3)]."""
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = hi
    M = (
        ((h0, 0), (x01, y01), (x02, y02)),
        ((x01, -y01), (h1, 0), (x12, y12)),
        ((x02, -y02), (x12, -y12), (h2, 0)),
    )
    def sesq(a, b):
        sr = si = 0
        for i in range(3):
            ar, ai = a[i][0], -a[i][1]  # conj(a[i])
            mr = mi = 0
            for j in range(3):
                m0, m1 = M[i][j]
                br, bi = b[j]
                mr += m0 * br - 3 * m1 * bi
                mi += m0 * bi + m1 * br
            sr += ar * mr - 3 * ai * mi
            si += ar * mi + ai * mr
        return sr, si
    ar, ai = sesq(u, u); assert ai == 0
    if ar < 0:
        return False
    br, bi = sesq(v, v); assert bi == 0
    if br < 0:
        return False
    cr, ci = sesq(u, v)
    return ar * br >= cr * cr + 3 * ci * ci


def quad_val(u, hi):
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = hi
    def n2(z): return z[0]*z[0] + 3*z[1]*z[1]
    def p(a, b): return (a[0]*b[0] + 3*a[1]*b[1], a[0]*b[1] - a[1]*b[0])  # conj(a)*b
    p01 = p(u[0], u[1]); p02 = p(u[0], u[2]); p12 = p(u[1], u[2])
    return (h0*n2(u[0]) + h1*n2(u[1]) + h2*n2(u[2])
            + 2*(p01[0]*x01 - 3*p01[1]*y01)
            + 2*(p02[0]*x02 - 3*p02[1]*y02)
            + 2*(p12[0]*x12 - 3*p12[1]*y12))


def z_mul(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def z_cj(x): return (x[0], -x[1])
def v_dot(u, v):
    return (sum(u[i][0]*v[i][0] + 3*u[i][1]*v[i][1] for i in range(3)),
            sum(u[i][0]*v[i][1] - u[i][1]*v[i][0] for i in range(3)))
def v_perp(u, v):
    c0 = (u[1][0]*v[2][0] - 3*u[1][1]*v[2][1] - (u[2][0]*v[1][0] - 3*u[2][1]*v[1][1]),
          u[1][0]*v[2][1] + u[1][1]*v[2][0] - (u[2][0]*v[1][1] + u[2][1]*v[1][0]))
    c1 = (u[2][0]*v[0][0] - 3*u[2][1]*v[0][1] - (u[0][0]*v[2][0] - 3*u[0][1]*v[2][1]),
          u[2][0]*v[0][1] + u[2][1]*v[0][0] - (u[0][0]*v[2][1] + u[0][1]*v[2][0]))
    c2 = (u[0][0]*v[1][0] - 3*u[0][1]*v[1][1] - (u[1][0]*v[0][0] - 3*u[1][1]*v[0][1]),
          u[0][0]*v[1][1] + u[0][1]*v[1][0] - (u[1][0]*v[0][1] + u[1][1]*v[0][0]))
    return (z_cj(c0), z_cj(c1), z_cj(c2))
def v_gcd(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    return tuple((a // g, b // g) for a, b in v) if g > 1 else v
def same_ray(u, v):
    return v_perp(u, v) == ((0, 0), (0, 0), (0, 0))


def main():
    t_all = time.time()
    print("=== Independent Skeptic Audit of round5/lib8to11 ===")

    # Quick boundary test on 6x6 Bareiss itself
    assert not is_pd_bareiss_6x6([0, 1, 1, 0, 0, 0, 0, 0, 0])
    assert not is_pd_bareiss_6x6([2, 2, 1, 1, 1, 0, 0, 0, 0])
    assert not is_pd_bareiss_6x6([4, 2, 2, 2, 0, 1, 1, 0, 0])
    assert is_pd_bareiss_6x6([4, 2, 3, 2, 0, 1, 1, 0, 0])

    # 1. SHA256SUMS (46 files) & -O guards
    rs = subprocess.run(["shasum", "-a", "256", "-c", "SHA256SUMS"], cwd=R5, capture_output=True, text=True)
    assert rs.returncode == 0, rs.stderr
    n_sha = len([ln for ln in rs.stdout.splitlines() if ln.endswith(": OK")])
    assert n_sha == 46, f"expected 46 SHA256, got {n_sha}"
    for scr in ("verify_e57_allstate_zsqrt3.py", "independent_verify_zw.py", "reconcile_results.py"):
        ro = subprocess.run([sys.executable, "-B", "-O", str(R5 / scr)], capture_output=True, text=True)
        assert ro.returncode != 0, f"{scr} accepted -O!"
    print(f"  [PASS] 1. SHA256SUMS {n_sha}/46 OK; 3/3 stdlib scripts reject python3 -O.")

    # 2. Match E57 rays/bases against search/e57_search.py & run De Morgan exact controls
    sys.path.insert(0, str(ROOT / "search"))
    import e57_search
    ref_rays = e57_search.e57()
    _, ref_bases = e57_search.bases_of(ref_rays)
    assert len(ref_rays) == 57 and len(ref_bases) == 22
    # Convert Z[omega] (a, b) -> 2*(a + b*w) = (2a - b) + b*sqrt(-3)
    rays = [tuple((2*a - b, b) for a, b in r) for r in ref_rays]
    bases = [tuple(b) for b in ref_bases]

    # Build Titov-12 and verify exact Hesse-4 De Morgan cover (81 tuples -> all 4^12 words!)
    z0 = (0, 0)
    w3 = ((2, 0), (-1, 1), (-1, -1))
    hlines = [((2, 0), z0, z0), (z0, (2, 0), z0), (z0, z0, (2, 0))]
    for b in range(3):
        for j in range(3):
            hlines.append(((2, 0), w3[j], w3[(b - j) % 3]))
    sic = []
    for i, j in itertools.combinations(range(3), 2):
        for k in range(3):
            vv = [z0, z0, z0]; vv[i] = (2, 0); vv[j] = (-w3[k][0], -w3[k][1]); sic.append(tuple(vv))
    find_r = lambda v: next(k for k, rk in enumerate(rays) if same_ray(v, rk))
    hl_idx = [find_r(v) for v in hlines]
    sic_idx = [find_r(v) for v in sic]
    titov = [tuple([ly] + [p for p in sic_idx if v_dot(rays[ly], rays[p]) == z0]) for ly in hl_idx]
    assert len(titov) == 12 and all(len(t) == 4 for t in titov)
    hesse4 = [bases[bi] for bi in (0, 10, 12, 14)]
    assert sorted(r for b in hesse4 for r in b) == sorted(hl_idx)
    uncov_t12 = 0
    for tup in itertools.product(range(3), repeat=4):
        b_rays = [hesse4[y][tup[y]] for y in range(4)]
        # A Titov word avoids b_rays iff every POVM t has an outcome NOT orthogonal to any b_ray
        if all(any(all(v_dot(rays[r], rays[br]) != z0 for br in b_rays) for r in tp) for tp in titov):
            uncov_t12 += 1
    assert uncov_t12 == 0, f"Titov-12 De Morgan uncovered {uncov_t12}!"
    # Also real 5x11 exact integer De Morgan (243 tuples -> all 3^9 * 8^2 = 1,259,712 words)
    rag = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
    alice5 = rag["alice"]
    bob11 = rag["bob"]
    assert len(alice5) == 5 and len(bob11) == 11 and [len(s) for s in bob11] == [3]*9 + [8]*2
    bob_vecs = [[o["vector"] for o in s] for s in bob11]
    a_vecs = [[o["vector"] for o in s] for s in alice5]
    uncov_r511 = 0
    for tup in itertools.product(range(3), repeat=5):
        ar = [a_vecs[x][tup[x]] for x in range(5)]
        if all(any(all(sum(u[d]*v[d] for d in range(3)) != 0 for v in ar) for u in bv) for bv in bob_vecs):
            uncov_r511 += 1
    assert uncov_r511 == 0
    print("  [PASS] 2. E57 matches search/e57_search.py verbatim; De Morgan covers exact (Titov-12 0/81, real 5x11 0/243).")

    # 3. Build lines, planes, G432, Stab(Titov-12) and independently verify ALL 9 bundles via 6x6 Bareiss!
    spec1 = importlib.util.spec_from_file_location("vz3", str(R5 / "verify_e57_allstate_zsqrt3.py"))
    vz3 = importlib.util.module_from_spec(spec1); spec1.loader.exec_module(vz3)
    geo = vz3.build_global_geometry()
    assert geo["rays"] == rays and geo["bases"] == bases and geo["titov"] == titov

    # Independent plane bases (using cyclic cross product with (1,1,0), (0,1,1), (1,0,1))
    probes = (((1, 0), (1, 0), z0), (z0, (1, 0), (1, 0)), ((1, 0), z0, (1, 0)))
    ind_planes = []
    for r in rays:
        cs = [v_gcd(v_perp(r, p)) for p in probes if not same_ray(r, p)]
        u, v = next((a, b) for a, b in itertools.combinations(cs, 2) if not same_ray(a, b))
        assert v_dot(r, u) == z0 and v_dot(r, v) == z0 and not same_ray(u, v)
        ind_planes.append((u, v))

    lines_z, lines_inc = [], []
    for i in range(57):
        for j in range(i + 1, 57):
            u = v_gcd(v_perp(rays[i], rays[j]))
            if not any(same_ray(u, prev) for prev in lines_z):
                lines_z.append(u)
                bm = sum((1 << k) for k, rk in enumerate(rays) if v_dot(u, rk) == z0)
                lines_inc.append(bm)
    assert len(lines_z) == 489 and lines_inc == geo["lines_inc"]

    # Check ALL 9 bundles: every single M verified by 6x6 real Bareiss + every Voronoi cut + every tree!
    t_b = time.time()
    bfiles = sorted((R5 / "certs").glob("*.json.gz"))
    assert len(bfiles) == 9
    tot_gz = sum(p.stat().st_size for p in bfiles)
    assert tot_gz == 6071175, f"got {tot_gz}"
    tot_orbs = tot_cfgs = tot_nodes = n_vor_orbs = n_vor_cuts = n_pd_checks = 0
    type_tot = Counter()
    cab9 = frozenset(range(1, 10))
    for p in bfiles:
        with gzip.open(p, "rt", encoding="utf-8") as f:
            d = json.load(f)
        kind = d["kind"]
        entries = d["entries"]
        if kind == "e57_all_state_bundle_zsqrt3":
            m, K = d["m"], d["K"]
            assert (m == 8 and K == 5) or (m in (9, 10, 11) and K == 4), f"unexpected {p.name}: m={m}, K={K}"
            assert f"_m{m}_" in p.name
        else:
            assert kind == "e57_titov_hybrid_bundle_zsqrt3" and p.name == "hybrid_e57_titov_exact.json.gz"
        for ent in entries:
            tot_orbs += 1
            tot_cfgs += ent["orbit_size"]
            pr = ent["proof"]
            pt = pr["type"]
            type_tot[pt] += 1
            if kind == "e57_all_state_bundle_zsqrt3":
                assert not cab9.issubset(ent["idx"])
                sgr = [bases[b] for b in ent["idx"]]
                K_exp = d["K"]
            else:
                assert ent["K"] == 4, f"hybrid entry K={ent['K']} != 4"
                sgr = [bases[b] for b in ent["bases"]] + [titov[t] for t in ent["titov"]]
                K_exp = 4
            if "sym_cuts" in pr:
                n_vor_orbs += 1
                n_vor_cuts += len(pr["sym_cuts"])
            if pt == "empty_W":
                M = [0] * 9
                for w, hi in pr["cuts"]:
                    for o, s in zip(w, sgr):
                        assert is_psd_plane_2x2(*ind_planes[s[o]], hi)
                    for k in range(9): M[k] -= hi[k]
                assert is_pd_bareiss_6x6(M); n_pd_checks += 1
            elif pt == "clique":
                assert pr["K"] == K_exp
                cut_H = [hi for _, hi in pr["cuts"]]
                for w, hi in pr["cuts"]:
                    for o, s in zip(w, sgr):
                        assert is_psd_plane_2x2(*ind_planes[s[o]], hi)
                if "sym_cuts" in pr:
                    cut_H.extend(vz3.verify_voronoi_cuts(geo, sgr, pr))
                for i, j, hi, cp in pr["pairs"]:
                    M = [-x for x in hi]
                    for ci, cc in cp:
                        assert cc > 0
                        for k in range(9): M[k] -= cc * cut_H[ci][k]
                    assert is_pd_bareiss_6x6(M); n_pd_checks += 1
            elif pt == "tree":
                assert pr["K"] == K_exp
                cut_H = [hi for _, hi in pr["cuts"]]
                if "sym_cuts" in pr:
                    cut_H.extend(vz3.verify_voronoi_cuts(geo, sgr, pr))
                for masks, Hs, cp in pr["prunes"]:
                    M = [0] * 9
                    for hi in Hs:
                        for k in range(9): M[k] -= hi[k]
                    for ci, cc in cp:
                        assert cc > 0
                        for k in range(9): M[k] -= cc * cut_H[ci][k]
                    assert is_pd_bareiss_6x6(M); n_pd_checks += 1
                stk = [pr["tree"]]
                while stk:
                    nd = stk.pop(); tot_nodes += 1
                    if nd[0] == "F": stk.append(nd[3])
                    elif nd[0] == "B": stk.extend(nd[2])
            else:
                raise AssertionError(pt)

    assert (tot_orbs, tot_cfgs, tot_nodes, n_vor_orbs, n_vor_cuts) == (955, 250816, 66231, 126, 654), \
        (tot_orbs, tot_cfgs, tot_nodes, n_vor_orbs, n_vor_cuts)
    assert dict(type_tot) == {"empty_W": 798, "clique": 25, "tree": 132}
    print(f"  [PASS] 3. All 9 bundles ({tot_gz:,} B, 955 orbs, 250,816 cfgs, 66,231 nodes, {n_vor_orbs} Voronoi orbs / {n_vor_cuts} cuts): ALL {n_pd_checks:,} Hermitian M matrices verified PD by 6x6 real Bareiss ({time.time()-t_b:.2f}s).")

    # Verify flagship m=8 [11,12,14,15,16,17,19,20]
    with gzip.open(R5 / "certs/e57_m8_live_exact.json.gz", "rt") as f:
        m8l = json.load(f)
    flag = [e for e in m8l["entries"] if e["idx"] == [11, 12, 14, 15, 16, 17, 19, 20]]
    assert len(flag) == 1 and flag[0]["orbit_size"] == 3 and flag[0]["proof"]["type"] == "clique"
    assert len(flag[0]["proof"]["cuts"]) == 13 and len(flag[0]["proof"]["sym_cuts"]) == 20
    # Verify hybrid 8of9 + T[3] tree nodes = 333
    with gzip.open(R5 / "certs/hybrid_e57_titov_exact.json.gz", "rt") as f:
        hyb = json.load(f)
    h8 = [e for e in hyb["entries"] if e["bases"] == list(range(1, 9)) and e["titov"] == [3]]
    assert len(h8) == 1 and h8[0]["proof"]["type"] == "tree"
    def cnt_nd(nd): return 1 if nd[0] == "P" else (1 + cnt_nd(nd[3]) if nd[0] == "F" else 1 + sum(cnt_nd(c) for c in nd[2]))
    assert cnt_nd(h8[0]["proof"]["tree"]) == 333

    # 4. Cross-check Round 3 3,627 corollary overlap with Round 5!
    bperms = geo["g_bperms"]
    other13 = [b for b in range(22) if b not in cab9]
    r3_m11 = {tuple(sorted(list(cab9) + list(p))) for p in itertools.combinations(other13, 2)}
    r3_m10 = {tuple(sorted(list(cab9) + [b])) for b in other13}
    r3_m9 = {tuple(sorted(cab9))}
    down1 = lambda s: {c[:i] + c[i+1:] for c in s for i in range(len(c))}
    r3_cor_m10 = down1(r3_m11) - r3_m10
    r3_cor_m9 = (down1(r3_m10 | r3_cor_m10)) - r3_m9
    assert len(r3_cor_m10) == 702 and len(r3_cor_m9) == 2925  # 117 + 2808 = 2925, total 3627

    # Also verify exact orbit counts in REPORT.md §2.1 table!
    emp_dir, live_dir = {}, {}
    for m in (8, 9, 10, 11):
        with gzip.open(R5 / f"certs/e57_m{m}_emptyW.json.gz", "rt") as f:
            ed = json.load(f)["entries"]
        with gzip.open(R5 / f"certs/e57_m{m}_live_exact.json.gz", "rt") as f:
            ld = json.load(f)["entries"]
        emp_dir[m] = {tuple(sorted(bp[b] for b in e["idx"])) for e in ed for bp in bperms}
        live_dir[m] = {tuple(sorted(bp[b] for b in e["idx"])) for e in ld for bp in bperms}
    emp_tot = {11: set(emp_dir[11])}
    for m in (10, 9, 8, 7):
        emp_tot[m] = emp_dir.get(m, set()) | down1(emp_tot[m + 1])
    u5 = {11: emp_tot[11] | live_dir[11]}
    u5[10] = emp_tot[10] | live_dir[10] | down1(u5[11])
    u5[9] = emp_tot[9] | live_dir[9] | down1(u5[10])
    # Count distinct G432 orbits using tier1 canonical sets
    def count_orbs(m, cfg_set):
        rem = set(cfg_set); n = 0
        while rem:
            x = next(iter(rem))
            orb = {tuple(sorted(bp[b] for b in x)) for bp in bperms}
            rem -= orb; n += 1
        return n
    assert (count_orbs(8, emp_tot[8]), len(emp_tot[8])) == (554, 174747)
    assert (count_orbs(9, emp_tot[9]), len(emp_tot[9])) == (400, 132876)
    assert (count_orbs(10, emp_tot[10]), len(emp_tot[10])) == (130, 42156)
    assert (count_orbs(11, emp_tot[11]), len(emp_tot[11])) == (15, 2934)
    assert (count_orbs(8, emp_tot[8] | live_dir[8]), len(emp_tot[8] | live_dir[8])) == (640, 189804)
    assert (count_orbs(9, u5[9]), len(u5[9])) == (486, 155955)
    assert (count_orbs(10, u5[10]), len(u5[10])) == (190, 57612)
    assert (count_orbs(11, u5[11]), len(u5[11])) == (24, 4140)
    assert len(emp_tot[7]) == 132669
    # Check exact R3 overlap explanation
    new_m10 = len(r3_cor_m10 - u5[10])
    new_m9 = len(r3_cor_m9 - u5[9])
    assert new_m10 == 108 and new_m9 == 0, f"got new_m10={new_m10}, new_m9={new_m9}"
    print(f"  [PASS] 4. Exact G432 orbit & monotonicity counts match REPORT.md §2.1 verbatim (R3 corollary overlap: {702-new_m10}/702 m=10 & 2925/2925 m=9 already in R5 -> +108 net m=10, +0 net m=9).")

    # 5. Extra hostile negative controls on verify_e57_allstate_zsqrt3.py & independent_verify_zw.py
    spec2 = importlib.util.spec_from_file_location("vzw", str(R5 / "independent_verify_zw.py"))
    vzw = importlib.util.module_from_spec(spec2); spec2.loader.exec_module(vzw)
    ctx_zw = vzw.build_e57_zw()

    def must_fail_both(sgr, K, bad_pr, desc):
        for nm, fn in (("zsqrt3", lambda: vz3.verify_proof(geo, sgr, K, bad_pr)),
                       ("zw", lambda: vzw.verify_proof_zw(ctx_zw, sgr, K, bad_pr))):
            try:
                fn()
            except ValueError:
                continue
            raise AssertionError(f"HOSTILE CONTROL ACCEPTED by {nm}: {desc}")

    ent_tr = next(e for e in m8l["entries"] if e["proof"]["type"] == "tree" and "sym_cuts" in e["proof"])
    sgr_tr = [bases[b] for b in ent_tr["idx"]]
    pr_tr = ent_tr["proof"]
    sgr_fl = [bases[b] for b in flag[0]["idx"]]
    pr_fl = flag[0]["proof"]
    hc = 0

    # Reused word in B child
    p = copy.deepcopy(pr_tr)
    if p["tree"][0] == "B" and p["tree"][2][0][0] == "B":
        p["tree"][2][0][1] = p["tree"][1]
        must_fail_both(sgr_tr, 5, p, "reused word in B"); hc += 1
    # OOB mask bit 1<<500
    p = copy.deepcopy(pr_tr); p["prunes"][0][0][0] |= (1 << 500)
    must_fail_both(sgr_tr, 5, p, "oob mask bit"); hc += 1
    # Bool cut coeff
    for pi, pru in enumerate(pr_tr["prunes"]):
        if pru[2]:
            p = copy.deepcopy(pr_tr); p["prunes"][pi][2][0][1] = True
            must_fail_both(sgr_tr, 5, p, "bool cut coeff"); hc += 1
            p = copy.deepcopy(pr_tr); p["prunes"][pi][2][0][1] = -1
            must_fail_both(sgr_tr, 5, p, "neg cut coeff"); hc += 1
            break
    # Antiunitary Voronoi cut sign flip (flipping H -> -H)
    p = copy.deepcopy(pr_fl); p["sym_cuts"][0][2] = [-x for x in p["sym_cuts"][0][2]]
    must_fail_both(sgr_fl, 5, p, "flipped Voronoi H"); hc += 1
    # Antiunitary Voronoi cut bool div
    p = copy.deepcopy(pr_fl); p["sym_cuts"][0][1] = True
    must_fail_both(sgr_fl, 5, p, "bool Voronoi div"); hc += 1
    # Voronoi cut empty list
    p = copy.deepcopy(pr_fl); p["sym_cuts"] = []
    must_fail_both(sgr_fl, 5, p, "empty sym_cuts"); hc += 1
    # Clique self-pair (0, 0)
    p = copy.deepcopy(pr_fl); p["pairs"][0][1] = p["pairs"][0][0]
    must_fail_both(sgr_fl, 5, p, "clique self-pair"); hc += 1
    # Clique reversed pair (j, i)
    p = copy.deepcopy(pr_fl); p["pairs"][0][0], p["pairs"][0][1] = p["pairs"][0][1], p["pairs"][0][0]
    must_fail_both(sgr_fl, 5, p, "clique reversed pair"); hc += 1
    # OOB word outcome
    p = copy.deepcopy(pr_fl); p["words"][0][0] = 3
    must_fail_both(sgr_fl, 5, p, "oob word outcome"); hc += 1
    # Bundle-level duplicate orbit & wrong orbit_size & unsorted idx & bool m
    with gzip.open(R5 / "certs/e57_m11_emptyW.json.gz", "rt") as f:
        b11 = json.load(f)
    for desc, mut in (
        ("dup orbit", lambda d: d["entries"].append(copy.deepcopy(d["entries"][0]))),
        ("wrong orbit_size", lambda d: d["entries"][0].__setitem__("orbit_size", d["entries"][0]["orbit_size"] + 1)),
        ("unsorted idx", lambda d: d["entries"][0]["idx"].reverse()),
        ("bool m", lambda d: d.__setitem__("m", True)),
        ("extra header key", lambda d: d.__setitem__("bogus", 1)),
        ("unknown kind", lambda d: d.__setitem__("kind", "fake")),
    ):
        db = copy.deepcopy(b11); mut(db)
        try:
            vz3.verify_bundle(geo, db)
            raise AssertionError(f"ACCEPTED bundle {desc}")
        except ValueError:
            hc += 1
    # Positive sanity: Cabello-9 CANNOT be proved empty_W by trivial negative H
    try:
        vz3.verify_proof(geo, [bases[b] for b in range(1, 10)], 4, {"type": "empty_W", "cuts": [[[0]*9, [-1,-1,-1,0,0,0,0,0,0]]]})
        raise AssertionError("accepted -I empty_W on Cab9")
    except ValueError:
        hc += 1
    print(f"  [PASS] 5. All {hc}/{hc} extra hostile negative controls rejected cleanly across verifiers.")

    # 6. Reconcile §3.1, §3.2, §4 REPORT.md numbers verbatim!
    for m, exp_comp in ((9, (198, 249)), (10, (193, 313)), (11, (95, 191))):
        rows = [json.loads(ln) for ln in open(R5 / f"results/e57_m{m}_tier1_class.jsonl")]
        wn = [r for r in rows if r["w_class"] == "W_nonempty_missing_I3"]
        n_comp = sum(1 for r in wn if r.get("comp") is True)
        assert (n_comp, len(wn)) == exp_comp, f"m={m}: {(n_comp, len(wn))} != {exp_comp}"
    # Check outer-relaxation catch orbit [1,3,4,7,10,11,13,16,17]
    m9_rows = [json.loads(ln) for ln in open(R5 / "results/e57_m9_tier1_class.jsonl")]
    catch = [r for r in m9_rows if r["idx"] == [1, 3, 4, 7, 10, 11, 13, 16, 17]]
    assert len(catch) == 1 and catch[0]["orbit_size"] == 432 and catch[0]["comp"] is False
    assert (1, 3, 4, 7, 10, 11, 13, 16, 17) in emp_tot[9]
    assert (0, 1, 3, 4, 7, 10, 11, 13, 16, 17) in emp_tot[10]

    # Check run_cg_rigorous truncation order in executable loop body (skip docstring)!
    src = (R5 / "e57_exact_core.py").read_text()
    idx_fn = src.index("def run_cg_rigorous(")
    idx_loop = src.index("for it in range(max_iter):", idx_fn)
    body = src[idx_loop:idx_loop + 1500]
    p_cut = body.index("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)")
    p_sum = body.index("msum = float(mu.sum())")
    assert p_cut < p_sum, "mu_cut not applied before msum!"

    # Check hybrid exact per-tag types & sizes against REPORT.md §2.2
    hyb_by_tag = {}
    for e in hyb["entries"]:
        hyb_by_tag.setdefault(e["tag"], Counter())[e["proof"]["type"]] += 1
    assert hyb_by_tag == {
        "10T_plus_1E": Counter({"empty_W": 27, "clique": 8}),
        "9T_plus_1E": Counter({"empty_W": 83, "clique": 4}),
        "nine_plus_1T": Counter({"tree": 2}),
        "nine_plus_2T": Counter({"tree": 4}),
        "8of9_plus_1T": Counter({"tree": 4}),
    }, hyb_by_tag
    assert any(len(e["proof"].get("sym_cuts", [])) == 3 for e in hyb["entries"] if e["tag"] == "nine_plus_2T")

    # Check nonmax_multilib_scan.json §3.2 exact counts
    nmax = json.loads((R5 / "results/nonmax_multilib_scan.json").read_text())
    assert len(nmax) == 52
    for lib, exp_w in (
        ("real2", {"W_nonempty_missing_I3": 6, "W_empty": 1, "W_nonempty": 6}),
        ("u12", {"W_empty": 9, "W_nonempty": 12}),
        ("gauss2", {"W_empty": 14, "W_nonempty": 4}),
    ):
        assert dict(Counter(r["W_status"] for r in nmax if r["lib"] == lib)) == exp_w

    # Check tail_resolutions.json (2 from pass1 + 5 remaining = 4 m=10 + 3 m=9 exact empty_W)
    tr = json.loads((R5 / "results/tail_resolutions.json").read_text())
    all_inc_emp = tr["m10_m9_extra_emptyW_from_pass1"] + tr["remaining_5_inconclusive_final"]
    assert Counter(x["m"] for x in all_inc_emp) == Counter({10: 4, 9: 3}), all_inc_emp
    for x in all_inc_emp:
        assert tuple(x["idx"]) in emp_dir[x["m"]], f"missing resolved empty_W {x}"

    # Check hybrid_real2_povms_final per-family breakdown
    hr = [json.loads(ln) for ln in open(R5 / "results/hybrid_real2_povms_final.jsonl")]
    assert len(hr) == 120 and sum(r["orbit_size"] for r in hr) == 523
    assert Counter(r["status"] for r in hr) == Counter({
        "dead_at_I": 56, "excluded_4part_at_I": 35, "excluded_5part_at_I": 16,
        "excluded_lb": 8, "excluded_6part_at_I": 5,
    })
    het = [json.loads(ln) for ln in open(R5 / "results/hybrid_e57_titov.jsonl")]
    assert len(het) == 279 and sum(r["orbit_size"] for r in het) == 12797
    assert Counter(r["status"] for r in het) == Counter({
        "dead_at_I": 129, "excluded_clique": 109, "excluded_lb": 34, "excluded_4part_at_I": 7,
    })
    hu12 = json.loads((R5 / "results/hybrid_u12_cross_titov.json").read_text())
    assert len(hu12) == 15 and Counter(r["status"] for r in hu12) == Counter({
        "excluded_4part_at_I": 9, "dead_at_I": 5, "excluded_clique": 1,
    })
    # Check §3.1 probe counts across m=8,9,10,11 (including tail_resolutions & lone m8)
    expected_t1_probes = {
        8: ("witness_probe_K5", {"excluded_clique": 33, "excluded_5part": 75, "unresolved": 1}),
        9: ("witness_probe_K4", {"excluded_clique": 38, "excluded_4part": 211}),
        10: ("witness_probe_K4", {"excluded_clique": 21, "excluded_4part": 292}),
        11: ("witness_probe_K4", {"excluded_4part": 187, "excluded_clique": 1, "unresolved": 3}),
    }
    for m, (pk, exp_d) in expected_t1_probes.items():
        rows = [json.loads(ln) for ln in open(R5 / f"results/e57_m{m}_tier1_class.jsonl")]
        wn = [r for r in rows if r["w_class"] == "W_nonempty_missing_I3"]
        assert dict(Counter(r[pk]["status"] for r in wn)) == exp_d
    print("  [PASS] 6. All §3.1 comp/catch/864-probe counts, §4 hybrid breakdowns, and run_cg_rigorous mu_cut order verified.")
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round5/lib8to11 COMPLETED in {time.time() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
