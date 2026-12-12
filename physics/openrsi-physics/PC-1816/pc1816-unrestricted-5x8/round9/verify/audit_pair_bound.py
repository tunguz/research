#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round9/pair_bound/.

Stock Python 3.9.6 stdlib only; zero imports from any author or repo module.
Replays all 3 exact two-sided pair-graph certificates using explicit 3x3 matrix
arithmetic over Q(sqrt(-3)) and Q, swapped/mixed perp bases (v, u+v), reverse-
pivoted 2x2 PSD checks, cross-check against followup/real-analogue-game.json,
complex-POVM real-part projection stress checks, 573/573 frozen prior SHA-256,
summary reconciliation, and 12 hostile CLI disk tampers on unmodified verifier.
"""
import ast
import gzip
import hashlib
import itertools
import json
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

if (not __debug__) or (os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0")):
    sys.stderr.write("ERROR: audit_pair_bound.py must run without -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

PY = "/usr/bin/python3"
VERIFY_DIR = Path(__file__).resolve().parent
R9_DIR = VERIFY_DIR.parent
ROOT = R9_DIR.parent
TRACK = R9_DIR / "pair_bound"
Z0 = (0, 0)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        while True:
            b = fh.read(65536)
            if not b: break
            h.update(b)
    return h.hexdigest()


def check_manifest(d: Path) -> int:
    n = 0
    for ln in (d / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        ln = ln.strip()
        if not ln: continue
        exp, rel = ln.split(None, 1)
        assert sha256_file(d / rel.lstrip("*")) == exp, f"SHA mismatch {d}/{rel}"
        n += 1
    return n


# ---- Independent explicit 3x3 matrix arithmetic over Z[sqrt(-3)] / Q(sqrt(-3)) ----
def za(x, y): return (x[0] + y[0], x[1] + y[1])
def zs(x, y): return (x[0] - y[0], x[1] - y[1])
def zm(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def zc(x): return (x[0], -x[1])
def vdot(u, v): return za(za(zm(zc(u[0]), v[0]), zm(zc(u[1]), v[1])), zm(zc(u[2]), v[2]))
def vcr(u, v):
    return (zs(zm(u[1], v[2]), zm(u[2], v[1])),
            zs(zm(u[2], v[0]), zm(u[0], v[2])),
            zs(zm(u[0], v[1]), zm(u[1], v[0])))
def vpar(u, v): return vcr(u, v) == (Z0, Z0, Z0)
def vcj(v): return (zc(v[0]), zc(v[1]), zc(v[2]))
def vgcd(v):
    g = 0
    for a, b in v: g = math.gcd(g, math.gcd(abs(a), abs(b)))
    return tuple((a // g, b // g) for a, b in v) if g > 1 else v


def h9_to_mat(h):
    """Explicit 3x3 Hermitian matrix over Z[sqrt(-3)] from 9-int vector."""
    return [
        [(h[0], 0),  (h[3], h[4]),  (h[5], h[6])],
        [(h[3], -h[4]), (h[1], 0),  (h[7], h[8])],
        [(h[5], -h[6]), (h[7], -h[8]), (h[2], 0)],
    ]


def mat_quad_z3(H, u, v):
    s = Z0
    for i in range(3):
        uc = zc(u[i])
        for j in range(3):
            s = za(s, zm(uc, zm(H[i][j], v[j])))
    return s


def check_2x2_psd_rev_z3(H, b0, b1):
    """Reverse-pivoted (1, 0) exact PSD check of 2x2 Gram matrix [b0, b1]^dag H [b0, b1]."""
    g11 = mat_quad_z3(H, b1, b1)
    assert g11[1] == 0 and g11[0] >= 0
    g00 = mat_quad_z3(H, b0, b0)
    assert g00[1] == 0 and g00[0] >= 0
    g01 = mat_quad_z3(H, b0, b1)
    det = g00[0] * g11[0] - (g01[0] * g01[0] + 3 * g01[1] * g01[1])
    assert det >= 0


def step1_baseline():
    t0 = time.time()
    prior = [
        "followup", "round3",
        "round4/proj13", "round4/lib8to11", "round4/rigidity4",
        "round5/proj13", "round5/lib8to11", "round5/rigidity4",
        "round6/proj13", "round6/lib8to11", "round6/rigidity4", "round6/rigidity_c2",
        "round7/real2", "round7/hybrids", "round7/fourier7", "round7/t5_step6",
        "round8/synth_cont", "round8/m56_bounds", "round8/hunt_alg_povm", "round8/c2_sos",
        "round8/peres_deform", "round8/peres33_p7_exact", "round8/mubf6_exact", "round8/c2_sharp",
    ]
    assert sum(check_manifest(ROOT / d) for d in prior) == 573
    res_b = (ROOT / "RESULTS.md").read_bytes()
    assert len(res_b) >= 60774 and hashlib.sha256(res_b[:60774]).hexdigest() == "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
    ho_b = (ROOT / "HANDOFF.md").read_bytes()
    assert len(ho_b) == 27349 and hashlib.sha256(ho_b).hexdigest() == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
    assert sha256_file(ROOT / "nonmax/results/cegar_B8_state.json") == "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
    assert sha256_file(ROOT / "nonmax/results/cegar_P4B11_state.json") == "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"
    assert check_manifest(TRACK) == 14

    macho = {b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe", b"\xfe\xed\xfa\xcf",
             b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca", b"\x7fELF"}
    cert_b = 0; tot_b = 0; bad = []
    for dp, dns, fns in os.walk(TRACK):
        for dn in dns:
            if dn in ("__pycache__", ".DS_Store"): bad.append(dn)
        for fn in fns:
            p = Path(dp) / fn
            if fn == ".DS_Store" or fn.endswith((".pyc", ".pyo", ".so", ".dylib", ".tmp")): bad.append(str(p))
            sz = p.stat().st_size; tot_b += sz
            if fn.endswith(".json.gz"): cert_b += sz
            if p.read_bytes()[:4] in macho: bad.append(str(p))
    assert not bad and cert_b == 159220

    vp = TRACK / "verify_pair_bound_r9.py"
    tree = ast.parse(vp.read_text(encoding="utf-8"))
    allowed = {"collections", "copy", "fractions", "gzip", "itertools", "json", "math", "os", "sys", "time"}
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            for al in nd.names: assert al.name.split(".")[0] in allowed
        elif isinstance(nd, ast.ImportFrom):
            assert nd.level == 0 and nd.module.split(".")[0] in allowed
        elif isinstance(nd, ast.Constant) and isinstance(nd.value, float):
            raise AssertionError(f"Float literal in verifier L{nd.lineno}")
        elif isinstance(nd, ast.Name) and nd.id == "float":
            raise AssertionError(f"float() call in verifier L{nd.lineno}")

    env_c = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    assert subprocess.run([PY, "-O", "-B", str(vp)], env=env_c, capture_output=True).returncode != 0
    assert subprocess.run([PY, "-B", str(vp)], env=dict(env_c, PYTHONOPTIMIZE="1"), capture_output=True).returncode != 0
    print(f"[Step 1 PASS] 573/573 frozen + 14/14 track SHA OK; certs={cert_b:,} B (tot={tot_b:,} B); AST stdlib+0-float; 2/2 flags rejected ({time.time()-t0:.2f}s)")


def build_e57():
    units = ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))
    def em(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
    def ec(v):
        best = None
        for u in units:
            w = (em(u,v[0]), em(u,v[1]), em(u,v[2]))
            k = 0 if w[0]!=Z0 else (1 if w[1]!=Z0 else 2)
            if best is None or (w[k], w) > best[0]: best = ((w[k], w), w)
        return best[1]
    lib = {}
    for v in itertools.product((Z0,)+units, repeat=3):
        if v != (Z0,Z0,Z0): lib[ec(v)] = True
    rays = [tuple((2*a-b, b) for a, b in r) for r in lib]
    assert len(rays) == 57
    bases = [(i,j,k) for i in range(57) for j in range(i+1,57) if vdot(rays[i],rays[j])==Z0
             for k in range(j+1,57) if vdot(rays[i],rays[k])==Z0 and vdot(rays[j],rays[k])==Z0]
    assert len(bases) == 22
    # Exact author plane bases (needed for primal Y_a coordinates) AND independent swapped/mixed perp bases (for dual H checks!)
    axes = (((1,0),Z0,Z0), (Z0,(1,0),Z0), (Z0,Z0,(1,0)))
    planes_uv = []; planes_swapped = []
    for r in rays:
        cands = [vgcd(vcj(vcr(r, ax))) for ax in axes]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not vpar(a, b))
        assert vdot(r, u) == Z0 and vdot(r, v) == Z0
        planes_uv.append((u, v))
        # Swapped & mixed basis (v, u + v) for independent dual PSD check!
        upv = tuple(za(u[k], v[k]) for k in range(3))
        assert vdot(r, upv) == Z0 and not vpar(v, upv)
        planes_swapped.append((v, upv))

    lines_z = []; lines_inc = []
    for i in range(57):
        for j in range(i+1, 57):
            u = vgcd(vcj(vcr(rays[i], rays[j])))
            if not any(vpar(u, p) for p in lines_z):
                lines_z.append(u)
                lines_inc.append(sum(1 << k for k, rk in enumerate(rays) if vdot(u, rk) == Z0))
    assert len(lines_z) == 489

    def find_r(v):
        return next(k for k, rk in enumerate(rays) if vpar(v, rk))

    wr = ((2,0), (-1,1), (-1,-1))
    hlines = [((2,0),Z0,Z0), (Z0,(2,0),Z0), (Z0,Z0,(2,0))] + [((2,0), wr[j], wr[(b-j)%3]) for b in range(3) for j in range(3)]
    sic = []
    for i in range(3):
        for j in range(i+1, 3):
            for k in range(3):
                vv = [Z0, Z0, Z0]; vv[i] = (2,0); vv[j] = (-wr[k][0], -wr[k][1]); sic.append(tuple(vv))
    hl_i = [find_r(v) for v in hlines]; sic_i = [find_r(v) for v in sic]
    titov = [tuple([ly] + [p for p in sic_i if vdot(rays[ly], rays[p]) == Z0]) for ly in hl_i]
    assert len(titov) == 12 and all(len(t) == 4 for t in titov)

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tz = ((2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1))
    g_rp, g_bp = [], []
    for perm in itertools.permutations(range(3)):
        for a in tz:
            for b in tz:
                diag = ((2,0), a, b)
                for cjf in (False, True):
                    rp = tuple(find_r(tuple(zm(diag[perm[j]], zc(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))) for r in rays)
                    g_rp.append(rp)
                    g_bp.append(tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases))
    assert len(g_bp) == 432 and len(set(g_bp)) == 432
    return rays, bases, titov, planes_uv, planes_swapped, lines_z, lines_inc, g_rp, g_bp


def step2_e57_pair_certs():
    t0 = time.time()
    rays, bases, titov, p_uv, p_sw, lz, linc, g_rp, g_bp = build_e57()

    for fname, b_idxs, exp_aut, exp_orbs, exp_ones, exp_p, exp_alpha, exp_tri in [
        ("cert_hesse4_pair_graph_zsqrt3.json.gz", [0, 10, 12, 14], 108, 51, 1377, [17, 81], 12, 18873),
        ("cert_cabello5_pair_graph_zsqrt3.json.gz", [0, 10, 13, 18, 21], 144, 288, 31041, [3449, 6561], 9, 1076247),
    ]:
        cert = json.loads(gzip.open(TRACK / "certs" / fname, "rt", encoding="utf-8").read())
        m = len(b_idxs); nw = 3 ** m
        sgr = [bases[b] for b in b_idxs]
        used = sorted({r for s in sgr for r in s})
        um = sum(1 << r for r in used)
        loc_l = [gi for gi, inc in enumerate(linc) if bin(inc & um).count("1") >= 2]
        words = list(itertools.product(range(3), repeat=m))
        w2i = {w: i for i, w in enumerate(words)}
        wrm = [sum(1 << sgr[x][w[x]] for x in range(m)) for w in words]

        # Recompute stabilizer independently!
        bset = frozenset(b_idxs)
        smap = {frozenset(s): si for si, s in enumerate(sgr)}
        sro = [{r: o for o, r in enumerate(s)} for s in sgr]
        stab = [gi for gi in range(432) if frozenset(g_bp[gi][b] for b in b_idxs) == bset]
        assert len(stab) == exp_aut and sorted(cert["stab_g432_indices"]) == stab
        wperms = []
        for gi in stab:
            rp = g_rp[gi]
            simg = [smap[frozenset(rp[r] for r in s)] for s in sgr]
            wp = [0] * nw
            for wi, w in enumerate(words):
                nw_o = [0] * m
                for x in range(m): nw_o[simg[x]] = sro[simg[x]][rp[sgr[x][w[x]]]]
                wp[wi] = w2i[tuple(nw_o)]
            wperms.append(wp)

        J = [[-1]*nw for _ in range(nw)]
        assert len(cert["orbit_certs"]) == exp_orbs
        for oc in cert["orbit_certs"]:
            ia = w2i[tuple(oc["wa"])]; ib = w2i[tuple(oc["wb"])]; ex = oc["excludable"]
            rma, rmb = wrm[ia], wrm[ib]
            el_l = [gi for gi in loc_l if (linc[gi] & rma) and (linc[gi] & rmb)]
            el_p = [r for r in used if ((rma & rmb) >> r) & 1]
            if ex == 1:
                D = oc["D"]; assert type(D) is int and D > 0
                # Explicit 3x3 Hermitian matrix sum over Z[sqrt(-3)]!
                S = [[Z0]*3 for _ in range(3)]
                for gi, wt in oc["lines"]:
                    assert wt > 0 and gi in el_l
                    u = lz[gi]
                    for r in range(3):
                        for c in range(3):
                            p_rc = zm(u[r], zc(u[c]))
                            S[r][c] = za(S[r][c], (wt * p_rc[0], wt * p_rc[1]))
                for ri, (y0, y1, y2, y3) in oc["planes"]:
                    assert ri in el_p and y0 >= 0 and y1 >= 0 and y0*y1 >= y2*y2 + 3*y3*y3
                    u, v = p_uv[ri]
                    # Explicit B Y B^dag where B = [u, v] and Y = [[y0, y2 + y3*i*s3], [y2 - y3*i*s3, y1]]
                    Y = [[(y0, 0), (y2, y3)], [(y2, -y3), (y1, 0)]]
                    B = [u, v]
                    for r in range(3):
                        for c in range(3):
                            acc = Z0
                            for p_i in range(2):
                                for q_i in range(2):
                                    acc = za(acc, zm(B[p_i][r], zm(Y[p_i][q_i], zc(B[q_i][c]))))
                            S[r][c] = za(S[r][c], acc)
                for r in range(3):
                    for c in range(3):
                        assert S[r][c] == ((D, 0) if r == c else Z0), f"{fname}: 3x3 sum != D*I3"
            else:
                H = h9_to_mat(oc["H"])
                assert oc["H"][0] + oc["H"][1] + oc["H"][2] < 0
                for gi in el_l:
                    q = mat_quad_z3(H, lz[gi], lz[gi])
                    assert q[1] == 0 and q[0] >= 0
                for ri in el_p:
                    b0, b1 = p_sw[ri]
                    check_2x2_psd_rev_z3(H, b0, b1)
            for wp in wperms:
                u, v = wp[ia], wp[ib]
                if J[u][v] == -1: J[u][v] = ex; J[v][u] = ex
                else: assert J[u][v] == ex and J[v][u] == ex

        ones = sum(sum(row) for row in J)
        assert ones == exp_ones and all(J[i][i] == 1 for i in range(nw))
        assert all(J[i][j] in (0, 1) and J[i][j] == J[j][i] for i in range(nw) for j in range(nw))
        g = math.gcd(ones, nw * nw)
        assert [ones // g, (nw * nw) // g] == exp_p
        # Indep set
        ind = [w2i[tuple(w)] for w in cert["indep_set_words"]]
        assert len(set(ind)) == exp_alpha
        for a, b in itertools.combinations(ind, 2): assert J[a][b] == 0
        # Bob cover & triple count
        csets = []
        for bi in cert["bob_cover_indices"]:
            br = titov[bi] if cert["bob_cover_kind"] == "titov" else bases[bi]
            cs = {wi for wi, w in enumerate(words)
                  if all(any(vdot(rays[b_r], rays[sgr[x][w[x]]]) == Z0 for x in range(m)) for b_r in br)}
            for u, v in itertools.combinations(cs, 2): assert J[u][v] == 1
            csets.append(cs)
        assert len(set().union(*csets)) == nw
        tris = set()
        for cs in csets:
            for t in itertools.product(cs, repeat=3): tris.add(t)
        assert len(tris) == exp_tri
    print(f"[Step 2 PASS] Hesse-4 (51 orbs, 17/81, alpha=12, tri=18873) & Cabello-5 (288 orbs, 3449/6561, alpha=9, tri=1076247) "
          f"explicit 3x3 Q(sqrt(-3)) + swapped-perp rev-PSD ({time.time()-t0:.2f}s)")


def step3_real5_pair_cert():
    t0 = time.time()
    cert = json.loads(gzip.open(TRACK / "certs/cert_real5_pair_graph_q.json.gz", "rt", encoding="utf-8").read())
    # Cross-check rays & bases directly against followup/real-analogue-game.json!
    rjson = json.loads((ROOT / "followup/real-analogue-game.json").read_text(encoding="utf-8"))
    def canon(v):
        g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
        v = tuple(c // g for c in v)
        for c in v:
            if c != 0: return tuple(-x for x in v) if c < 0 else v
        raise AssertionError("zero")
    def icr(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

    repo_b = {frozenset(canon(tuple(it["vector"])) for it in b) for b in rjson["alice"]}
    rays = [canon(tuple(r)) for r in cert["alice_rays_int"]]
    bases = [tuple(b) for b in cert["alice_bases"]]
    assert {frozenset(rays[r] for r in b) for b in bases} == repo_b

    axes = ((1,0,0), (0,1,0), (0,0,1))
    p_uv, p_sw = [], []
    for r in rays:
        cands = [canon(icr(r, ax)) for ax in axes if icr(r, ax) != (0,0,0)]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if icr(a, b) != (0,0,0))
        p_uv.append((u, v))
        p_sw.append((v, (u[0]+v[0], u[1]+v[1], u[2]+v[2])))

    lines = []; linc = []; lmap = {}
    for i, j in itertools.combinations(range(15), 2):
        c = canon(icr(rays[i], rays[j]))
        if c not in lmap:
            lmap[c] = len(lines); lines.append(c)
            linc.append(sum(1 << k for k, rk in enumerate(rays) if sum(c[t]*rk[t] for t in range(3)) == 0))
    nl = len(lines); nw = 243
    words = list(itertools.product(range(3), repeat=5))
    w2i = {w: i for i, w in enumerate(words)}
    wrm = [sum(1 << bases[x][w[x]] for x in range(5)) for w in words]

    # Full O(3,Z) group (48 elems)
    r2i = {r: i for i, r in enumerate(rays)}
    smap = {frozenset(b): bi for bi, b in enumerate(bases)}
    sro = [{r: o for o, r in enumerate(b)} for b in bases]
    wperms = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1, 1), repeat=3):
            rp = [r2i[canon(tuple(signs[k]*r[perm[k]] for k in range(3)))] for r in rays]
            simg = [smap[frozenset(rp[r] for r in b)] for b in bases]
            wp = [0] * nw
            for wi, w in enumerate(words):
                nw_o = [0] * 5
                for x in range(5): nw_o[simg[x]] = sro[simg[x]][rp[bases[x][w[x]]]]
                wp[wi] = w2i[tuple(nw_o)]
            wperms.append(wp)
    assert len(wperms) == 48

    J = [[-1]*nw for _ in range(nw)]
    assert len(cert["orbit_certs"]) == 1332
    rng = random.Random(42)
    complex_checks = 0
    for oi, oc in enumerate(cert["orbit_certs"]):
        ia = w2i[tuple(oc["wa"])]; ib = w2i[tuple(oc["wb"])]; ex = oc["excludable"]
        rma, rmb = wrm[ia], wrm[ib]
        el_l = [gi for gi in range(nl) if (linc[gi] & rma) and (linc[gi] & rmb)]
        el_p = [r for r in range(15) if ((rma & rmb) >> r) & 1]
        if ex == 1:
            D = oc["D"]; S = [[0]*3 for _ in range(3)]
            for gi, wt in oc["lines"]:
                assert wt > 0 and gi in el_l
                u = lines[gi]
                for r in range(3):
                    for c in range(3): S[r][c] += wt * u[r] * u[c]
            for ri, (y0, y1, y2) in oc["planes"]:
                assert ri in el_p and y0 >= 0 and y1 >= 0 and y0*y1 >= y2*y2
                u, v = p_uv[ri]
                for r in range(3):
                    for c in range(3):
                        S[r][c] += y0*u[r]*u[c] + y1*v[r]*v[c] + y2*(u[r]*v[c] + v[r]*u[c])
            for r in range(3):
                for c in range(3): assert S[r][c] == (D if r == c else 0)
        else:
            h = oc["H"]
            H = [[h[0], h[3], h[4]], [h[3], h[1], h[5]], [h[4], h[5], h[2]]]
            assert h[0] + h[1] + h[2] < 0
            for gi in el_l:
                u = lines[gi]
                assert sum(u[r]*H[r][c]*u[c] for r in range(3) for c in range(3)) >= 0
            for ri in el_p:
                b0, b1 = p_sw[ri]
                q11 = sum(b1[r]*H[r][c]*b1[c] for r in range(3) for c in range(3))
                q00 = sum(b0[r]*H[r][c]*b0[c] for r in range(3) for c in range(3))
                q01 = sum(b0[r]*H[r][c]*b1[c] for r in range(3) for c in range(3))
                assert q11 >= 0 and q00 >= 0 and q00*q11 >= q01*q01
            # Spot-check complex vector u_C in r^perp -> u_C^dag H u_C >= 0 (real-part projection sanity)
            if el_p and complex_checks < 200:
                b0, b1 = p_sw[el_p[0]]
                z0 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
                z1 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
                uc = [z0*b0[k] + z1*b1[k] for k in range(3)]
                qv = sum(uc[r].conjugate()*H[r][c]*uc[c] for r in range(3) for c in range(3))
                assert qv.real >= -1e-9 and abs(qv.imag) < 1e-9
                complex_checks += 1
        for wp in wperms:
            u, v = wp[ia], wp[ib]
            if J[u][v] == -1: J[u][v] = ex; J[v][u] = ex
            else: assert J[u][v] == ex and J[v][u] == ex

    ones = sum(sum(row) for row in J)
    assert ones == 45777 and [ones // math.gcd(ones, nw*nw), (nw*nw) // math.gcd(ones, nw*nw)] == [15259, 19683]
    # 10-word indep set
    ind = [w2i[tuple(w)] for w in cert["indep_set_words"]]
    assert len(set(ind)) == 10 and all(J[a][b] == 0 for a, b in itertools.combinations(ind, 2))
    # Fractional 10-clique cover
    D_fc = cert["frac_clique_cover_denom"]
    assert cert["frac_clique_cover_total"] == 10 * D_fc
    cov = [0] * nw; wsum = 0
    for it in cert["frac_clique_cover_orbit_reps"]:
        wt = it["weight"]; vs = [w2i[tuple(w)] for w in it["words"]]
        assert wt > 0 and len(set(vs)) == len(vs)
        for a, b in itertools.combinations(vs, 2): assert J[a][b] == 1
        wsum += wt
        for wp in wperms:
            for v in vs: cov[wp[v]] += wt
    assert wsum == 10 * D_fc and all(c >= 48 * D_fc for c in cov)

    print(f"[Step 3 PASS] Real-5 (1,332 orbs == followup/real-analogue-game.json, 15259/19683, alpha=chi_f=10 < 10.5 < 11, "
          f"{complex_checks} complex-POVM checks) ({time.time()-t0:.2f}s)")


def step4_reconcile_and_tampers():
    t0 = time.time()
    summ = json.loads((TRACK / "results/pair_bound_summary.json").read_text(encoding="utf-8"))
    ce = summ["certified_exact"]
    assert ce["hesse4"]["P_joint_exact"] == [17, 81] and ce["hesse4"]["alpha_J"] == 12
    assert ce["cabello5"]["P_joint_exact"] == [3449, 6561] and ce["cabello5"]["alpha_J"] == 9
    assert ce["real5"]["P_joint_exact"] == [15259, 19683] and ce["real5"]["alpha_J"] == 10 and ce["real5"]["chi_f_barJ"] == 10

    env_c = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    def run_tamper(nm, fn):
        tmp = Path(tempfile.mkdtemp(prefix=f"r9_pb_{nm}_"))
        try:
            dst = tmp / "pair_bound"
            shutil.copytree(TRACK, dst)
            fn(dst)
            r = subprocess.run([PY, "-B", str(dst / "verify_pair_bound_r9.py")], env=env_c, capture_output=True)
            assert r.returncode != 0, f"Hostile tamper {nm} NOT rejected!"
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

    def mut_gz(dst, rel, fn):
        p = dst / rel
        d = json.loads(gzip.open(p, "rt", encoding="utf-8").read())
        fn(d)
        with gzip.open(p, "wt", encoding="utf-8") as fh: json.dump(d, fh)

    def mut_js(dst, rel, fn):
        p = dst / rel
        d = json.loads(p.read_text(encoding="utf-8"))
        fn(d)
        p.write_text(json.dumps(d), encoding="utf-8")

    tampers = [
        ("h4_bad_D", lambda d: mut_gz(d, "certs/cert_hesse4_pair_graph_zsqrt3.json.gz",
                                      lambda c: next(o for o in c["orbit_certs"] if o["excludable"]==1).__setitem__("D", 999999))),
        ("h4_bad_H", lambda d: mut_gz(d, "certs/cert_hesse4_pair_graph_zsqrt3.json.gz",
                                      lambda c: next(o for o in c["orbit_certs"] if o["excludable"]==0)["H"].__setitem__(0, 100000))),
        ("h4_drop_orb", lambda d: mut_gz(d, "certs/cert_hesse4_pair_graph_zsqrt3.json.gz",
                                         lambda c: (c["orbit_certs"].pop(), c.__setitem__("n_pair_orbits", c["n_pair_orbits"]-1)))),
        ("h4_float_cert", lambda d: gzip.open(d / "certs/cert_hesse4_pair_graph_zsqrt3.json.gz", "wt", encoding="utf-8").write('{"a": 1.5}')),
        ("h4_dup_key", lambda d: gzip.open(d / "certs/cert_hesse4_pair_graph_zsqrt3.json.gz", "wt", encoding="utf-8").write('{"a": 1, "a": 2}')),
        ("c5_bad_tri", lambda d: mut_gz(d, "certs/cert_cabello5_pair_graph_zsqrt3.json.gz",
                                        lambda c: c.__setitem__("bob_union_triple_hits", c["bob_union_triple_hits"] - 1))),
        ("c5_bad_stab", lambda d: mut_gz(d, "certs/cert_cabello5_pair_graph_zsqrt3.json.gz",
                                         lambda c: c["stab_g432_indices"].pop())),
        ("r5_bad_fc_tot", lambda d: mut_gz(d, "certs/cert_real5_pair_graph_q.json.gz",
                                           lambda c: c.__setitem__("frac_clique_cover_total", 9))),
        ("r5_undercov", lambda d: mut_gz(d, "certs/cert_real5_pair_graph_q.json.gz",
                                         lambda c: c["frac_clique_cover_orbit_reps"][0]["words"].pop())),
        ("r5_bad_plane_psd", lambda d: mut_gz(d, "certs/cert_real5_pair_graph_q.json.gz",
                                              lambda c: next(o for o in c["orbit_certs"] if o["excludable"]==1 and o["planes"])["planes"][0][1].__setitem__(0, -1))),
        ("summ_drift", lambda d: mut_js(d, "results/pair_bound_summary.json",
                                        lambda s: s["certified_exact"]["real5"].__setitem__("alpha_J", 11))),
        ("summ_nan", lambda d: (d / "results/pair_bound_summary.json").write_text('{"x": NaN}', encoding="utf-8")),
    ]
    for nm, fn in tampers:
        run_tamper(nm, fn)
    print(f"[Step 4 PASS] Summary reconciled & {len(tampers)}/{len(tampers)} hostile CLI disk tampers REJECTED ({time.time()-t0:.2f}s)")


def main():
    t0 = time.time()
    print("=== Independent Hostile Skeptic Audit: round9/pair_bound/ ===")
    step1_baseline()
    step2_e57_pair_certs()
    step3_real5_pair_cert()
    step4_reconcile_and_tampers()
    print(f"=== AUDIT PASSED (round9/pair_bound/) in {time.time()-t0:.2f}s ===")


if __name__ == "__main__":
    main()
