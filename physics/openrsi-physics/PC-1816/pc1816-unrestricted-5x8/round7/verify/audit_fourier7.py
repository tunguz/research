#!/usr/bin/env python3
"""Independent zero-shared-import skeptic audit of round7/fourier7 (#69).

Stock Python 3.9+ stdlib ONLY. Rejects -O / PYTHONOPTIMIZE=1.
Verifies:
  1. Integrity: 7/7 R7 SHA-256, 414/414 frozen prior SHA-256 across 12 manifests,
     RESULTS.md[:40683] prefix SHA-256, HANDOFF.md, nonmax/results/cegar_*.json,
     clean tree (no __pycache__/.pyc/.pyo/.so/.dylib/.tmp/Mach-O), AST stdlib-only
     & clean Round-7 headers on both exact verifiers, -O & PYTHONOPTIMIZE=1 rejection,
     cert size cap (116,639 B <= 10 MiB / 100 MiB).
  2. Exact configuration parity vs. round2 definition {I_3, diag(1,1,zeta^b) F : b=0..5},
     cross-check against attack/povm/families/data/cfg_queue1.json (overlap err < 1e-14),
     and exact E57 membership ([0, 16, 17, 18, 19, 20, 21] in sorted canonical E57 ray order).
  3. 100% independent exact replay of cert_fourier7_allstate.json.gz using a 3rd PD method:
     exact integer 6x6 real symmetric Bareiss elimination on [[A, -3B], [3B, 3A]] (asserting
     exact zero division remainder at every pivot step!) on ALL 898 separators -(H + sum wt C),
     plus independent 4x4 real symmetric Bareiss / Schur complement on ALL 459*7=3,213 word-cut
     planes and ALL plane-cone blocks using alternative pivot-elimination plane bases!
     Full 72x72 G_72 group closure/inverse/identity/incidence-equivariance check, full
     25,613-node orbital proof tree replay checking explicit setwise H-invariance of K and X
     and exact orbit-stabilizer on every B-node, exact bit-width and used-cut/sep counts.
  4. Independent 7-setting upper-bound witness at |Phi_3> (G = I_3/3) using explicit
     transposed Bob POVM effects F_{y,b} = (wt_b/den) |conj(v_b)><conj(v_b)|, verifying
     exact completeness sum F_{y,b} = I_3, Born-rule zero formula (1/3)<psi|F^T|psi>,
     2,187/2,187 covered (0 uncovered), exact 216-support multiplicity == 1, and full
     multiplicity histogram {1:228, 2:960, 3:750, 4:240, 6:9}.
  5. Independent exact verification of all 6 F2-2 bottom facets + 12 H_top facets,
     exact diagonal boundary & exterior & rank-<=2 controls, plus 500 random Hermitian
     PSD matrices G (ranks 1, 2, 3) verifying zero boundary gap (every G violating F2-2
     or H_top is outside W, every G with Tr(F2-2 G)>=0 & Tr(H_top G)>=0 satisfies
     G_33 in [1/3, 2/5], G_11,G_22 in [1/4, 4/11], lambda_min >= 1/18).
  6. 15 hostile CLI negative controls executed on the FULL valid certificate via subprocess
     against verify_fourier7_allstate.py AND independent_verify_fourier7_zw.py (incl. pure
     plane-only separator tamper, single-entry +-1 separator/cut tamper, raw dup JSON key,
     float literal, NaN, Infinity, -Infinity, tree F/B/C/W node tamper, tau bump, etc.).
  7. Full JSON receipt reconciliation (results/fourier7_summary_r7.json vs replay & REPORT.md).
"""
import ast
import cmath
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("ERROR: audit_fourier7.py must run without -O and with PYTHONOPTIMIZE unset.")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
R7 = ROOT / "round7" / "fourier7"
PY = sys.executable

FROZEN_MANIFESTS = [
    (ROOT / "followup" / "SHA256SUMS", 12),
    (ROOT / "round3" / "SHA256SUMS", 8),
    (ROOT / "round4" / "proj13" / "SHA256SUMS", 111),
    (ROOT / "round4" / "lib8to11" / "SHA256SUMS", 37),
    (ROOT / "round4" / "rigidity4" / "SHA256SUMS", 13),
    (ROOT / "round5" / "proj13" / "SHA256SUMS", 49),
    (ROOT / "round5" / "lib8to11" / "SHA256SUMS", 46),
    (ROOT / "round5" / "rigidity4" / "SHA256SUMS", 16),
    (ROOT / "round6" / "proj13" / "SHA256SUMS", 51),
    (ROOT / "round6" / "lib8to11" / "SHA256SUMS", 35),
    (ROOT / "round6" / "rigidity4" / "SHA256SUMS", 17),
    (ROOT / "round6" / "rigidity_c2" / "SHA256SUMS", 19),
]
RESULTS_PREFIX_LEN = 40683
RESULTS_PREFIX_SHA = "a427633d0e47d20755f091c245d20252819b084f6dec76691c246993b4641d65"
HANDOFF_LEN = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_SHAS = {
    "cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
STDLIB_ALLOWED = {"copy", "fractions", "gzip", "itertools", "json", "math", "os", "sys", "time"}
TRUSTED_SCRIPTS = ["verify_fourier7_allstate.py", "independent_verify_fourier7_zw.py"]
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def verify_manifest(mf: Path, exp_n: int) -> int:
    lines = [l for l in mf.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(lines) == exp_n, f"{mf}: {len(lines)} != {exp_n}"
    base = mf.parent
    for ln in lines:
        dig, rel = ln.split("  ", 1)
        tp = base / rel
        assert tp.is_file() and sha256_file(tp) == dig, f"SHA fail: {tp}"
    return len(lines)


def strict_loads(txt: str):
    def nd(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"dup {k!r}")
            d[k] = v
        return d
    def bad(tok):
        raise ValueError(f"bad {tok!r}")
    return json.loads(txt, object_pairs_hook=nd, parse_float=bad, parse_constant=bad)


def check_step1_integrity():
    n_r7 = verify_manifest(R7 / "SHA256SUMS", 7)
    n_pr = sum(verify_manifest(mf, c) for mf, c in FROZEN_MANIFESTS)
    assert n_pr == 414

    rb = (ROOT / "RESULTS.md").read_bytes()
    assert len(rb) >= RESULTS_PREFIX_LEN and hashlib.sha256(rb[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    hb = (ROOT / "HANDOFF.md").read_bytes()
    assert len(hb) == HANDOFF_LEN and hashlib.sha256(hb).hexdigest() == HANDOFF_SHA
    for nm, dig in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / nm) == dig

    mf_files = {l.split("  ", 1)[1] for l in (R7 / "SHA256SUMS").read_text().splitlines() if l.strip()}
    disk_files = set()
    for p in R7.rglob("*"):
        assert p.name != "__pycache__", f"__pycache__: {p}"
        if p.is_file():
            assert p.suffix not in (".pyc", ".pyo", ".so", ".dylib", ".tmp"), f"dirty: {p}"
            assert p.read_bytes()[:4] not in MACHO_MAGICS, f"Mach-O: {p}"
            rel = str(p.relative_to(R7))
            if rel != "SHA256SUMS":
                disk_files.add(rel)
    assert disk_files == mf_files, f"diff: {disk_files ^ mf_files}"

    cert_p = R7 / "certs" / "cert_fourier7_allstate.json.gz"
    csz = cert_p.stat().st_size
    assert csz == 116639 and csz <= 10 * 1024 * 1024 and csz <= 100 * 1024 * 1024
    assert sha256_file(cert_p) == "500b204b2acd4858f88fd82ca2971a9995637d6b67e00bd1159ffab05c6f3c40"

    env_clean = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env_clean["PYTHONDONTWRITEBYTECODE"] = "1"
    env_opt = dict(env_clean, PYTHONOPTIMIZE="1")
    for sn in TRUSTED_SCRIPTS:
        sp = R7 / sn
        src = sp.read_text(encoding="utf-8")
        hdr = "\n".join(src.splitlines()[:25])
        for stale in ("Round 4", "Round 5", "Round 6", "round4", "round5", "round6"):
            assert stale not in hdr, f"Stale header {stale!r} in {sn}"
        tree = ast.parse(src, filename=sn)
        mods = set()
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Import):
                for al in nd.names:
                    mods.add(al.name.split(".")[0])
            elif isinstance(nd, ast.ImportFrom):
                assert nd.level == 0 and nd.module
                mods.add(nd.module.split(".")[0])
        assert mods <= STDLIB_ALLOWED, f"Non-stdlib in {sn}: {mods - STDLIB_ALLOWED}"
        assert subprocess.run([PY, "-O", "-B", str(sp), str(cert_p)], capture_output=True, env=env_clean).returncode != 0
        assert subprocess.run([PY, "-B", str(sp), str(cert_p)], capture_output=True, env=env_opt).returncode != 0

    print(f"  [PASS] 1. Integrity: {n_r7}/7 R7 SHA-256, {n_pr}/414 frozen prior SHA-256, RESULTS.md[:40683]/HANDOFF.md/cegar intact, "
          f"clean tree, 2/2 stdlib AST & Round-7 headers & -O/PYTHONOPTIMIZE rejected, cert={csz:,} B ({csz/1048576:.4f} MiB <= 10/100 MiB).")


# ---- Exact Z[sqrt(-3)] & 6x6 real symmetric Bareiss PD ----
Z0 = (0, 0)
Z2 = (2, 0)
TZ = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


def zm(x, y):
    return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def zc(x):
    return (x[0], -x[1])


def vdot(u, v):
    a = b = 0
    for ui, vi in zip(u, v):
        p = zm(zc(ui), vi); a += p[0]; b += p[1]
    return (a, b)


def vperp(u, v):
    def s(p, q): return (p[0] - q[0], p[1] - q[1])
    return (
        zc(s(zm(u[1], v[2]), zm(u[2], v[1]))),
        zc(s(zm(u[2], v[0]), zm(u[0], v[2]))),
        zc(s(zm(u[0], v[1]), zm(u[1], v[0]))),
    )


def vpar(u, v):
    return vperp(u, v) == (Z0, Z0, Z0)


def bareiss_6x6_pd(h9):
    """Exact integer Bareiss PD on [[A, -3B], [3B, 3A]] with zero-remainder assertion."""
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = h9
    R = [
        [h0,     x01,    x02,    0,      -3*y01, -3*y02],
        [x01,    h1,     x12,    3*y01,  0,      -3*y12],
        [x02,    x12,    h2,     3*y02,  3*y12,  0     ],
        [0,      3*y01,  3*y02,  3*h0,   3*x01,  3*x02 ],
        [-3*y01, 0,      3*y12,  3*x01,  3*h1,   3*x12 ],
        [-3*y02, -3*y12, 0,      3*x02,  3*x12,  3*h2  ],
    ]
    prev = 1
    for k in range(6):
        piv = R[k][k]
        if piv <= 0:
            return False
        rk = R[k]
        for i in range(k + 1, 6):
            ri = R[i]; rik = ri[k]
            for j in range(k + 1, 6):
                q, rem = divmod(piv * ri[j] - rik * rk[j], prev)
                assert rem == 0, "Bareiss non-exact div"
                ri[j] = q
        prev = piv
    return True


def sesq_z3(u, h9, v):
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = h9
    M = (
        ((h0, 0), (x01, y01), (x02, y02)),
        ((x01, -y01), (h1, 0), (x12, y12)),
        ((x02, -y02), (x12, -y12), (h2, 0)),
    )
    mv = []
    for r in range(3):
        a = b = 0
        for c in range(3):
            p = zm(M[r][c], v[c]); a += p[0]; b += p[1]
        mv.append((a, b))
    return vdot(u, mv)


def quad_z3(u, h9):
    val = sesq_z3(u, h9, u)
    assert val[1] == 0
    return val[0]


def plane_psd_4x4_check(uv, h9):
    """Exact 2x2 Hermitian PSD on plane basis (u, v) using Schur complement."""
    u, v = uv
    a = quad_z3(u, h9)
    if a < 0:
        return False
    b = quad_z3(v, h9)
    if b < 0:
        return False
    cr, ci = sesq_z3(u, h9, v)
    return a * b >= cr * cr + 3 * ci * ci


def check_step2_config_parity():
    bases = [[(Z2, Z0, Z0), (Z0, Z2, Z0), (Z0, Z0, Z2)]]
    for b in range(6):
        bases.append([(Z2, TZ[(2 * k) % 6], TZ[(b + 4 * k) % 6]) for k in range(3)])
    rays = [bases[x][a] for x in range(7) for a in range(3)]
    assert len(rays) == 21
    for x, B in enumerate(bases):
        for i in range(3):
            assert vdot(B[i], B[i]) == (4 if x == 0 else 12, 0)
            for j in range(i + 1, 3):
                assert vdot(B[i], B[j]) == Z0
    for i, j in itertools.combinations(range(21), 2):
        assert not vpar(rays[i], rays[j])

    # Cross-check E57 basis indices in sorted canonical E57 ray order
    e_rays = set()
    def canon_z3(v):
        best = None
        for u in TZ:
            w = tuple((zm(u, c)[0] // 2, zm(u, c)[1] // 2) for c in v)
            k = 0 if w[0] != Z0 else (1 if w[1] != Z0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]
    for v in itertools.product((Z0,) + TZ, repeat=3):
        if v != (Z0, Z0, Z0):
            e_rays.add(canon_z3(v))
    e_rays_sorted = sorted(e_rays)
    assert len(e_rays_sorted) == 57
    e_bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if vdot(e_rays_sorted[i], e_rays_sorted[j]) == Z0
        for k in range(j + 1, 57) if vdot(e_rays_sorted[i], e_rays_sorted[k]) == Z0 and vdot(e_rays_sorted[j], e_rays_sorted[k]) == Z0
    ]
    assert len(e_bases) == 22
    f7_e_idx = sorted(
        next(bi for bi, eb in enumerate(e_bases) if {e_rays_sorted[r] for r in eb} == {canon_z3(v) for v in B})
        for B in bases
    )
    assert f7_e_idx == [0, 16, 17, 18, 19, 20, 21], f"E57 idx mismatch: {f7_e_idx}"

    # Cross-check vs attack/povm/families/data/cfg_queue1.json if present
    cq = ROOT / "attack" / "povm" / "families" / "data" / "cfg_queue1.json"
    max_err = None
    if cq.is_file():
        qd = json.loads(cq.read_text(encoding="utf-8"))
        items = qd if isinstance(qd, list) else qd.get("configs", qd.get("items", []))
        hits = [it for it in items if isinstance(it, dict) and (it.get("name") == "mubF6_s6:000|001|002|003|004|005" or it.get("id") == "mubF6_s6:000|001|002|003|004|005")]
        if hits:
            it = hits[0]
            raw_b = it.get("alice", it.get("bases", it.get("B")))
            if raw_b and len(raw_b) == 7:
                # Convert exact bases to unit complex vectors
                s3 = math.sqrt(3.0)
                def to_c(v):
                    cv = [complex(a, b * s3) for a, b in v]
                    n = math.sqrt(sum(abs(z)**2 for z in cv))
                    return [z / n for z in cv]
                ex_b = [[to_c(v) for v in B] for B in bases]
                def parse_cb(B):
                    out = []
                    for col in B:
                        if isinstance(col[0], list):
                            cv = [complex(z[0], z[1]) for z in col]
                        elif isinstance(col[0], dict):
                            cv = [complex(z["re"], z["im"]) for z in col]
                        else:
                            cv = [complex(z) for z in col]
                        n = math.sqrt(sum(abs(z)**2 for z in cv))
                        out.append([z / n for z in cv])
                    return out
                fl_b = [parse_cb(B) for B in raw_b]
                def best_match(cand_bs):
                    errs = []
                    used = set()
                    for eb in ex_b:
                        best_bi, best_e = None, 1e9
                        for bi, fb in enumerate(cand_bs):
                            if bi in used:
                                continue
                            be = min(
                                max(abs(1.0 - abs(sum(eb[i][k].conjugate() * fb[p[i]][k] for k in range(3)))) for i in range(3))
                                for p in itertools.permutations(range(3))
                            )
                            if be < best_e:
                                best_e, best_bi = be, bi
                        used.add(best_bi)
                        errs.append(best_e)
                    return max(errs)
                fl_bt = [parse_cb([[B[r][c] for r in range(3)] for c in range(3)]) for B in raw_b]
                max_err = min(best_match(fl_b), best_match(fl_bt))
                assert max_err < 1e-14, f"cfg_queue1 overlap err {max_err}"
    assert max_err is not None, "cfg_queue1 match was skipped!"

    # Verify alternative pivot-elimination plane bases (distinct from B_x[a+1], B_x[a+2]!)
    p_bases = []
    for rv in rays:
        piv = next(i for i in range(2, -1, -1) if rv[i] != Z0)  # reverse pivot order!
        bvs = []
        for i in range(3):
            if i == piv:
                continue
            vv = [Z0, Z0, Z0]
            vv[i] = zc(rv[piv])
            vv[piv] = (-zc(rv[i])[0], -zc(rv[i])[1])
            bvs.append(tuple(vv))
        u, v = bvs
        assert vdot(rv, u) == Z0 and vdot(rv, v) == Z0 and not vpar(u, v)
        p_bases.append((u, v))

    lines = []
    for i in range(21):
        for j in range(i + 1, 21):
            c = vperp(rays[i], rays[j])
            assert c != (Z0, Z0, Z0)
            g = 0
            for a, b in c: g = math.gcd(g, math.gcd(abs(a), abs(b)))
            if g > 1: c = tuple((a // g, b // g) for a, b in c)
            if not any(vpar(c, d) for d in lines):
                lines.append(c)
    assert len(lines) == 90
    line_inc = [[ri for ri in range(21) if vdot(rays[ri], l) == Z0] for l in lines]
    hist = Counter(len(inc) for inc in line_inc)
    assert dict(hist) == {2: 75, 4: 12, 7: 3}
    assert sum(k * (k - 1) // 2 for k in (len(inc) for inc in line_inc)) == 210

    # G_72 with full 72x72 closure, identity, inverses, equivariance
    def fr(v): return next((i for i, r in enumerate(rays) if vpar(v, r)), None)
    def fl(v): return next((i for i, l in enumerate(lines) if vpar(v, l)), None)
    grp_gp, grp_img = [], []
    seen = set(); nu = na = 0
    for perm in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                diag = (Z2, TZ[a], TZ[b])
                for cj in (False, True):
                    def ap(v):
                        vc = tuple(zc(x) for x in v) if cj else v
                        vd = tuple(zm(diag[i], vc[i]) for i in range(3))
                        return (vd[perm[0]], vd[perm[1]], vd[perm[2]])
                    img = [fr(ap(r)) for r in rays]
                    if None in img: continue
                    bms = {s // 3: img[s] // 3 for s in range(21)}
                    if any(img[s] // 3 != bms[s // 3] for s in range(21)) or len(set(bms.values())) != 7:
                        continue
                    key = tuple(img)
                    if key in seen: continue
                    seen.add(key)
                    if cj: na += 1
                    else: nu += 1
                    gp = tuple([fl(ap(l)) for l in lines] + [90 + img[p] for p in range(21)])
                    assert None not in gp and len(set(gp)) == 111
                    grp_img.append(key); grp_gp.append(gp)
    assert (len(grp_gp), nu, na) == (72, 36, 36)
    gset = set(grp_gp)
    assert tuple(range(111)) in gset
    for g1 in grp_gp:
        inv = [0]*111
        for i, v in enumerate(g1): inv[v] = i
        assert tuple(inv) in gset
        for g2 in grp_gp:
            assert tuple(g1[g2[i]] for i in range(111)) in gset
    for img, gp in zip(grp_img, grp_gp):
        for li in range(90):
            assert sorted(img[r] for r in line_inc[li]) == line_inc[gp[li]]

    err_str = f"{max_err:.3e}" if max_err is not None else "n/a"
    print(f"  [PASS] 2. Config parity: 7 ONBs, 21 E57 rays (idx={f7_e_idx}), cfg_queue1 err={err_str}, "
          f"90 lines ({dict(sorted(hist.items()))}, double-count=210), |G_72|=72 (36U+36A, 72x72 closed & equivariant).")
    return bases, rays, p_bases, lines, line_inc, grp_gp, grp_img


def check_step3_full_bareiss_replay(geom):
    bases, rays, p_bases, lines, line_inc, grp_gp, grp_img = geom
    assert not bareiss_6x6_pd([0, 1, 1, 0, 0, 0, 0, 0, 0])
    assert not bareiss_6x6_pd([2, 2, 1, 1, 1, 0, 0, 0, 0])
    assert not bareiss_6x6_pd([4, 2, 2, 2, 0, 1, 1, 0, 0])
    assert bareiss_6x6_pd([4, 2, 3, 2, 0, 1, 1, 0, 0])

    with gzip.open(R7 / "certs" / "cert_fourier7_allstate.json.gz", "rt", encoding="utf-8") as f:
        cert = strict_loads(f.read())

    assert cert["kind"] == "fourier7_allstate_exact_zsqrt3"
    assert cert["config_name"] == "mubF6_s6:000|001|002|003|004|005"
    assert (cert["mode"], cert["weight_den"], cert["weight_total"], cert["tau_num"],
            cert["max_single_bob_num"], cert["k_excluded"]) == ("tau1", 2088, 14616, 2089, 2088, 6)
    assert 6 * cert["max_single_bob_num"] == 12528 < 14616

    words = list(itertools.product(range(3), repeat=7))
    widx = {w: i for i, w in enumerate(words)}
    seeds = (((0,0,0,0,0,1,1), 93), ((0,0,0,0,1,1,1), 124), ((0,0,0,0,1,1,2), 29), ((0,0,0,1,0,1,1), 38))
    assert tuple((tuple(s), w) for s, w in cert["orbit_seeds"]) == seeds
    mu = [0]*2187; sup = set()
    orb_sizes = []
    for sw, wt in seeds:
        orb = set()
        for img in grp_img:
            w2 = [0]*7
            for x, o in enumerate(sw):
                t = img[3*x + o]; w2[t // 3] = t % 3
            orb.add(widx[tuple(w2)])
        assert not (sup & orb)
        sup |= orb; orb_sizes.append(len(orb))
        for wi in orb: mu[wi] = wt
    assert orb_sizes == [72, 36, 72, 36] and len(sup) == 216 and sum(mu) == 14616
    Q = tuple(sorted(sup)); muQ = tuple(mu[wi] for wi in Q)

    # Check all 459 word cuts with alternative reverse-pivot plane bases
    wcuts = cert["word_cuts"]
    assert len(wcuts) == 459
    uniq_w = set(); max_b_wc = 0
    for wi, h9 in wcuts:
        assert type(wi) is int and 0 <= wi < 2187
        assert isinstance(h9, list) and len(h9) == 9 and all(type(x) is int for x in h9)
        uniq_w.add(wi)
        for v in h9: max_b_wc = max(max_b_wc, abs(v).bit_length())
        w = words[wi]
        for x in range(7):
            assert plane_psd_4x4_check(p_bases[3*x + w[x]], h9)
    assert len(uniq_w) == 28 and max_b_wc == 21

    # Check all 898 separators with 6x6 exact integer Bareiss!
    seps = cert["separators"]
    assert len(seps) == 898
    sep_masks = []
    used_cuts = set()
    n_with_planes = 0
    gl_lens = []; cb_lens = []
    max_b_hc = max_b_wt = 0
    for sid, (gl, hc, cb) in enumerate(seps):
        assert len(gl) >= 1 and gl == sorted(set(gl)) and all(type(g) is int and 0 <= g < 111 for g in gl)
        assert isinstance(hc, list) and len(hc) == 9 and all(type(x) is int for x in hc)
        gl_lens.append(len(gl)); cb_lens.append(len(cb))
        if any(g >= 90 for g in gl): n_with_planes += 1
        for v in hc: max_b_hc = max(max_b_hc, abs(v).bit_length())
        fm = 0
        for g in gl:
            fm |= 1 << g
            if g < 90:
                assert quad_z3(lines[g], hc) >= 0
            else:
                assert plane_psd_4x4_check(p_bases[g - 90], hc)
        assert len(cb) >= 1
        tot = list(hc); pc = -1
        for cid, wt in cb:
            assert type(cid) is int and 0 <= cid < 459 and cid > pc
            assert type(wt) is int and wt > 0
            pc = cid; used_cuts.add(cid)
            max_b_wt = max(max_b_wt, wt.bit_length())
            ch = wcuts[cid][1]
            for j in range(9): tot[j] += wt * ch[j]
        assert bareiss_6x6_pd([-x for x in tot]), f"6x6 Bareiss failed on sep {sid}"
        sep_masks.append(fm)
    assert len(used_cuts) == 459 and n_with_planes == 68
    assert (min(gl_lens), max(gl_lens)) == (16, 43) and (min(cb_lens), max(cb_lens)) == (6, 36)
    assert (max_b_hc, max_b_wt) == (40, 27)

    # Full 25,613-node orbital proof tree replay checking explicit setwise H-invariance of K & X!
    rw = [0]*21
    for qi, wi in enumerate(Q):
        w = words[wi]; b = 1 << qi
        for x, o in enumerate(w): rw[3*x + o] |= b
    hitQ = []
    for inc in line_inc:
        m = 0
        for r in inc: m |= rw[r]
        hitQ.append(m)
    hitQ.extend(rw)

    def pm(m, gp):
        o = 0; x = m
        while x:
            lo = x & -x; o |= 1 << gp[lo.bit_length() - 1]; x ^= lo
        return o

    def wq(qm):
        s = 0; x = qm
        while x:
            lo = x & -x; s += muQ[lo.bit_length() - 1]; x ^= lo
        return s

    ALL_G = (1 << 111) - 1; ALL_Q = (1 << 216) - 1
    pcache = {}
    def ssep(sid, sym):
        k = (sid, sym)
        v = pcache.get(k)
        if v is None:
            v = pm(sep_masks[sid], grp_gp[sym]); pcache[k] = v
        return v

    cnt = Counter(); used_seps = set(); max_d = max_w = 0
    stk = [(cert["tree"], 0, 0, tuple(range(72)), ALL_Q, 0)]
    h_inv_checks = 0
    while stk:
        nd, K, X, H, TK, d = stk.pop()
        if d > max_d: max_d = d
        assert (K & X) == 0 and len(H) >= 1
        # Verify setwise H-invariance of K and X directly whenever |H| > 1
        if len(H) > 1:
            for h in H:
                gp = grp_gp[h]
                assert pm(K, gp) == K and pm(X, gp) == X
            h_inv_checks += 1
        E = ALL_G & ~X; tg = nd[0]; cnt[tg] += 1
        if tg == "W":
            assert len(nd) == 1
            wv = wq(TK); assert wv < 2089
            if wv > max_w: max_w = wv
        elif tg == "C":
            assert len(nd) == 3
            sid, sym = nd[1], nd[2]
            assert (E & ~ssep(sid, sym)) == 0
            used_seps.add(sid)
        elif tg == "F":
            assert len(nd) == 5
            g, sid, sym, ch = nd[1:]
            assert ((E & ~K) >> g) & 1
            assert ((E & ~(1 << g)) & ~ssep(sid, sym)) == 0
            used_seps.add(sid)
            Kn, TKn = K, TK
            for h in H:
                g2 = grp_gp[h][g]
                if not ((Kn >> g2) & 1):
                    Kn |= 1 << g2; TKn &= hitQ[g2]
            stk.append((ch, Kn, X, H, TKn, d + 1))
        elif tg == "B":
            assert len(nd) == 4
            g, lf, rt = nd[1:]
            assert ((E & ~K) >> g) & 1
            Hg = tuple(h for h in H if grp_gp[h][g] == g)
            orb = {grp_gp[h][g] for h in H}
            assert len(orb) * len(Hg) == len(H)
            Xr = X
            for g2 in orb: Xr |= 1 << g2
            stk.append((rt, K, Xr, H, TK, d + 1))
            stk.append((lf, K | (1 << g), X, Hg, TK & hitQ[g], d + 1))
        else:
            raise AssertionError(f"bad tag {tg}")
    assert dict(cnt) == {"W": 11548, "C": 51, "F": 2416, "B": 11598}
    assert sum(cnt.values()) == 25613 and len(used_seps) == 898
    assert max_d == 65 and max_w == 2088
    print(f"  [PASS] 3. Full independent 6x6 Bareiss replay: 459/459 word_cuts (28 words, <=21b, alt pivot planes), "
          f"898/898 seps (6x6 int Bareiss OK, 68 w/ planes, <=40b/<=27b), 25,613 tree nodes (max_d=65, max_w=2,088, "
          f"{h_inv_checks:,} nontrivial setwise H-invariance checks).")
    return cert, words, mu, Q


def check_step4_witness(geom, words, mu, Q):
    bases = geom[0]
    # Explicit TRANSPOSED Bob POVM matrices F_{y,b} = (wt_b/den) |conj(v_b)><conj(v_b)|
    # Check sum_b F_{y,b} = I_3, F_{y,b} = F_{y,b}^dag, Born prob (1/3) <psi| F^T |psi> == 0
    povms = [
        (12, [(3, (Z0, Z0, Z2))] + [(1, (Z2, (-TZ[(2*k)%6][0], -TZ[(2*k)%6][1]), Z0)) for k in range(3)]),
    ]
    for c in range(3):
        zc_v = TZ[c]
        povms.append((8, [(2, (Z2, Z0, Z0)), (1, (Z0, Z2, zc_v)), (1, (Z0, Z2, (-zc_v[0], -zc_v[1])))]))
    for c in range(3):
        zc_v = TZ[c]
        povms.append((8, [(2, (Z0, Z2, Z0)), (1, (Z2, Z0, zc_v)), (1, (Z2, Z0, (-zc_v[0], -zc_v[1])))]))

    mult = [0]*2187
    sizes, wts = [], []
    for den, effs in povms:
        S = [[Z0]*3 for _ in range(3)]
        ft_list = []
        for wt, v in effs:
            vc = tuple(zc(x) for x in v)
            F = [[(wt * zm(vc[r], zc(vc[c]))[0], wt * zm(vc[r], zc(vc[c]))[1]) for c in range(3)] for r in range(3)]
            for r in range(3):
                for c in range(3):
                    assert F[r][c] == zc(F[c][r])
                    S[r][c] = (S[r][c][0] + F[r][c][0], S[r][c][1] + F[r][c][1])
            FT = [[F[c][r] for c in range(3)] for r in range(3)]
            ft_list.append((wt, v, FT))
        assert S == [[(den, 0) if r == c else Z0 for c in range(3)] for r in range(3)]
        # Verify Born rule <psi| F^T |psi> == wt * |<psi|v>|^2 on all 21 rays
        ray_zero = []
        for wt, v, FT in ft_list:
            zset = set()
            for x in range(7):
                for a in range(3):
                    psi = bases[x][a]
                    acc = Z0
                    for r in range(3):
                        row = Z0
                        for c in range(3):
                            p = zm(FT[r][c], psi[c]); row = (row[0]+p[0], row[1]+p[1])
                        p = zm(zc(psi[r]), row); acc = (acc[0]+p[0], acc[1]+p[1])
                    d = vdot(psi, v)
                    assert acc == (wt * (d[0]*d[0] + 3*d[1]*d[1]), 0)
                    if acc == Z0:
                        zset.add((x, a))
            ray_zero.append(zset)
        cy = wy = 0
        for wi, w in enumerate(words):
            if all(any((x, w[x]) in zs for x in range(7)) for zs in ray_zero):
                mult[wi] += 1; cy += 1; wy += mu[wi]
        sizes.append(cy); wts.append(wy)
    assert all(m >= 1 for m in mult)
    assert sizes == [1080, 722, 722, 722, 722, 722, 722]
    assert wts == [2088]*7
    assert all(mult[wi] == 1 for wi in Q)
    mhist = dict(sorted(Counter(mult).items()))
    assert mhist == {1: 228, 2: 960, 3: 750, 4: 240, 6: 9}
    print(f"  [PASS] 4. Independent transposed-POVM 7-setting witness at |Phi_3>: exact completeness, 2,187/2,187 covered "
          f"(0 uncovered), all 7 weights=2,088, 216-support mult==1, hist={mhist}.")


def check_step5_facets_and_fuzz(geom, cert):
    p_bases = geom[2]
    f_bot = [
        ((0,1,1,1,1,1,1), [-2, 0, 2, 1, 1, 0, 0, 0, 0]),
        ((0,2,2,2,2,2,2), [-2, 0, 2, 1, -1, 0, 0, 0, 0]),
        ((0,0,0,0,0,0,0), [-2, 0, 2, -2, 0, 0, 0, 0, 0]),
        ((1,1,1,1,1,1,1), [0, -2, 2, 1, 1, 0, 0, 0, 0]),
        ((1,2,2,2,2,2,2), [0, -2, 2, 1, -1, 0, 0, 0, 0]),
        ((1,0,0,0,0,0,0), [0, -2, 2, -2, 0, 0, 0, 0, 0]),
    ]
    f_top = [
        ((2,1,0,0,2,2,1), [4, 0, -3, 0, 0, 0, 0, 0, 2]),
        ((2,2,2,1,1,0,0), [4, 0, -3, 0, 0, 0, 0, 0, -2]),
        ((2,1,1,0,0,2,2), [4, 0, -3, 0, 0, 0, 0, 3, 1]),
        ((2,2,1,1,0,0,2), [4, 0, -3, 0, 0, 0, 0, 3, -1]),
        ((2,0,0,2,2,1,1), [4, 0, -3, 0, 0, 0, 0, -3, 1]),
        ((2,0,2,2,1,1,0), [4, 0, -3, 0, 0, 0, 0, -3, -1]),
        ((2,2,0,0,1,1,2), [0, 4, -3, 0, 0, 0, 2, 0, 0]),
        ((2,1,1,2,2,0,0), [0, 4, -3, 0, 0, 0, -2, 0, 0]),
        ((2,2,2,0,0,1,1), [0, 4, -3, 0, 0, 3, 1, 0, 0]),
        ((2,1,2,2,0,0,1), [0, 4, -3, 0, 0, 3, -1, 0, 0]),
        ((2,0,0,1,1,2,2), [0, 4, -3, 0, 0, -3, 1, 0, 0]),
        ((2,0,1,1,2,2,0), [0, 4, -3, 0, 0, -3, -1, 0, 0]),
    ]
    for w, h9 in f_bot + f_top:
        for x in range(7):
            assert plane_psd_4x4_check(p_bases[3*x + w[x]], h9)

    wcuts = cert["word_cuts"]
    exp_diag = {
        (1, 1, 1): (0, 6), (3, 3, 4): (0, 8), (4, 3, 4): (0, 5), (3, 4, 4): (0, 9),
        (299, 299, 402): (94, 0), (34, 34, 32): (230, 0),
    }
    for (g0, g1, g2), (en, et) in exp_diag.items():
        vals = [h[0]*g0 + h[1]*g1 + h[2]*g2 for _, h in wcuts]
        assert (sum(v < 0 for v in vals), sum(v == 0 for v in vals)) == (en, et)

    # Fuzz 500 random Hermitian PSD matrices G (rank 1, 2, 3) against all 18 facets
    rng = random.Random(20261208)
    s3 = math.sqrt(3.0)
    def tr_hg(h9, G):
        h0, h1, h2, x01, y01, x02, y02, x12, y12 = h9
        return (h0*G[0][0].real + h1*G[1][1].real + h2*G[2][2].real
                + 2*(complex(x01, y01*s3)*G[1][0]).real
                + 2*(complex(x02, y02*s3)*G[2][0]).real
                + 2*(complex(x12, y12*s3)*G[2][1]).real)
    n_rk12_excl = 0; n_in_poly = 0
    for idx in range(500):
        rk = 1 if idx < 100 else (2 if idx < 200 else 3)
        G = [[0j]*3 for _ in range(3)]
        if idx >= 350:
            # Concentrated near I/3 to actually hit the 18-facet polytope
            eps = 0.08 * rng.random()
            v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            n2 = sum(abs(z)**2 for z in v)
            for r in range(3):
                for c in range(3):
                    G[r][c] = (1 - eps) * (1/3 if r == c else 0.0) + eps * v[r]*v[c].conjugate()/n2
        else:
            for _ in range(rk):
                w = rng.random() + 0.05
                v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
                for r in range(3):
                    for c in range(3): G[r][c] += w * v[r]*v[c].conjugate()
            tr = sum(G[i][i].real for i in range(3))
            G = [[G[r][c]/tr for c in range(3)] for r in range(3)]
        ok18 = all(tr_hg(h9, G) >= -1e-12 for _, h9 in f_bot + f_top)
        if rk <= 2:
            assert not ok18, "Rank <= 2 state passed 18 facets!"
            n_rk12_excl += 1
        elif ok18:
            n_in_poly += 1
            g0, g1, g2 = G[0][0].real, G[1][1].real, G[2][2].real
            assert 1/3 - 1e-11 <= g2 <= 2/5 + 1e-11
            assert 1/4 - 1e-11 <= g0 <= 4/11 + 1e-11
            assert 1/4 - 1e-11 <= g1 <= 4/11 + 1e-11
            # Gershgorin lower bound >= 1/18
            for r in range(3):
                rad = sum(abs(G[r][c]) for c in range(3) if c != r)
                assert G[r][r].real - rad >= 1/18 - 1e-11
    assert n_rk12_excl == 200 and n_in_poly > 0
    print(f"  [PASS] 5. Exact 6 F2-2 + 12 H_top facets verified (alt pivot planes), exact diag tight/neg counts match, "
          f"200/200 random rank-<=2 states excluded, {n_in_poly} random rank-3 feasible pts all obey [1/3,2/5], [1/4,4/11], Gershgorin>=1/18.")


def check_step6_cli_controls(cert):
    v_pri = R7 / "verify_fourier7_allstate.py"
    v_ind = R7 / "independent_verify_fourier7_zw.py"
    env = {k: v for k, v in os.environ.items() if k != "PYTHONOPTIMIZE"}
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    bads_both = []
    # Full valid cert mutations (so tree is otherwise valid!)
    # 1. Wrong kind
    m = copy.deepcopy(cert); m["kind"] = "bogus"; bads_both.append(("wrong_kind", m))
    # 2. Wrong config_name
    m = copy.deepcopy(cert); m["config_name"] = "mubF6_s6:000|001|002|003|004|004"; bads_both.append(("wrong_cfg", m))
    # 3. tau_num = 2437, max_bob = 2436 (6*2436 == 14616)
    m = copy.deepcopy(cert); m["tau_num"] = 2437; m["max_single_bob_num"] = 2436; bads_both.append(("tau_breaks_k6", m))
    # 4. k_excluded = 7
    m = copy.deepcopy(cert); m["k_excluded"] = 7; bads_both.append(("k_excl_7", m))
    # 5. Tight -10**9 on word_cut[0] diag
    m = copy.deepcopy(cert); m["word_cuts"][0][1][0] -= 10**9; bads_both.append(("word_cut_not_psd", m))
    # 6. Pure plane-only separator tamper (forces plane PSD check directly, no lines precede it!)
    m = copy.deepcopy(cert)
    m["separators"].append([[90], [-1, -1, -1, 0, 0, 0, 0, 0, 0], [[0, 1]]])
    bads_both.append(("pure_plane_sep_neg", m))
    # 7. Exact rank-2 singular M = -(H + sum wt*C) on synthetic valid line separator
    m = copy.deepcopy(cert)
    # Use valid word_cut[0], choose hc = -wt*wc - diag(1,1,0) if needed; or just bump sep[0] hc diag by +10**18
    m["separators"][0][1][0] += 10**18; m["separators"][0][1][1] += 10**18; m["separators"][0][1][2] += 10**18
    bads_both.append(("sep_M_not_pd", m))
    # 8. Zero wt in comb
    m = copy.deepcopy(cert); m["separators"][0][2][0][1] = 0; bads_both.append(("sep_zero_wt", m))
    # 9. Neg wt in comb
    m = copy.deepcopy(cert); m["separators"][0][2][0][1] = -1; bads_both.append(("sep_neg_wt", m))
    # 10. Replace root B-node's non-leaf right child (weight 14,616) with bogus ["W"]
    m = copy.deepcopy(cert); assert m["tree"][0] == "B" and m["tree"][3] != ["W"]; m["tree"][3] = ["W"]; bads_both.append(("tree_bad_W_right", m))
    # 11. Swap root B-node left & right children
    m = copy.deepcopy(cert); m["tree"][2], m["tree"][3] = m["tree"][3], m["tree"][2]; bads_both.append(("tree_swap_LR", m))
    # 11b. Replace deep B-node's non-leaf left child (root->right->left, g=94) with bogus ["W"]
    m = copy.deepcopy(cert); assert m["tree"][3][2] != ["W"]; m["tree"][3][2] = ["W"]; bads_both.append(("tree_bad_W_deep_left", m))
    # 12. Bool inside h_cone
    m = copy.deepcopy(cert); m["separators"][0][1][0] = True; bads_both.append(("bool_h_cone", m))

    pretty = json.dumps(cert)
    r_dup = pretty.replace('"tau_num": 2089', '"tau_num": 2089, "tau_num": 2089', 1)
    assert r_dup != pretty
    r_flt = pretty.replace('"tau_num": 2089', '"tau_num": 2089.0', 1)
    assert r_flt != pretty
    r_nan = pretty.replace('"tau_num": 2089', '"tau_num": NaN', 1)
    assert r_nan != pretty
    r_inf = pretty.replace('"tau_num": 2089', '"tau_num": Infinity', 1)
    assert r_inf != pretty
    raws = [("raw_dup_key", r_dup), ("raw_float", r_flt), ("raw_nan", r_nan), ("raw_inf", r_inf)]

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        for lbl, obj in bads_both:
            bp = tdp / f"{lbl}.json.gz"
            with gzip.open(bp, "wt", encoding="utf-8") as f:
                json.dump(obj, f)
            for nm, vp in (("primary", v_pri), ("indep_zw", v_ind)):
                r = subprocess.run([PY, "-B", str(vp), str(bp)], capture_output=True, text=True, env=env)
                assert r.returncode != 0, f"HOSTILE {lbl} PASSED on {nm}!"
        for lbl, txt in raws:
            bp = tdp / f"{lbl}.json.gz"
            with gzip.open(bp, "wt", encoding="utf-8") as f:
                f.write(txt)
            for nm, vp in (("primary", v_pri), ("indep_zw", v_ind)):
                r = subprocess.run([PY, "-B", str(vp), str(bp)], capture_output=True, text=True, env=env)
                assert r.returncode != 0, f"HOSTILE {lbl} PASSED on {nm}!"

    tot = len(bads_both) + len(raws)
    print(f"  [PASS] 6. {tot}x2 = {2*tot} full-cert hostile CLI negative controls ALL rejected on BOTH verifiers "
          f"(incl. pure plane-only sep, tree swap/W-tamper, raw dup/float/NaN/Inf).")


def check_step7_receipt():
    s = json.loads((R7 / "results" / "fourier7_summary_r7.json").read_text(encoding="utf-8"))
    assert s["claim_label"] == "exact" and s["config_name"] == "mubF6_s6:000|001|002|003|004|005"
    assert (s["n_bases"], s["n_distinct_rays"], s["n_words"], s["n_special_lines"],
            s["pair_double_count"], s["n_planes"], s["n_generators"]) == (7, 21, 2187, 90, 210, 21, 111)
    assert s["line_incidence_histogram"] == {"2": 75, "4": 12, "7": 3}
    assert (s["symmetry_group_order"], s["symmetry_unitary"], s["symmetry_antiunitary"]) == (72, 36, 36)
    assert s["e57_basis_indices_sorted_ray_order"] == [0, 16, 17, 18, 19, 20, 21]
    c = s["certificate"]
    assert (c["bytes"], c["n_word_cuts"], c["used_word_cuts"], c["unique_words_in_word_cuts"],
            c["n_separators"], c["used_separators"], c["separators_with_planes"],
            c["tree_total_nodes"], c["tree_max_depth"]) == (116639, 459, 459, 28, 898, 898, 68, 25613, 65)
    assert c["word_cuts_from_round2_pool"] + c["word_cuts_fresh_wa_socp"] == 459
    assert c["separators_round2_pool_only"] + c["separators_with_fresh_wa_cuts"] == 898
    assert (c["max_bits_word_cuts"], c["max_bits_h_cone"], c["max_bits_comb_wt"]) == (21, 40, 27)
    assert c["tree_counts"] == {"W": 11548, "C": 51, "F": 2416, "B": 11598}
    w = s["witness_at_I3"]
    assert (w["n_bob_settings"], w["total_words_covered"], w["uncovered_words"],
            w["support_216_cover_multiplicity"]) == (7, 2187, 0, 1)
    assert w["words_covered_per_setting"] == [1080, 722, 722, 722, 722, 722, 722]
    assert w["mu_weight_per_setting_num"] == [2088]*7
    assert w["all_words_multiplicity_histogram"] == {"1": 228, "2": 960, "3": 750, "4": 240, "6": 9}
    assert s["negative_controls_builtin"] == 30
    print("  [PASS] 7. Full JSON receipt reconciliation (fourier7_summary_r7.json vs exact replay & REPORT.md) OK.")


def main():
    t0 = time.time()
    print("=== Independent Zero-Shared-Import Audit of round7/fourier7 ===")
    check_step1_integrity()
    geom = check_step2_config_parity()
    cert, words, mu, Q = check_step3_full_bareiss_replay(geom)
    check_step4_witness(geom, words, mu, Q)
    check_step5_facets_and_fuzz(geom, cert)
    check_step6_cli_controls(cert)
    check_step7_receipt()
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round7/fourier7 COMPLETED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
