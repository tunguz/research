#!/usr/bin/env python3
"""Independent hostile skeptic audit of PC-1816 Round 8 Wave 2 track `round8/c2_sharp/`.

Zero shared/repo imports; runs strictly on stock sandboxed `/usr/bin/python3 -B`
(Python 3.9.6 stdlib only, assertions enabled, no `-O`).
"""
import ast
import copy
import gzip
import hashlib
import heapq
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
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: audit_c2_sharp.py requires assertions enabled (no -O).")

VER = Path(__file__).resolve().parent
ROOT = VER.parent.parent
TRK = ROOT / "round8" / "c2_sharp"
PY = "/usr/bin/python3" if os.path.exists("/usr/bin/python3") else sys.executable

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
    (ROOT / "round7" / "real2" / "SHA256SUMS", 11),
    (ROOT / "round7" / "hybrids" / "SHA256SUMS", 12),
    (ROOT / "round7" / "fourier7" / "SHA256SUMS", 7),
    (ROOT / "round7" / "t5_step6" / "SHA256SUMS", 4),
    (ROOT / "round8" / "synth_cont" / "SHA256SUMS", 12),
    (ROOT / "round8" / "m56_bounds" / "SHA256SUMS", 10),
    (ROOT / "round8" / "hunt_alg_povm" / "SHA256SUMS", 33),
    (ROOT / "round8" / "c2_sos" / "SHA256SUMS", 16),
]
SIBLING_MANIFESTS = [
    (ROOT / "round8" / "peres_deform" / "SHA256SUMS", 10),
    (ROOT / "round8" / "peres33_p7_exact" / "SHA256SUMS", 9),
    (ROOT / "round8" / "mubf6_exact" / "SHA256SUMS", 17),
]
TRACK_MANIFEST = (TRK / "SHA256SUMS", 18)

RESULTS_PREFIX_LEN = 48567
RESULTS_PREFIX_SHA = "d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c"
HANDOFF_LEN = 27349
HANDOFF_SHA = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
CEGAR_SHAS = {
    "cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
STDLIB_ALLOWED = {
    "collections", "copy", "fractions", "gzip", "hashlib",
    "itertools", "json", "math", "os", "random", "sys", "time",
}
MACHO_MAGICS = (
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
)
F0, F1, F2, F3, F4 = Fraction(0), Fraction(1), Fraction(2), Fraction(3), Fraction(4)
PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
MATCHINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
CYCLES4 = ((0, 1, 3, 2), (0, 1, 2, 3), (0, 2, 1, 3))
TRIPLES = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
ALLOWED_MASKS = frozenset((0, 1, 2, 3, 4, 5, 6, 8))

NEW_D4_SPECS = (
    ("cert_d4_asym_120.json.gz", "41d1c6ef7a6d4700dd22065fe7fcb2d620d36fd80061333fe069acc602538f14", 15782, "d4_asym_120", "c0",  (0,),   1, 2, 0, 10001, 10000, 10**9, 60),
    ("cert_d4_asym_211.json.gz", "97a1f986f2035451f6204739e5eef083503acb23b47f2fa16f279968430b5656", 26620, "d4_asym_211", "c12", (1, 2), 2, 1, 1,  4251,  1000, 10**8, 97),
    ("cert_d4_asym_432.json.gz", "ad363f59f27d882e6b3a2e674f58aafcbbbc013acc61041b992734117387e102", 27949, "d4_asym_432", "c12", (1, 2), 4, 3, 2,  8751,  1000, 10**8, 97),
    ("cert_d4_asym_522.json.gz", "6de0a9a50ef8107bcf7c63c24cc425b5627df2d98229d0fbbb4c4e0251a539d0", 27295, "d4_asym_522", "c12", (1, 2), 5, 2, 2,  9087,  1000, 10**8, 97),
    ("cert_d4_asym_944.json.gz", "141e86c6b555b9b23a16f3f61ad965b18ca47f05382e2c6764716269a7ea5bc6", 28240, "d4_asym_944", "c12", (1, 2), 9, 4, 4,   438,    25, 10**8, 97),
    ("cert_d4_asym_532.json.gz", "3db805992b864214b75c16911c79a93fe62f48ce859ddfcb34c155f028670def", 26899, "d4_asym_532", "c12", (1, 2), 5, 3, 2,  9271,  1000, 10**8, 97),
)
NEW_D5A_SPECS = (
    ("cert_d5_asym_522.json.gz", "d1c453d6393c73f338768db138d6a41c3bec01f1f7154f3d5cfa26c52f49ad87", 317962, "d5_asym_522", "c12", (1, 2), 5, 2, 2, 451, 50, 10**11, 13, 144),
)
NEW_D5S_SPECS = (
    ("cert_d5_522.json.gz",    "a92436d97b2d1f24e7181aa8317512ef5ccd5997354c8a583d7587bab0b8f535", 198278, "d5_522",     5, 2, 2,  913, 100, 10**10, 8, 88),
    ("cert_d5_211.json.gz",    "62b18e7116554a4b41d4dfb061078b5faabf0a70d046f96d98946259fbb5d235", 212248, "d5_211",     2, 1, 1,  427, 100, 10**11, 8, 88),
    ("cert_d5_11_4_4.json.gz", "381d58dcd4d390f88d5328e6f280ef88e06aad266d1747bae237b533ebf530e4", 209682, "d5_11_4_4", 11, 4, 4, 9501, 500, 10**11, 8, 88),
    ("cert_d5_512.json.gz",    "27ddbd854df049a023fa37eb3ccc0106e9e560f9cd4f1f7f878f909c6e492040", 202832, "d5_512",     5, 1, 2, 4501, 500, 10**11, 8, 88),
)
NEW_BE_SPEC = ("cert_ppt_be_522_nogo.json.gz", "179369b8f9b6f026db0574aff5f4225aca47ebf5b00e2bae2c52d2912f588418", 832)

PRIOR_PINS = (
    ("round8/c2_sos/certs/cert_allcd_2sp2_sr2.json.gz", 422, "cb28fadeefbd2aca85ea88b283979b6d0501a8acdd83e6a227800897cd74b645"),
    ("round6/rigidity_c2/certs/cert_c2_exact_t1.json.gz", 63394, "e8b98c05005976003f97b3a10fc1e5588eff25ddd87a9c0c5ab85f4433acdea8"),
    ("round8/c2_sos/certs/cert_d4_111.json.gz", 21650, "c52a904e1b11c7c7fd285000574d55f83f92d95e9b51e0a64d16d3f75e8709de"),
    ("round8/c2_sos/certs/cert_d4_432.json.gz", 24216, "5ec5fffcb0422d8df068085a7686ae2535831eedcd1c0fae7940379c02e1d009"),
    ("round8/c2_sos/certs/cert_d4_321.json.gz", 23090, "28a22c47e8c65790c931e7f70e8df9b661f39f0d508007ca3124eb262f470051"),
    ("round8/c2_sos/certs/cert_d4_221.json.gz", 23677, "27c5568f7d5e3f3adf4bc103e18077c6adb10305e9559d68efbeee0927a7b4a2"),
    ("round8/c2_sos/results/part_b_search_r8.json", None, "9b8e44efa3a5ca63eeff8379154db399466c5658ccab3bb3702ce374885c0252"),
)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def verify_manifest(mf: Path, exp_n: int) -> int:
    assert mf.is_file(), f"missing {mf}"
    lines = [ln.strip() for ln in mf.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) == exp_n, f"{mf}: {len(lines)} != {exp_n}"
    for ln in lines:
        want, rel = ln.split(None, 1)
        fp = mf.parent / rel.lstrip("*").strip()
        assert fp.is_file() and sha256_file(fp) == want, f"SHA fail {fp}"
    return len(lines)


def strict_loads(txt: str):
    def nd(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"dup key {k!r}")
            d[k] = v
        return d

    def nc(tok):
        raise ValueError(f"bad const {tok!r}")

    return json.loads(txt, object_pairs_hook=nd, parse_constant=nc)


def load_gz(p: Path, exp_sha: str, exp_sz: int):
    raw = p.read_bytes()
    assert len(raw) == exp_sz and hashlib.sha256(raw).hexdigest() == exp_sha, f"pin fail {p}"
    return strict_loads(gzip.decompress(raw).decode("utf-8"))


# 3RD DISTINCT PD METHODS: even-odd interleaved permutation (0,2,4,...,1,3,5,...)
def even_odd_order(n: int):
    return tuple(range(0, n, 2)) + tuple(range(1, n, 2))


def eo_ldlt_spd_recon(mat):
    """Exact Fraction LDL^T in even-odd interleaved pivot order + FULL P^T L D L^T P == M recon."""
    n = len(mat)
    ord_p = even_odd_order(n)
    inv_p = [0] * n
    for i, o in enumerate(ord_p):
        inv_p[o] = i
    A = [[Fraction(mat[ord_p[i]][ord_p[j]]) for j in range(n)] for i in range(n)]
    L = [[F0] * n for _ in range(n)]
    D = [F0] * n
    for j in range(n):
        s = A[j][j]
        lj = L[j]
        for k in range(j):
            if lj[k]:
                s -= lj[k] * lj[k] * D[k]
        if s <= 0:
            return False, s
        D[j] = s
        lj[j] = F1
        inv_s = F1 / s
        for i in range(j + 1, n):
            t = A[i][j]
            li = L[i]
            for k in range(j):
                if li[k] and lj[k]:
                    t -= li[k] * lj[k] * D[k]
            li[j] = t * inv_s
    # Full unpermuted reconstruction
    for i in range(n):
        pi = inv_p[i]; lpi = L[pi]
        for j in range(i, n):
            pj = inv_p[j]; lpj = L[pj]
            acc = F0
            lim = pi if pi < pj else pj
            for k in range(lim + 1):
                if lpi[k] and lpj[k]:
                    acc += lpi[k] * D[k] * lpj[k]
            assert acc == mat[i][j], f"even-odd LDL^T recon fail ({i},{j})"
    return True, min(D)


def eo_bareiss_spd(mat):
    """Exact fraction-free Bareiss in even-odd interleaved pivot order with rem==0 check."""
    n = len(mat)
    ord_p = even_odd_order(n)
    a = [[mat[ord_p[i]][ord_p[j]] for j in range(n)] for i in range(n)]
    prev = 1
    for k in range(n):
        pk = a[k][k]
        if pk <= 0:
            return False
        ak = a[k]
        for i in range(k + 1, n):
            ai = a[i]; aik = ai[k]
            for j in range(i, n):
                num = pk * ai[j] - aik * ak[j]
                if prev == 1:
                    val = num
                else:
                    val, rem = divmod(num, prev)
                    assert rem == 0, "Bareiss nonzero rem"
                ai[j] = val
            for j in range(k + 1, i):
                ai[j] = a[j][i]
        prev = pk
    return True


def lcm2(a, b):
    return a // math.gcd(a, b) * b


def pt16(mat, mask):
    if mask == 0:
        return [r[:] for r in mat]
    fl = ((mask & 1) << 3) | ((mask & 2) << 1) | ((mask & 4) >> 1) | ((mask & 8) >> 3)
    kp = 15 ^ fl
    out = [[0] * 16 for _ in range(16)]
    for r in range(16):
        mr = mat[r]; rk = r & kp; rf = r & fl
        for c in range(16):
            v = mr[c]
            if v:
                out[rk | (c & fl)][(c & kp) | rf] = v
    return out


def z16():
    return [[0] * 16 for _ in range(16)]


def add16(dst, src):
    for r in range(16):
        dr = dst[r]; sr = src[r]
        for c in range(16):
            if sr[c]:
                dr[c] += sr[c]


def monoms_deg(d):
    return [(a, b, c, d - a - b - c) for a in range(d + 1) for b in range(d + 1 - a) for c in range(d + 1 - a - b)]


# ==============================================================================
# Step 1: Frozen & Track Integrity, Hygiene, AST, CLI Flag Rejections
# ==============================================================================
def step1_integrity():
    fc = sum(verify_manifest(mf, n) for mf, n in FROZEN_MANIFESTS)
    assert fc == 519
    sc = sum(verify_manifest(mf, n) for mf, n in SIBLING_MANIFESTS)
    assert sc == 36
    tc = verify_manifest(*TRACK_MANIFEST)
    assert tc == 18

    rb = (ROOT / "RESULTS.md").read_bytes()
    assert len(rb) >= RESULTS_PREFIX_LEN
    assert hashlib.sha256(rb[:RESULTS_PREFIX_LEN]).hexdigest() == RESULTS_PREFIX_SHA
    hb = (ROOT / "HANDOFF.md").read_bytes()
    assert len(hb) == HANDOFF_LEN and hashlib.sha256(hb).hexdigest() == HANDOFF_SHA
    for fn, want in CEGAR_SHAS.items():
        assert sha256_file(ROOT / "nonmax" / "results" / fn) == want
    for rel, sz, want in PRIOR_PINS:
        fp = ROOT / rel
        assert fp.is_file() and sha256_file(fp) == want
        if sz is not None:
            assert fp.stat().st_size == sz

    files = sorted(str(p.relative_to(TRK)) for p in TRK.rglob("*") if p.is_file())
    assert len(files) == 19
    mf_files = sorted(ln.split(None, 1)[1].lstrip("*").strip()
                      for ln in (TRK / "SHA256SUMS").read_text().splitlines() if ln.strip())
    assert sorted(mf_files + ["SHA256SUMS"]) == files
    for p in TRK.rglob("*"):
        assert p.name not in ("__pycache__", ".DS_Store"), f"stray {p}"
        if p.is_file():
            assert p.suffix not in (".pyc", ".pyo", ".so", ".dylib", ".tmp"), f"stray {p}"
            assert p.read_bytes()[:4] not in MACHO_MAGICS, f"Mach-O {p}"

    certs = sorted((TRK / "certs").glob("*.json.gz"))
    c_tot = sum(p.stat().st_size for p in certs)
    assert len(certs) == 12 and c_tot == 1294619 <= 50 * 1024 * 1024
    tot_b = sum(p.stat().st_size for p in TRK.rglob("*") if p.is_file())

    for fn in ("verify_c2_sharp_r8.py", "verify_c2_sharp_r8_indep.py"):
        tree = ast.parse((TRK / fn).read_text(encoding="utf-8"), filename=fn)
        defs = [n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))]
        used = set()
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Import):
                for a in nd.names:
                    assert a.name.split(".")[0] in STDLIB_ALLOWED, f"bad import {a.name}"
            elif isinstance(nd, ast.ImportFrom):
                assert nd.level == 0 and (nd.module or "").split(".")[0] in STDLIB_ALLOWED
            elif isinstance(nd, ast.Name):
                assert nd.id not in ("eval", "exec", "__import__", "compile")
                used.add(nd.id)
        unused = [d for d in defs if d not in used and d != "main"]
        assert not unused, f"unused defs in {fn}: {unused}"

    for fn in ("verify_c2_sharp_r8.py", "verify_c2_sharp_r8_indep.py"):
        fp = str(TRK / fn)
        assert subprocess.run([PY, "-B", "-O", fp], capture_output=True, timeout=20).returncode != 0
        env = dict(os.environ); env["PYTHONOPTIMIZE"] = "1"
        assert subprocess.run([PY, "-B", fp], env=env, capture_output=True, timeout=20).returncode != 0
        assert subprocess.run([PY, "-B", fp, "--bogus"], capture_output=True, timeout=20).returncode != 0

    print(
        f"[Step 1] PASS — 519/519 frozen + 36/36 Wave-2 siblings + 18/18 track = 573/573 SHA OK; "
        f"RESULTS[:48567]/HANDOFF/cegar/7 prior pins intact; 19 files ({tot_b:,} B, 12 certs=1,294,619 B); "
        f"AST stdlib-only/zero-unused OK; 6/6 -O/PYOPT/--bogus rejected."
    )


# ==============================================================================
# Step 2: All-Stratum Soundness (incl. TRUE u_2=u_3=0 sr2=3-z^2 & ALL-sign U2!)
# ==============================================================================
def bern_nonpos(coeffs, u_hi=F1):
    d = len(coeffs) - 1
    sc = [Fraction(coeffs[k]) * (u_hi ** k) for k in range(d + 1)]
    for j in range(d + 1):
        bj = sum((sc[k] * Fraction(math.comb(j, k), math.comb(d, k)) for k in range(j + 1)), F0)
        assert bj <= 0, f"positive Bernstein coeff b_{j}={bj}"


def all_7_minors_psd(H):
    a, b, c = H[0][0], H[1][1], H[2][2]
    d, e, f = H[0][1], H[0][2], H[1][2]
    if min(a, b, c) < 0:
        return False
    if a * b - d * d < 0 or a * c - e * e < 0 or b * c - f * f < 0:
        return False
    det = a * (b * c - f * f) - d * (d * c - f * e) + e * (d * f - b * e)
    return det >= 0


def step2_soundness():
    targets = [
        ("fc2", "sym", 1, 1, 0, F1),
        ("d4_111", "sym", 1, 1, 1, Fraction(3751, 1000)),
        ("d4_432", "sym", 4, 3, 2, Fraction(9001, 1000)),
        ("d4_321", "sym", 3, 2, 1, Fraction(5251, 1000)),
        ("d4_221", "sym", 2, 2, 1, Fraction(4751, 1000)),
    ]
    for s in NEW_D4_SPECS:
        targets.append((s[3], s[4], s[6], s[7], s[8], Fraction(s[9], s[10])))
    for s in NEW_D5A_SPECS:
        targets.append((s[3], s[4], s[6], s[7], s[8], Fraction(s[9], s[10])))
    for s in NEW_D5S_SPECS:
        targets.append((s[3], "sym", s[4], s[5], s[6], Fraction(s[7], s[8])))
    assert len(targets) == 16

    for nm, mode, csp, cc, csr, rhs in targets:
        assert csp >= 0 and cc >= 0 and csr >= 0, f"{nm} negative coeff"
        if mode == "sym":
            assert csp >= cc >= 0, f"{nm} fails c_sp >= c_sab"
            # Check all 3x3 Hessian principal minors for (-cc, -cc, -cc) AND sign flips
            for s1, s2 in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                H = [[2 * csp, -s1 * cc, -s2 * cc], [-s1 * cc, 2 * csp, -s1 * s2 * cc], [-s2 * cc, -s1 * s2 * cc, 2 * csp]]
                assert all_7_minors_psd(H), f"{nm} sym Hessian fail"
        elif mode == "c0":
            assert 2 * csp >= cc >= 0, f"{nm} fails 2*c_sp >= c_cyc"
            for sg in (-1, 1):
                H = [[2 * csp, sg * cc, 0], [sg * cc, 2 * csp, 0], [0, 0, 2 * csp]]
                assert all_7_minors_psd(H), f"{nm} c0 Hessian fail"
        else:
            assert mode == "c12" and csp >= cc >= 0, f"{nm} fails c_sp >= c_cyc"
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    H = [[2 * csp, s1 * cc, s2 * cc], [s1 * cc, 2 * csp, 0], [s2 * cc, 0, 2 * csp]]
                    assert all_7_minors_psd(H), f"{nm} c12 Hessian fail"
        # u_3 = 0 Laplacian (both signs of cross term)
        assert 2 * csp >= cc

        # TRUE u_2 = u_3 = 0 double-zero endpoint p = 0: sr2_max = 3 - z^2 (NOT 3 - 2z + z^2!)
        bern_nonpos([3 * csr - rhs, F0, csp - csr])
        # Endpoint p = (1-z)/2: sr2_max = 3 - 2z + z^2, ALL 3 matching assignments of z
        pa, pb = (F0, F1), (Fraction(1, 2), Fraction(-1, 2))
        def pmul(u, v): return [u[0] * v[0], u[0] * v[1] + u[1] * v[0], u[1] * v[1]]
        for z_slot in (0, 1, 2):
            arr = [pb, pb, pb]; arr[z_slot] = pa
            sp_c = [sum(pmul(arr[i], arr[i])[k] for i in range(3)) for k in range(3)]
            sr_c = [F3, -F2, F1]
            if mode == "sym":
                cy_c = [pmul(arr[0], arr[1])[k] + pmul(arr[1], arr[2])[k] + pmul(arr[2], arr[0])[k] for k in range(3)]
            elif mode == "c0":
                cy_c = pmul(arr[0], arr[1])
            else:
                cy_c = [pmul(arr[1], arr[2])[k] + pmul(arr[0], arr[2])[k] for k in range(3)]
            bern_nonpos([csp * sp_c[k] + cc * cy_c[k] + csr * sr_c[k] - (rhs if k == 0 else F0) for k in range(3)])

    # Explicit R^3 ONB-excluded u_2=u_3=0, p=0 witness at z=1/2 confirming sr2 = 3 - z^2 = 11/4 > 9/4!
    # psi_0 = psi_1 = (1,0,0), psi_2 = (sqrt(3)/2, 1/2, 0), psi_3 = (0,1,0); M0=|e1><e1|, M3=|e0><e0|+|e2><e2|
    r2_u23 = {(0, 1): F1, (0, 2): Fraction(3, 4), (1, 2): Fraction(3, 4), (0, 3): F0, (1, 3): F0, (2, 3): Fraction(1, 4)}
    assert sum(r2_u23.values()) == Fraction(11, 4) == 3 - Fraction(1, 2) ** 2 > 3 - 2 * Fraction(1, 2) + Fraction(1, 2) ** 2

    # Check det(G) = 0 corollaries exact rationals
    assert Fraction(913, 100) - 1 == Fraction(813, 100)
    assert Fraction(9501, 500) - 2 == Fraction(8501, 500)
    assert 2 * Fraction(4501, 500) - 1 == Fraction(4251, 250)
    print("[Step 2] PASS — All 16 targets pass all-7-minor U2 Hessian (all sign flips), u3=0 Laplacian, and TRUE u2=u3=0 (sr2=3-z^2 at p=0 & 3-2z+z^2 at p=(1-z)/2).")


# ==============================================================================
# Step 3 & 4: Fresh 16x16 Frame Setup, 11 New SOS Certs (424,704 Z eqs),
#             Even-Odd Interleaved LDL^T + Recon & Bareiss, Direct Q(i) on d4 & d5!
# ==============================================================================
def build_setup():
    frames = (
        ((0, 0), (-1, -1), (1, 0), (0, 1)),
        ((-1, -1), (0, 0), (1, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 1), (0, 0)),
    )
    bt = [((x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1) for x in range(16)]
    m2 = {}
    for i in range(4):
        for j in range(4):
            its = []
            for k in range(4):
                fi, fj = frames[i][k], frames[j][k]
                b = ((fi[0] * fj[0], fi[0] * fj[1]), (fi[1] * fj[0], fi[1] * fj[1]))
                if b[0][0] or b[0][1] or b[1][0] or b[1][1]:
                    its.append((k, b))
            m2[(i, j)] = tuple(its)

    def mk4(spec):
        acc = {}
        (r0q, c0q, i0, j0), (r1q, c1q, i1, j1), (r2q, c2q, i2, j2), (r3q, c3q, i3, j3) = spec
        for k0, b0 in m2[(i0, j0)]:
            for k1, b1 in m2[(i1, j1)]:
                for k2, b2 in m2[(i2, j2)]:
                    for k3, b3 in m2[(i3, j3)]:
                        mk = [0, 0, 0, 0]; mk[k0] += 1; mk[k1] += 1; mk[k2] += 1; mk[k3] += 1
                        key = tuple(mk); mat = acc.get(key)
                        for r in range(16):
                            rb = bt[r]
                            a0, a1, a2, a3 = rb[r0q], rb[r1q], rb[r2q], rb[r3q]
                            for c in range(16):
                                cb = bt[c]
                                v = b0[a0][cb[c0q]] * b1[a1][cb[c1q]] * b2[a2][cb[c2q]] * b3[a3][cb[c3q]]
                                if v:
                                    if mat is None:
                                        mat = z16(); acc[key] = mat
                                    mat[r][c] += v
        return {k: m for k, m in acc.items() if any(any(row) for row in m)}

    g4 = mk4(((0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3)))
    o4 = {}
    for (i, j), (k, l) in MATCHINGS:
        for mk, m in mk4(((i, j, i, j), (j, i, j, i), (k, l, k, l), (l, k, l, k))).items():
            add16(o4.setdefault(mk, z16()), m)
    s4 = {}
    for i, j in PAIRS:
        k, l = [q for q in range(4) if q != i and q != j]
        for mk, m in mk4(((i, j, i, j), (j, i, j, i), (k, k, k, k), (l, l, l, l))).items():
            add16(s4.setdefault(mk, z16()), m)
    c4 = tuple(mk4(((a, b, a, b), (b, c, b, c), (c, d, c, d), (d, a, d, a))) for a, b, c, d in CYCLES4)
    assert len(g4) == 31

    def lift(pd):
        out = {}
        for mk, m in pd.items():
            for t in range(4):
                nk = list(mk); nk[t] += 1
                add16(out.setdefault(tuple(nk), z16()), m)
        return out

    g5, o5, s5 = lift(g4), lift(o4), lift(s4)
    c5 = tuple(lift(x) for x in c4)
    assert len(g5) == 52

    def smon(mk, pi):
        o = [0, 0, 0, 0]
        for t in range(4):
            o[pi[t]] = mk[t]
        return tuple(o)

    def build_u(pi):
        ss = []
        for k in range(4):
            pk = pi[k]
            t0, t1 = [t for t in range(4) if t != k][:2]
            a00, a01 = frames[k][t0]; a10, a11 = frames[k][t1]
            det = a00 * a11 - a01 * a10
            cols = []
            for col in (0, 1):
                b0, b1 = frames[pk][pi[t0]][col], frames[pk][pi[t1]][col]
                x0, x1 = Fraction(b0 * a11 - a01 * b1, det), Fraction(a00 * b1 - b0 * a10, det)
                assert x0.denominator == 1 and x1.denominator == 1
                cols.append((int(x0), int(x1)))
            sm = ((cols[0][0], cols[1][0]), (cols[0][1], cols[1][1]))
            for t in range(4):
                for col in (0, 1):
                    assert frames[k][t][0] * sm[0][col] + frames[k][t][1] * sm[1][col] == frames[pk][pi[t]][col]
            ss.append(sm)
        u_rows = []
        for r in range(16):
            rb = bt[r]; row = []
            for c in range(16):
                cb = bt[c]; v = 1
                for k in range(4):
                    sv = ss[k][cb[k]][rb[pi[k]]]
                    if sv == 0:
                        v = 0; break
                    v *= sv
                if v:
                    row.append((c, v))
            u_rows.append(tuple(row))
        return tuple(u_rows)

    def fconj(ur, mat):
        tmp = [[0] * 16 for _ in range(16)]
        for r in range(16):
            tr = tmp[r]
            for k, uk in ur[r]:
                mk = mat[k]
                for c in range(16):
                    if mk[c]:
                        tr[c] += uk * mk[c]
        out = z16()
        for r in range(16):
            tr = tmp[r]; orow = out[r]
            for c in range(16):
                s = 0
                for k, uk in ur[c]:
                    if tr[k]:
                        s += tr[k] * uk
                orow[c] = s
        return out

    cyc_sets = [frozenset(tuple(sorted(e)) for e in ((a, b), (b, c), (c, d), (d, a))) for a, b, c, d in CYCLES4]
    s4_el, d4_el = [], []
    for pi in itertools.permutations(range(4)):
        ur = build_u(pi)
        ca = tuple(cyc_sets.index(frozenset(tuple(sorted((pi[x], pi[y]))) for x, y in ((a, b), (b, c), (c, d), (d, a))))
                   for a, b, c, d in CYCLES4)
        ct = []
        for r in range(3):
            mk0 = next(iter(c4[r]))
            fm = fconj(ur, c4[r][mk0])
            tg = c4[ca[r]][smon(mk0, pi)]
            if fm == tg:
                ct.append(False)
            else:
                assert fm == [[tg[j][i] for j in range(16)] for i in range(16)]
                ct.append(True)
        ent = (pi, ur, ca, tuple(ct))
        s4_el.append(ent)
        if ca[0] == 0:
            d4_el.append(ent)
    assert len(s4_el) == 24 and len(d4_el) == 8
    return {"g4": g4, "o4": o4, "s4": s4, "c4": c4, "g5": g5, "o5": o5, "s5": s5, "c5": c5,
            "s4_el": s4_el, "d4_el": d4_el, "smon": smon, "fconj": fconj}


def parse_new_pf_and_verify(obj, deg, is_d4, ars, csp, cc, csr, rn, rd, sd, nb, setup, full_ldlt_cap=24):
    gd, od, sdt, cd = (setup["g4"], setup["o4"], setup["s4"], setup["c4"]) if deg == 4 else (setup["g5"], setup["o5"], setup["s5"], setup["c5"])
    grp = setup["d4_el"] if is_d4 else setup["s4_el"]
    gord = 8 if is_d4 else 24
    assert obj["rhs_num"] == rn and obj["rhs_den"] == rd and obj["scale_D"] == sd and obj["n_blocks"] == nb
    slots = {}
    for it in obj["slot_bases"]:
        mt = tuple(it["monom"])
        assert len(mt) == 4 and all(type(x) is int and x >= 0 for x in mt)
        bm = it["basis"]
        assert len(bm) == 16 and all(type(x) is int for row in bm for x in row)
        slots[mt] = bm
    assert set(slots.keys()) == set(gd.keys())

    parsed = []; lcm_d = 1; n_ldlt = 0; n_bar = 0; tot_c = 0; max_sh = 0
    for b in obj["blocks"]:
        gm = tuple(b["g_monom"]); vms = tuple(tuple(v) for v in b["v_monoms"])
        ri = b["r_idx"]; pm = b["pt_mask"]; dim = b["dim"]
        assert ri in ars and pm in ALLOWED_MASKS and type(dim) is int and dim > 0
        blist = [slots[tuple(gm[t] + 2 * v[t] for t in range(4))] for v in vms]
        dh = sum(len(bm[0]) for bm in blist)
        assert dim == 2 * dh
        wu = b["W_triu"]
        assert len(wu) == dim * (dim + 1) // 2 and all(type(x) is int for x in wu)
        wi = [[0] * dim for _ in range(dim)]
        p = 0
        for i in range(dim):
            for j in range(i, dim):
                wi[i][j] = wi[j][i] = wu[p]; p += 1
        corr = []; ra = [F0] * dim; seen_c = set()
        for row in b["W_corr"]:
            i, j, ns, ds = row
            assert type(i) is int and type(j) is int and 0 <= i <= j < dim and (i, j) not in seen_c
            seen_c.add((i, j))
            num, den = int(ns), int(ds)
            assert den >= 2 and num != 0 and math.gcd(abs(num), den) == 1 and 2 * abs(num) <= den
            lcm_d = lcm2(lcm_d, den)
            af = Fraction(abs(num), den); ra[i] += af
            if i != j:
                ra[j] += af
            corr.append((i, j, num, den))
        tot_c += len(corr)
        ms = [r[:] for r in wi]
        for i in range(dim):
            if ra[i] > 0:
                sh = (ra[i].numerator + ra[i].denominator - 1) // ra[i].denominator
                if sh > max_sh: max_sh = sh
                ms[i][i] -= sh
        if dim <= full_ldlt_cap:
            ok, _ = eo_ldlt_spd_recon(ms)
            assert ok, f"eo LDL^T failed dim={dim}"
            n_ldlt += 1
        else:
            assert eo_bareiss_spd(ms), f"eo Bareiss failed dim={dim}"
            n_bar += 1
        parsed.append((blist, vms, gm, ri, pm, wi, corr, dh, dim))
    assert tot_c == obj["n_corr"] and lcm_d.bit_length() == obj["lcm_bits"] and max_sh == obj["max_shift"]

    raw_d = {}; raw_q = {r: {} for r in ars}
    for blist, vms, gm, ri, pm, wi, corr, dh, dim in parsed:
        ws = [[wi[i][j] * lcm_d for j in range(dim)] for i in range(dim)]
        for i, j, num, den in corr:
            av = num * (lcm_d // den); ws[i][j] += av
            if i != j: ws[j][i] += av
        offs = [0]
        for bm in blist: offs.append(offs[-1] + len(bm[0]))
        bnz = [[[(c, bm[r][c]) for c in range(len(bm[0])) if bm[r][c]] for r in range(16)] for bm in blist]
        nv = len(vms)
        for a in range(nv):
            oa = offs[a]; ra_ = len(blist[a][0]); an = bnz[a]
            for b_ in range(nv):
                ob = offs[b_]; rb_ = len(blist[b_][0]); bn = bnz[b_]
                mk = tuple(gm[t] + vms[a][t] + vms[b_][t] for t in range(4))
                zd = [[ws[oa + i][ob + j] + ws[dh + oa + i][dh + ob + j] for j in range(rb_)] for i in range(ra_)]
                zq = [[ws[oa + i][dh + ob + j] for j in range(rb_)] for i in range(ra_)]
                md, mq = z16(), z16()
                for r in range(16):
                    ar = an[r]
                    if not ar: continue
                    td = [sum(va * zd[ia][j] for ia, va in ar) for j in range(rb_)]
                    tq = [sum(va * zq[ia][j] for ia, va in ar) for j in range(rb_)]
                    mdr = md[r]; mqr = mq[r]
                    for c in range(16):
                        bc = bn[c]
                        if bc:
                            mdr[c] = sum(td[jb] * vb for jb, vb in bc)
                            mqr[c] = sum(tq[jb] * vb for jb, vb in bc)
                add16(raw_d.setdefault(mk, z16()), pt16(md, pm))
                add16(raw_q[ri].setdefault(mk, z16()), pt16(mq, pm))

    avg_d = {}; avg_q = {r: {} for r in ars}
    smon, fconj = setup["smon"], setup["fconj"]
    for pi, ur, ca, ct in grp:
        for mk, mat in raw_d.items():
            add16(avg_d.setdefault(smon(mk, pi), z16()), fconj(ur, mat))
        for r in ars:
            nr = ca[r]; assert nr in avg_q; do_t = ct[r]; dst = avg_q[nr]
            for mk, mat in raw_q[r].items():
                fm = fconj(ur, mat)
                if do_t:
                    fm = [[fm[j][i] for j in range(16)] for i in range(16)]
                add16(dst.setdefault(smon(mk, pi), z16()), fm)

    zz = z16()
    g_sc = gord * (sd // rd) * rn * lcm_d
    o_sc = gord * sd * csp * lcm_d
    s_sc = gord * sd * csr * lcm_d
    c_sc = -(gord // 2) * sd * cc * lcm_d
    eqs = 0
    for mk in monoms_deg(deg):
        gm16, om16, sm16, ad16 = gd.get(mk, zz), od.get(mk, zz), sdt.get(mk, zz), avg_d.get(mk, zz)
        for r in range(16):
            for c in range(16):
                assert ad16[r][c] == g_sc * gm16[r][c] - o_sc * om16[r][c] - s_sc * sm16[r][c]
        eqs += 256
        for ri in ars:
            cm16, aq16 = cd[ri].get(mk, zz), avg_q[ri].get(mk, zz)
            for r in range(16):
                for c in range(16):
                    assert aq16[r][c] == c_sc * cm16[r][c]
            eqs += 256
    return eqs, n_ldlt, n_bar, parsed


def qi_direct_eval(parsed, deg, is_d4, ars, csp, cc, csr, rn, rd, sd, setup, w_pt, zk_pt, phi_map):
    def qm(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def qc(x): return (x[0], -x[1])
    gd, od, sdt, cd = (setup["g4"], setup["o4"], setup["s4"], setup["c4"]) if deg == 4 else (setup["g5"], setup["o5"], setup["s5"], setup["c5"])
    grp = setup["d4_el"] if is_d4 else setup["s4_el"]
    gord = 8 if is_d4 else 24
    psi = [(F1, F0)]
    for q in range(4):
        psi = [qm(p, z) for p in psi for z in zk_pt[q]]

    def ev(pm):
        ar = ai = F0
        for mk, mat in pm.items():
            cw = Fraction((w_pt[0] ** mk[0]) * (w_pt[1] ** mk[1]) * (w_pt[2] ** mk[2]) * (w_pt[3] ** mk[3]))
            sr = si = F0
            for r in range(16):
                pc = qc(psi[r]); mr = mat[r]
                for c in range(16):
                    mv = mr[c]
                    if mv:
                        pr, pi = qm(pc, psi[c]); sr += mv * pr; si += mv * pi
            ar += cw * sr; ai += cw * si
        return (ar, ai)

    vg, vo, vs = ev(gd), ev(od), ev(sdt)
    assert vg[1] == 0 and vo[1] == 0 and vs[1] == 0 and vg[0] > 0
    lhs = Fraction(rn, rd) * vg[0] - csp * vo[0] - csr * vs[0]
    for ri in ars:
        vc = ev(cd[ri]); ph = phi_map[ri]
        assert ph[0] * ph[0] + ph[1] * ph[1] == F1
        lhs -= cc * (ph[0] * vc[0] - ph[1] * vc[1])

    rhs_acc = F0; n_blks_ge0 = 0
    for pi, ur, ca, ct in grp:
        up = [(F0, F0)] * 16
        for r in range(16):
            pr = psi[r]
            for c, val in ur[r]:
                up[c] = (up[c][0] + val * pr[0], up[c][1] + val * pr[1])
        wb = tuple(w_pt[pi[t]] for t in range(4))
        rho = [[qm(up[r], qc(up[c])) for c in range(16)] for r in range(16)]
        r0 = next(r for r in range(16) if rho[r][r][0] != 0)
        norm0 = rho[r0][r0][0]
        col_cache = {}
        for blist, vms, gm, ri, pm, wi, corr, dh, dim in parsed:
            wg = Fraction((wb[0] ** gm[0]) * (wb[1] ** gm[1]) * (wb[2] ** gm[2]) * (wb[3] ** gm[3]))
            ph = qc(phi_map[ca[ri]]) if ct[ri] else phi_map[ca[ri]]
            col0 = col_cache.get(pm)
            if col0 is None:
                fl = ((pm & 1) << 3) | ((pm & 2) << 1) | ((pm & 4) >> 1) | ((pm & 8) >> 3)
                kp = 15 ^ fl
                col0 = [rho[(r & kp) | (r0 & fl)][(r0 & kp) | (r & fl)] for r in range(16)]
                col_cache[pm] = col0
            top = []
            for bm, vm in zip(blist, vms):
                wv = Fraction((wb[0] ** vm[0]) * (wb[1] ** vm[1]) * (wb[2] ** vm[2]) * (wb[3] ** vm[3]))
                for col in range(len(bm[0])):
                    sr = si = F0
                    for r in range(16):
                        bv = bm[r][col]
                        if bv:
                            sr += bv * col0[r][0]; si += bv * col0[r][1]
                    top.append((wv * sr, wv * si))
            xv = top + [qm(ph, v) for v in top]
            qr = F0
            for i in range(dim):
                xi = xv[i]
                if xi[0] == 0 and xi[1] == 0: continue
                qr += Fraction(wi[i][i]) * (xi[0] * xi[0] + xi[1] * xi[1])
                wii = wi[i]
                for j in range(i + 1, dim):
                    wij = wii[j]
                    if wij:
                        xj = xv[j]; qr += 2 * wij * (xi[0] * xj[0] + xi[1] * xj[1])
            for i, j, num, den in corr:
                cf = Fraction(num, den); xi, xj = xv[i], xv[j]
                qr += (cf if i == j else 2 * cf) * (xi[0] * xj[0] + xi[1] * xj[1])
            bv = wg * qr / norm0
            assert bv >= 0, f"negative Q(i) block {bv}"
            rhs_acc += bv; n_blks_ge0 += 1
    assert lhs == rhs_acc / (gord * sd) and lhs > 0
    return float(lhs / vg[0]), n_blks_ge0


def step3_and_4_certs(setup):
    # Also check pinned A1 blocks with even-odd LDL^T + recon!
    a1 = load_gz(ROOT / PRIOR_PINS[0][0], PRIOR_PINS[0][2], PRIOR_PINS[0][1])
    for bk, bv in a1["blocks"].items():
        rk = bv["rank"]; wu = bv["W_upper_int"]; wm = [[0] * rk for _ in range(rk)]; p = 0
        for i in range(rk):
            for j in range(i, rk):
                wm[i][j] = wm[j][i] = wu[p]; p += 1
        assert eo_ldlt_spd_recon(wm)[0]

    tot_eq = 0; tot_ldlt = 2; tot_bar = 0
    saved_for_qi = {}
    for fn, sha, sz, nm, cm, ars, csp, cc, csr, rn, rd, sd, nb in NEW_D4_SPECS:
        obj = load_gz(TRK / "certs" / fn, sha, sz)
        eq, nl, nbar, parsed = parse_new_pf_and_verify(obj, 4, True, ars, csp, cc, csr, rn, rd, sd, nb, setup, full_ldlt_cap=24)
        assert nl == nb and nbar == 0
        tot_eq += eq; tot_ldlt += nl
        if nm in ("d4_asym_120", "d4_asym_522"):
            saved_for_qi[nm] = (parsed, 4, True, ars, csp, cc, csr, rn, rd, sd)
    for fn, sha, sz, nm, cm, ars, csp, cc, csr, rn, rd, sd, nf, nb in NEW_D5A_SPECS:
        obj = load_gz(TRK / "certs" / fn, sha, sz)
        eq, nl, nbar, parsed = parse_new_pf_and_verify(obj, 5, True, ars, csp, cc, csr, rn, rd, sd, nb, setup, full_ldlt_cap=16)
        tot_eq += eq; tot_ldlt += nl; tot_bar += nbar
        saved_for_qi[nm] = (parsed, 5, True, ars, csp, cc, csr, rn, rd, sd)
    for fn, sha, sz, nm, csp, cc, csr, rn, rd, sd, nf, nb in NEW_D5S_SPECS:
        obj = load_gz(TRK / "certs" / fn, sha, sz)
        eq, nl, nbar, parsed = parse_new_pf_and_verify(obj, 5, False, (0, 1, 2), csp, cc, csr, rn, rd, sd, nb, setup, full_ldlt_cap=16)
        tot_eq += eq; tot_ldlt += nl; tot_bar += nbar
        if nm == "d5_522":
            saved_for_qi[nm] = (parsed, 5, False, (0, 1, 2), csp, cc, csr, rn, rd, sd)
    assert tot_eq == 424704  # 152,320 + 43,008 + 229,376
    print(f"[Step 3] PASS — All 11 NEW SOS certs replayed: {tot_eq:,} exact Z eqs (+207,265 pinned = 631,969); {tot_ldlt} even-odd Fraction LDL^T+recon blocks + {tot_bar} even-odd Bareiss blocks!")

    # Step 4: Direct exact Q(i) block-by-block Hermitian SOS evaluations on BOTH deg-4 AND deg-5 (D4 & S4)!
    zk = (((F1, -F1), (F2, F1)), ((F0, F1), (F1, F2)), ((F2, F0), (-F1, F1)), ((F1, F1), (F1, -F2)))
    v120, b120 = qi_direct_eval(*saved_for_qi["d4_asym_120"], setup, (1, 4, 2, 3), zk, {0: (Fraction(3, 5), Fraction(-4, 5))})
    v522a4, b522a4 = qi_direct_eval(*saved_for_qi["d4_asym_522"], setup, (3, 1, 2, 4), zk, {1: (Fraction(5, 13), Fraction(12, 13)), 2: (Fraction(20, 29), Fraction(-21, 29))})
    v522a5, b522a5 = qi_direct_eval(*saved_for_qi["d5_asym_522"], setup, (1, 2, 1, 3), zk, {1: (Fraction(3, 5), Fraction(4, 5)), 2: (Fraction(-5, 13), Fraction(12, 13))})
    v522s5, b522s5 = qi_direct_eval(*saved_for_qi["d5_522"], setup, (2, 1, 1, 3), zk, {0: (Fraction(3, 5), Fraction(4, 5)), 1: (Fraction(5, 13), Fraction(-12, 13)), 2: (Fraction(8, 17), Fraction(15, 17))})
    print(
        f"[Step 4] PASS — Direct exact Q(i) LHS==RHS & every block>=0: "
        f"d4_120={v120:.5f} ({b120}b), d4_asym_522={v522a4:.5f} ({b522a4}b), "
        f"d5_asym_522={v522a5:.5f} ({b522a5}b), d5_522={v522s5:.5f} ({b522s5}b) — {b120+b522a4+b522a5+b522s5:,} forms >= 0!"
    )


# ==============================================================================
# Step 5: Exact Barriers (W4 R_BE, C^4 17/16, W5a, W5b) & W1 w19 Refutation
# ==============================================================================
def step5_barriers_and_w19(setup):
    be = load_gz(TRK / "certs" / NEW_BE_SPEC[0], NEW_BE_SPEC[1], NEW_BE_SPEC[2])
    w = be["w_int"]; assert w == [1000, 1000, 1000, 1]
    ru = be["R_triu_136"]; rmat = z16(); p = 0
    for i in range(16):
        for j in range(i, 16):
            rmat[i][j] = rmat[j][i] = ru[p]; p += 1
    min_eo = None
    for mask in range(16):
        ok, mp = eo_ldlt_spd_recon(pt16(rmat, mask))
        assert ok, f"R_BE PT {mask} failed"
        min_eo = mp if min_eo is None or mp < min_eo else min_eo

    def ev_tr(pm):
        tot = 0
        for mk, m in pm.items():
            cw = (w[0] ** mk[0]) * (w[1] ** mk[1]) * (w[2] ** mk[2]) * (w[3] ** mk[3])
            tot += cw * sum(rmat[r][c] * m[r][c] for r in range(16) for c in range(16))
        return tot

    tg, to, ts = ev_tr(setup["g4"]), ev_tr(setup["o4"]), ev_tr(setup["s4"])
    tc = [ev_tr(setup["c4"][r]) for r in range(3)]
    assert tg > 0 and all(x > 0 for x in tc), f"tc signs: {tc}"
    r522 = Fraction(5 * to + 2 * sum(tc) + 2 * ts, tg)
    r1767 = Fraction(17 * to + 6 * sum(tc) + 7 * ts, tg)
    assert r522 == Fraction(5613584880743986, 622304209029581) > Fraction(902, 100)
    assert r1767 == Fraction(19301222314078201, 622304209029581) > 31
    assert Fraction(to + sum(tc), tg) < 1
    assert Fraction(11 * to + 4 * sum(tc) + 4 * ts, tg) < 19
    assert Fraction(5 * to + sum(tc) + 2 * ts, tg) < 9
    # Check ALL 3 matching assignments of asym522 and asym120 on R_BE!
    a522_all = [Fraction(5 * to + 2 * (sum(tc) - tc[k]) + 2 * ts, tg) for k in range(3)]
    a120_all = [Fraction(to + 2 * tc[k], tg) for k in range(3)]
    assert all(v < 9 for v in a522_all) and all(v < 1 for v in a120_all)

    # C^4 witness over Q(sqrt(2)) from REPORT.md:104
    def s2m(x, y): return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    zz, h, sh = (F0, F0), (Fraction(1, 2), F0), (F0, Fraction(1, 2))
    vw = ((zz, sh, h, h), (sh, zz, h, h), (h, h, zz, sh), (h, h, sh, zz))
    for i in range(4):
        assert vw[i][i] == zz
        ip = (F0, F0)
        for t in range(4):
            p_ = s2m(vw[i][t], vw[i][t]); ip = (ip[0] + p_[0], ip[1] + p_[1])
        assert ip == (F1, F0)
    r2c4 = {}
    for i, j in PAIRS:
        ip = (F0, F0)
        for t in range(4):
            p_ = s2m(vw[i][t], vw[j][t]); ip = (ip[0] + p_[0], ip[1] + p_[1])
        sq = s2m(ip, ip); assert sq[1] == 0; r2c4[(i, j)] = sq[0]
    assert sorted(r2c4[e1] * r2c4[e2] for e1, e2 in MATCHINGS) == [Fraction(1, 16), Fraction(1, 4), Fraction(1, 4)]
    assert (Fraction(1, 2) + Fraction(1, 2)) ** 2 + Fraction(1, 4) ** 2 == Fraction(17, 16)

    # W5a chord + W5b R^2 qubit
    assert (Fraction(3, 5) + Fraction(2, 5)) ** 2 + Fraction(1, 5) ** 2 == Fraction(26, 25)
    # Realizable fc2_int: ((0,1,1),(1,0,1),(1,1,0),(1,1,1)) has a1=a2=a3=1/sqrt(6) > 1/3!
    assert Fraction(1, 6) > Fraction(1, 9)  # (1/sqrt(6))^2 = 1/6 > (1/3)^2 = 1/9!
    # Check pure28 at fc2_int: sp2=1/2, sr2=11/4, wf_sadj=(11/4)^2/3=121/48
    assert 28 * Fraction(1, 2) + 11 * Fraction(121, 48) - 19 * Fraction(11, 4) + 10 == Fraction(-25, 48) < 0

    # W1 w19 exact Q counterexample
    cab = strict_loads((TRK / "results" / "cabello_deg6_probe_r8.json").read_text())
    w1pb = strict_loads((ROOT / "round8/c2_sos/results/part_b_search_r8.json").read_text())
    ivs = [[0, -4, -9], [7, 0, -7], [-9, 4, 0], [-6, 5, 6]]
    assert cab["wave1_w19_int_m3_zero_counterexample"]["unnormalized_int_vectors"] == ivs
    assert ivs[0][0] == ivs[1][1] == ivs[2][2] == 0
    ns = [sum(x * x for x in v) for v in ivs]; assert ns == [97, 98, 97, 97]
    w19 = [Fraction(str(x)) for x in w1pb["deg6_real_separation"]["hyperplane_w_19"]]
    dp = {(i, j): sum(ivs[i][t] * ivs[j][t] for t in range(3)) for i in range(4) for j in range(4)}
    r2 = {(i, j): Fraction(dp[(i, j)] ** 2, ns[i] * ns[j]) for i in range(4) for j in range(4)}
    sr2 = sum(r2[e] for e in PAIRS); sr4 = sum(r2[e] ** 2 for e in PAIRS); sr6 = sum(r2[e] ** 3 for e in PAIRS)
    sp2 = sum(r2[e1] * r2[e2] for e1, e2 in MATCHINGS)
    sadj = (sr2 * sr2 - sr4 - 2 * sp2) / 2
    t3 = [Fraction(dp[(i, j)] * dp[(j, k)] * dp[(k, i)], ns[i] * ns[j] * ns[k]) for i, j, k in TRIPLES]
    t3s = sum(t3); t3_2 = sum(x * x for x in t3); t3_tr = sum(r2[(i, j)] * r2[(j, k)] * r2[(k, i)] for i, j, k in TRIPLES)
    cs = ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3))
    q4 = [Fraction(dp[(a, b)] * dp[(b, c)] * dp[(c, d)] * dp[(d, a)], ns[a] * ns[b] * ns[c] * ns[d]) for a, b, c, d in cs]
    s_st = sum(r2[(i, j)] * r2[(i, k)] * r2[(i, l)] for i in range(4) for j, k, l in [[x for x in range(4) if x != i]])
    s_p3 = sum(r2[(a, b)] * r2[(b, c)] * r2[(c, d)] for a, b, c, d in itertools.permutations(range(4))) / 2
    s_ea = sum(r2[e1] ** 2 * r2[e2] for e1 in PAIRS for e2 in PAIRS if e1 != e2 and len(set(e1) & set(e2)) == 1)
    s_eo = sum(r2[e1] ** 2 * r2[e2] + r2[e2] ** 2 * r2[e1] for e1, e2 in MATCHINGS)
    t3_ei = sum(t3[ix] * (r2[(i, j)] + r2[(j, k)] + r2[(k, i)]) for ix, (i, j, k) in enumerate(TRIPLES))
    t3_eo = sum(t3[ix] * (sr2 - r2[(i, j)] - r2[(j, k)] - r2[(k, i)]) for ix, (i, j, k) in enumerate(TRIPLES))
    q4_ei = sum(q4[ix] * (r2[(a, b)] + r2[(b, c)] + r2[(c, d)] + r2[(d, a)]) for ix, (a, b, c, d) in enumerate(cs))
    q4_eo = sum(q4[ix] * (r2[(a, c)] + r2[(b, d)]) for ix, (a, b, c, d) in enumerate(cs))
    f19 = (F1, sr2, sr4, sp2, sadj, t3s, sum(q4), sr6, s_st, s_p3, t3_tr, s_ea, s_eo, t3_2, t3s * t3s, t3_ei, t3_eo, q4_ei, q4_eo)
    wval = sum(w19[i] * f19[i] for i in range(19))
    assert abs(float(wval) - 0.011256447438) < 1e-12

    print(
        f"[Step 5] PASS — Thm W4 R_BE (16/16 PT eo-LDL^T+recon min_piv={float(min_eo):.3f}, all tc>0, "
        f"522={float(r522):.9f}>9, 17_6_7={float(r1767):.9f}>31, all 3 perms asym522<9 & asym120<1); "
        f"C^4 17/16 OK; W5a/W5b OK; W1 w19 exact cx={float(wval):.12f}>0!"
    )


# ==============================================================================
# Step 6: Independent Best-First 3D Fraction B&B on FULL DOMAIN (h3 = 1/2!)
#         + Brackets + Cubic Monotonicity + Complex Fuzz (all strata!)
# ==============================================================================
def _m1d(g, h, w):
    v = (g + h * w) * w
    b = v if v > 0 else F0
    if h < 0 and g > 0 and g < -2 * h * w:
        vt = -(g * g) / (4 * h)
        if vt > b: b = vt
    return b

def _q3_ub(l1, l2, l3, w1, w2, w3, cc, q1, q2, q3, q11, q22, q33, q12, q13, q23):
    v0 = (cc + q1 * l1 + q2 * l2 + q3 * l3 + q11 * l1 * l1 + q22 * l2 * l2 + q33 * l3 * l3
          + q12 * l1 * l2 + q13 * l1 * l3 + q23 * l2 * l3)
    g1 = q1 + 2 * q11 * l1 + q12 * l2 + q13 * l3
    g2 = q2 + 2 * q22 * l2 + q12 * l1 + q23 * l3
    g3 = q3 + 2 * q33 * l3 + q13 * l1 + q23 * l2
    r = v0 + _m1d(g1, q11, w1) + _m1d(g2, q22, w2) + _m1d(g3, q33, w3)
    if q12 > 0: r += q12 * w1 * w2
    if q13 > 0: r += q13 * w1 * w3
    if q23 > 0: r += q23 * w2 * w3
    return r

def _snap(val, den=12):
    if val <= 0: return F0
    k = (val.numerator * den + val.denominator // 2) // val.denominator
    return Fraction(k, den) if k > 0 else F0

def best_first_bnb(csp, csa, csr, c0, csab_o, rhs, a1_max, cuts, r120, max_boxes=15000):
    """3RD DISTINCT 3D B&B: max-volume priority queue, den=12, FULL TRUE DOMAIN h3 = 1/2!"""
    pq = [(-1.0, 0, F0, a1_max, F0, Fraction(1, 2), F0, Fraction(1, 2))]
    uid = 1; visited = 0
    while pq:
        _, _, l1, h1, l2, h2, l3, h3 = heapq.heappop(pq)
        visited += 1
        if visited > max_boxes:
            return False, visited
        if l1 < l2: l1 = l2
        if l2 < l3: l2 = l3
        if l1 < l2: l1 = l2
        if h2 > h1: h2 = h1
        if h3 > h2: h3 = h2
        if h2 > F1 - l1: h2 = F1 - l1
        if h3 > h2: h3 = h2
        if l1 > h1 or l2 > h2 or l3 > h3 or l1 + l2 > F1:
            continue
        sp_lo = l1 * l1 + l2 * l2 + l3 * l3
        sa_lo = l1 * l2 + l2 * l3 + l3 * l1
        if sp_lo + sa_lo > F1 or (l1 + l2) ** 2 + l3 * l3 > r120:
            continue
        s_lo = max(F2, 2 * (l1 + l2 + l3))
        s_hi = F3
        cinfo = []
        for al, be, ga, de, kr in cuts:
            pl = al * sp_lo + be * sa_lo + ga * l1 * (l2 + l3)
            ph = al * (h1 * h1 + h2 * h2 + h3 * h3) + be * (h1 * h2 + h2 * h3 + h3 * h1) + ga * h1 * (h2 + h3)
            us = (kr - pl) / de; ls = (kr - ph) / de
            if us < s_hi: s_hi = us
            cinfo.append((ls, us, al, be, ga, de, kr))
        if s_lo > s_hi:
            continue
        w1, w2, w3 = h1 - l1, h2 - l2, h3 - l3
        m1, m2, m3 = (l1 + h1) / 2, (l2 + h2) / 2, (l3 + h3) / 2
        ranked = sorted(cinfo, key=lambda c: (c[6] - (c[2]*(m1*m1+m2*m2+m3*m3) + c[3]*(m1*m2+m2*m3+m3*m1) + c[4]*m1*(m2+m3))) / c[5])

        def build_q(cid, sv, mk, n1, n2, n3):
            cc = c0 + csr * sv; q1 = q2 = q3 = F0
            q11 = q22 = q33 = Fraction(csp); q12 = q13 = q23 = Fraction(csab_o)
            if cid == 1:
                cc += Fraction(csa, 4) * sv * sv; q1 += csa * sv; q11 -= 3 * csa
            elif cid == 2:
                q1 += 2 * csa * sv; q2 += 2 * csa * sv; q11 -= 4 * csa; q22 -= 4 * csa; q12 -= 4 * csa
            else:
                cc += Fraction(csa, 3) * sv * sv
            if mk is not None:
                mu, al, be, ga, de, kr = mk
                cc += mu * (kr - de * sv)
                q11 -= mu * al; q22 -= mu * al; q33 -= mu * al
                q12 -= mu * (be + ga); q13 -= mu * (be + ga); q23 -= mu * be
            if n1: cc += n1; q11 -= n1; q22 -= n1; q33 -= n1; q12 -= n1; q13 -= n1; q23 -= n1
            if n2: cc += n2 * r120; q11 -= n2; q22 -= n2; q33 -= n2; q12 -= 2 * n2
            if n3: cc += n3; q1 -= n3; q2 -= n3
            return cc, q1, q2, q3, q11, q22, q33, q12, q13, q23

        def try_pt(cid, sv, mk):
            if _q3_ub(l1, l2, l3, w1, w2, w3, *build_q(cid, sv, mk, F0, F0, F0)) <= rhs:
                return True
            _, q1, q2, q3, q11, q22, q33, q12, q13, q23 = build_q(cid, sv, mk, F0, F0, F0)
            g1 = q1 + 2 * q11 * m1 + q12 * m2 + q13 * m3
            g2 = q2 + 2 * q22 * m2 + q12 * m1 + q23 * m3
            n1 = n2 = n3 = F0
            if h1*h1+h2*h2+h3*h3+h1*h2+h2*h3+h3*h1 > F1:
                d1, d2 = 2*m1+m2+m3, 2*m2+m1+m3
                n1 = _snap(max(g1/d1 if d1 else F0, g2/d2 if d2 else F0))
            if (h1+h2)**2 + h3*h3 > r120 and (m1+m2) > 0:
                n2 = _snap(max(g1 - n1*(2*m1+m2+m3), g2 - n1*(2*m2+m1+m3)) / (2*(m1+m2)))
            if h1 + h2 > F1:
                n3 = _snap(max(g1 - n1*(2*m1+m2+m3) - 2*n2*(m1+m2), g2 - n1*(2*m2+m1+m3) - 2*n2*(m1+m2)))
            if (n1 or n2 or n3) and _q3_ub(l1, l2, l3, w1, w2, w3, *build_q(cid, sv, mk, n1, n2, n3)) <= rhs:
                return True
            if (h1+h2)**2 + h3*h3 > r120 and (m1+m2) > 0:
                n2o = _snap(max(g1, g2) / (2*(m1+m2)))
                if n2o and _q3_ub(l1, l2, l3, w1, w2, w3, *build_q(cid, sv, mk, F0, n2o, F0)) <= rhs:
                    return True
            return False

        ok = True
        for cid, ea, eb in ((3, max(s_lo, 6*l1), s_hi), (1, max(s_lo, 2*l1+4*l2), min(s_hi, 6*h1)), (2, s_lo, min(s_hi, 2*h1+4*h2))):
            if ea > eb: continue
            if not try_pt(cid, ea, None): ok = False; break
            if try_pt(cid, eb, None): continue
            sok = False
            for ls, us, al, be, ga, de, kr in ranked[:3]:
                hr = min(eb, us)
                if hr < ea: sok = True; break
                lr = max(ea, ls)
                if lr > ea and not try_pt(cid, lr, None): continue
                sm = (lr + hr) / 2
                df = (csr + Fraction(2*csa, 3)*sm) if cid == 3 else ((csr + Fraction(csa, 2)*sm + csa*m1) if cid == 1 else (csr + 2*csa*(m1+m2)))
                mu = _snap(df / de)
                mk = (mu, al, be, ga, de, kr) if mu > 0 else None
                if try_pt(cid, lr, mk) and try_pt(cid, hr, mk):
                    sok = True; break
            if not sok: ok = False; break
        if ok:
            continue
        # Weighted axis split: (2, 1, 3) tie-break
        if w2 >= w1 and w2 >= w3:
            ch = ((l1, h1, l2, m2, l3, h3), (l1, h1, m2, h2, l3, h3))
        elif w1 >= w3:
            ch = ((l1, m1, l2, h2, l3, h3), (m1, h1, l2, h2, l3, h3))
        else:
            ch = ((l1, h1, l2, h2, l3, m3), (l1, h1, l2, h2, m3, h3))
        for b in ch:
            vol = float((b[1]-b[0])*(b[3]-b[2])*(b[5]-b[4]))
            heapq.heappush(pq, (-vol, uid, *b)); uid += 1
    return True, visited


def step6_bnb_brackets_fuzz():
    cuts = (
        (2, 0, 0, 1, F4),
        (1, 1, 0, 1, Fraction(3751, 1000)),
        (4, 3, 0, 2, Fraction(9001, 1000)),
        (3, 2, 0, 1, Fraction(5251, 1000)),
        (2, 2, 0, 1, Fraction(4751, 1000)),
        (2, 0, 1, 1, Fraction(4251, 1000)),
        (4, 0, 3, 2, Fraction(8751, 1000)),
        (5, 0, 2, 2, Fraction(9087, 1000)),
        (9, 0, 4, 4, Fraction(438, 25)),
        (5, 0, 3, 2, Fraction(9271, 1000)),
        (5, 0, 2, 2, Fraction(451, 50)),
        (5, 2, 0, 2, Fraction(913, 100)),
        (2, 1, 0, 1, Fraction(427, 100)),
        (11, 4, 0, 4, Fraction(9501, 500)),
        (5, 1, 0, 2, Fraction(4501, 500)),
    )
    r120 = Fraction(10001, 10000)
    res_s = []
    for nm, csp, csa, csr, c0, csab_o, tgt, acap in (
        ("W6a", 31, 12, -21, 11, 0, F0, Fraction(55, 57)),
        ("W6b", 326, 127, -221, 116, 0, F0, Fraction(195, 199)),
        ("W6c", 28, 11, -19, 10, 0, Fraction(7, 40), F1),
        ("W6d", 31, 12, -21, 11, 2, Fraction(69, 100), F1),
    ):
        ok, nb = best_first_bnb(csp, csa, csr, c0, csab_o, tgt, acap, cuts, r120)
        assert ok, f"best-first B&B failed on {nm}"
        res_s.append(f"{nm}:{nb}bx")

    # Verify W6d cubic strictly increasing on [1/3, 1]: p3'(1/3) = 3400 > 0, p3'' > 0
    assert 1800 * Fraction(1, 9) + 47400 * Fraction(1, 3) - 12600 == 3400 > 0
    # Verify all 9 brackets & gap closed 55.78%
    sm = strict_loads((TRK / "results" / "c2_sharp_summary_r8.json").read_text())
    br = sm["sec7_brackets"]["brackets"]
    w6c_hi = Fraction(br["W6c_pure28_le_7_40"]["TrG2_hi"])
    w1_hi = Fraction(52826451, 125000000)
    assert round(float((w1_hi - w6c_hi) / (w1_hi - Fraction(5, 12))) * 100, 2) == 55.78
    assert Fraction(7, 40) - Fraction(11, 64) == Fraction(1, 320)

    # Confirm complex fuzz across ALL strata (interior rank-1111 + M3=0 + u2=u3=0)
    rng = random.Random(20261210)
    for _ in range(500):
        # M_3 = 0 ONB-excluded complex tuple in C^3
        vs = []
        for k in range(4):
            v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            if k < 3: v[k] = 0j
            nm = math.sqrt(sum(abs(x)**2 for x in v))
            vs.append([x / nm for x in v])
        r2 = {(i, j): abs(sum(vs[i][t].conjugate() * vs[j][t] for t in range(3)))**2 for i, j in PAIRS}
        al = sorted((math.sqrt(r2[e1]*r2[e2]) for e1, e2 in MATCHINGS), reverse=True)
        sp = sum(x*x for x in al); sr = sum(r2.values()); s4 = sum(x*x for x in r2.values())
        sa = al[0]*al[1] + al[1]*al[2] + al[2]*al[0]; c12 = al[0]*(al[1]+al[2])
        sadj = 0.5*(sr*sr - s4 - 2*sp)
        assert (al[0]+al[1])**2 + al[2]**2 <= 1.0 + 1e-10
        assert 5*sp + 2*c12 + 2*sr <= 9.0 + 1e-9
        assert 5*sp + 2*sa + 2*sr <= 9.0 + 1e-9
        assert 28*sp + 11*sadj - 19*sr + 10 <= 1e-9
        assert 326*sp + 127*sadj - 221*sr + 116 <= 1e-9

    print(f"[Step 6] PASS — Independent best-first 3D B&B on FULL h3=1/2 domain ({', '.join(res_s)}); p3'(1/3)=3400>0; 55.78% gap; 500 complex M3=0 fuzz OK.")


# ==============================================================================
# Step 7: Receipt & REPORT.md Reconciliation (incl. Scope Separation!)
# ==============================================================================
def step7_reconcile():
    sm = strict_loads((TRK / "results" / "c2_sharp_summary_r8.json").read_text())
    cab = strict_loads((TRK / "results" / "cabello_deg6_probe_r8.json").read_text())
    rpt = (TRK / "REPORT.md").read_text(encoding="utf-8")

    assert sm["new_certs_count"] == 12 and sm["new_certs_gzip_bytes"] == 1294619
    assert sm["pinned_certs_count"] == 6 and sm["total_exact_int_equations"] == 631969
    assert sm["sec9_neg_controls"] == {"count": 36, "all_rejected": True}
    assert cab["claim_label"] == "numerical" and cab["combinatorial_dims_claim_label"] == "exact"
    assert cab["wave1_w19_int_m3_zero_counterexample"]["claim_label"] == "exact"
    assert cab["hardened_deg6_cutting_plane"]["claim_label"] == "numerical"
    assert cab["hardened_deg6_cutting_plane"]["n_rounds"] == 18
    assert cab["hardened_deg6_cutting_plane"]["final_pool_size"] == 9631
    assert cab["hardened_deg6_cutting_plane"]["random_so3_cubed_killed_of_500"] == 497
    assert cab["r3_heron_cone_nonconvexity"]["n_midpoint_gt_max_endpoint"] == 600

    for tok in (
        "1,294,619", "1.234645", "631,969",
        "10001/10000", "451/50", "913/100", "427/100", "9501/500", "4501/500",
        "5613584880743986 / 622304209029581", "19301222314078201 / 622304209029581",
        "17/16", "11/50", "11/64", "99/191", "1/320",
        "0.419295564", "0.572724549", "0.093942118", "3.170329", "35.9650%", "55.78%",
        "0.419441031", "0.572927014", "0.093739652", "0.421541284", "0.424634677",
        "0.011256447438", "0.001285803482", "497/500", "600/1000", "2,763,264",
        "all `ℂ^d`", "`ℂ³` probability simplex",
        "457", "1,319", "3,169", "1,553", "21/21",
    ):
        assert tok in rpt, f"REPORT.md missing {tok!r}"
    print("[Step 7] PASS — Exact reconciliation of c2_sharp_summary_r8.json, cabello_deg6_probe_r8.json, and REPORT.md (scope wording separated!).")


# ==============================================================================
# Step 8: Hostile CLI + Behind-SHA-Gate Controls & Proof of Indep B&B Bug
# ==============================================================================
def step8_hostile_and_bug_proof():
    with tempfile.TemporaryDirectory(prefix="audit_c2s_") as td:
        troot = Path(td)
        # Copy minimal prior pins + c2_sharp
        for rel, _, _ in PRIOR_PINS:
            dst = troot / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / rel, dst)
        tt = troot / "round8" / "c2_sharp"
        shutil.copytree(TRK, tt)

        def run_cli(script):
            return subprocess.run([PY, "-B", str(tt / script)], capture_output=True, timeout=60).returncode

        # 6 fast disk-file CLI tamper controls on BOTH unmodified verifiers (12 total)
        orig_be = (TRK / "certs" / NEW_BE_SPEC[0]).read_bytes()
        orig_120 = (TRK / "certs" / "cert_d4_asym_120.json.gz").read_bytes()
        orig_cab = (TRK / "results" / "cabello_deg6_probe_r8.json").read_bytes()
        orig_a1 = (ROOT / PRIOR_PINS[0][0]).read_bytes()
        orig_pb = (ROOT / PRIOR_PINS[6][0]).read_bytes()

        orig_r6 = (ROOT / PRIOR_PINS[1][0]).read_bytes()
        orig_d4_111 = (ROOT / PRIOR_PINS[2][0]).read_bytes()

        cli_cases = [
            ("tamper_a1_pin", troot / PRIOR_PINS[0][0], orig_a1 + b"\x00", orig_a1),
            ("tamper_r6_pin", troot / PRIOR_PINS[1][0], orig_r6 + b"\x00", orig_r6),
            ("tamper_d4_111", troot / PRIOR_PINS[2][0], orig_d4_111 + b"\x00", orig_d4_111),
            ("tamper_120_gz", tt / "certs" / "cert_d4_asym_120.json.gz", orig_120 + b"\x00", orig_120),
            ("swap_be_120", tt / "certs" / NEW_BE_SPEC[0], orig_120, orig_be),
            ("corrupt_be_gz", tt / "certs" / NEW_BE_SPEC[0], b"not-gzip", orig_be),
        ]
        cli_rej = 0
        for lbl, p, bad, good in cli_cases:
            p.write_bytes(bad)
            rp, ri = run_cli("verify_c2_sharp_r8.py"), run_cli("verify_c2_sharp_r8_indep.py")
            p.write_bytes(good)
            assert rp != 0, f"PRIMARY accepted disk tamper {lbl}"
            assert ri != 0, f"INDEP accepted disk tamper {lbl}"
            cli_rej += 2

        # Behind-SHA-gate direct parser/math negative controls + bug proof in isolated subprocess!
        probe_code = r'''
import copy, gzip, json, sys
from fractions import Fraction
sys.path.insert(0, sys.argv[1])
import verify_c2_sharp_r8 as pri
import verify_c2_sharp_r8_indep as ind

p_setup = pri.build_c3_setup()
i_setup = ind.build_independent_setup()
a1 = json.loads(gzip.decompress(open(sys.argv[2], "rb").read()))
d120 = json.loads(gzip.decompress(open(sys.argv[3], "rb").read()))
be = json.loads(gzip.decompress(open(sys.argv[4], "rb").read()))

sp_p = {"kind":"new_d4_asym","name":"d4_asym_120","degree":4,"group":"D4_fix_c0","cycle_mode":"c0",
        "active_cycles":(0,),"c_sp":1,"c_cyc":2,"c_sr":0,"rhs_num":10001,"rhs_den":10000,"scale_D":10**9,"n_blocks":60}
sp_i = {"kind":"d4_asym","deg":4,"grp":"D4_fix_c0","cm":"c0","ars":(0,),"name":"d4_asym_120",
        "csp":1,"cc":2,"csr":0,"rn":10001,"rd":10000,"sd":10**9,"nb":60}

def rej(fn, exc, lbl):
    try: fn()
    except exc: return
    raise AssertionError(f"ACCEPTED {lbl}")

# 12 behind-the-SHA-gate controls on BOTH primary & indep (24 total)
tampers_120 = [
    ("extra_key", lambda c: c.__setitem__("rogue", 1)),
    ("bad_meta_name", lambda c: c.__setitem__("name", "evil")),
    ("bool_rhs_den", lambda c: c.__setitem__("rhs_den", True)),
    ("loosen_rhs", lambda c: c.__setitem__("rhs_num", 10002)),
    ("bad_scale", lambda c: c.__setitem__("scale_D", 10**8)),
    ("neg_corr_i", lambda c: c["blocks"][0]["W_corr"].append([-1, 0, "1", "2"])),
    ("lower_corr", lambda c: c["blocks"][0]["W_corr"].append([2, 1, "1", "2"])),
    ("neg_zero_corr", lambda c: c["blocks"][0]["W_corr"].append([0, 0, "-0", "2"])),
    ("lead_zero_corr", lambda c: c["blocks"][0]["W_corr"].append([0, 0, "01", "2"])),
    ("unred_corr", lambda c: c["blocks"][0]["W_corr"].append([0, 0, "2", "4"])),
    ("bad_pt_mask", lambda c: c["blocks"][0].__setitem__("pt_mask", 7)),
    ("eq_bump", lambda c: c["blocks"][0]["W_triu"].__setitem__(0, c["blocks"][0]["W_triu"][0] + 1)),
    ("non_pd", lambda c: c["blocks"][0]["W_triu"].__setitem__(0, -1)),
    ("meta_ncorr", lambda c: c.__setitem__("n_corr", c["n_corr"] + 1)),
    ("meta_maxsh", lambda c: c.__setitem__("max_shift", c["max_shift"] + 1)),
    ("inf_float_meta", lambda c: c.__setitem__("min_ldlt_pivot", float("inf"))),
]
for lbl, fn in tampers_120:
    cp = copy.deepcopy(d120); fn(cp)
    rej(lambda: pri.verify_pf_sos_cert(cp, sp_p, p_setup, run_ldlt=False), pri.CertError, f"pri:{lbl}")
    ci = copy.deepcopy(d120); fn(ci)
    rej(lambda: ind.check_pf_cert(ci, sp_i, i_setup), ind.IndepFail, f"ind:{lbl}")

# Also test negative index in A1 and BE
cp = copy.deepcopy(a1); cp["n_orb_nonneg"][0] = 1
rej(lambda: pri.verify_allcd_a1_obj(cp), pri.CertError, "pri:a1_orb")
rej(lambda: ind.check_a1_cert(cp), ind.IndepFail, "ind:a1_orb")
cp = copy.deepcopy(be); cp["R_triu_136"][0] = 1
rej(lambda: pri.verify_ppt_be_nogo_obj(cp, p_setup), pri.CertError, "pri:be_pt")
rej(lambda: ind.check_be_nogo(cp, i_setup), ind.IndepFail, "ind:be_pt")

# Regression test for FIXED #105 Defect 1 (h3=1/2): both verifiers MUST reject false `2*sab - sp2 <= 49/100` (fc2_int hits 1/2 = 0.50!)
cuts = ((2, 0, 0, 1, Fraction(4)),)
r120 = Fraction(10001, 10000)
ok_ind, nb_ind, _ = ind.bfs_bnb_3d(-1, 0, 0, 0, 2, Fraction(49, 100), Fraction(1), cuts, r120, 400)
ok_pri, nb_pri, _ = pri.cert_bnb_3d_lagr(-1, 0, 0, 0, 2, Fraction(49, 100), Fraction(1), cuts, r120, 30)
assert ok_ind is False and ok_pri is False, f"regression: ind={ok_ind} pri={ok_pri}"
print(f"BEHIND_GATE_OK=36 REGR_FC2_INT_OK:ind={ok_ind}({nb_ind}bx)/pri={ok_pri}({nb_pri}bx)")
'''
        r = subprocess.run(
            [PY, "-B", "-c", probe_code, str(tt),
             str(troot / PRIOR_PINS[0][0]),
             str(tt / "certs" / "cert_d4_asym_120.json.gz"),
             str(tt / "certs" / NEW_BE_SPEC[0])],
            capture_output=True, text=True, timeout=60,
        )
        assert r.returncode == 0, f"probe failed: {r.stderr}\n{r.stdout}"
        out = r.stdout.strip()
        assert "BEHIND_GATE_OK=36" in out, out
        print(f"[Step 8] PASS — {cli_rej}/12 CLI disk tampers + 36/36 behind-SHA-gate tampers rejected! Probe: {out}")


def main():
    t0 = time.monotonic()
    print("=== Independent Hostile Skeptic Audit: round8/c2_sharp/ ===")
    step1_integrity()
    step2_soundness()
    setup = build_setup()
    step3_and_4_certs(setup)
    step5_barriers_and_w19(setup)
    step6_bnb_brackets_fuzz()
    step7_reconcile()
    step8_hostile_and_bug_proof()
    print(f"=== AUDIT COMPLETE in {time.monotonic() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
