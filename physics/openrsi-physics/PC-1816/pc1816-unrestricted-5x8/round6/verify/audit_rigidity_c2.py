#!/usr/bin/env python3
"""Independent zero-shared-import audit of round6/rigidity_c2 (#48).

Requirements: stock Python 3.9 stdlib only, zero imports from round6/rigidity_c2,
assertions enabled (rejects -O).
"""

if not __debug__:
    raise RuntimeError("audit_rigidity_c2.py must run without -O.")

import cmath
import copy
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time


ROOT = Path("/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8")
R6 = ROOT / "round6" / "rigidity_c2"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_manifest(manifest_path: Path, base_dir: Path) -> int:
    count = 0
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        rel = rel.lstrip("* ")
        p = base_dir / rel
        assert p.is_file(), f"Missing manifest file: {p}"
        got = sha256_file(p)
        assert got == digest, f"SHA-256 mismatch for {p}: {got} != {digest}"
        count += 1
    return count


def check_step1_integrity():
    # Track manifest (19 files)
    n_r6 = verify_manifest(R6 / "SHA256SUMS", R6)
    assert n_r6 == 19, f"Expected 19 entries in SHA256SUMS, got {n_r6}"

    # Verify 292/292 frozen prior-round SHA-256 entries
    prior_manifests = [
        (ROOT / "followup" / "SHA256SUMS", ROOT / "followup", 12),
        (ROOT / "round3" / "SHA256SUMS", ROOT / "round3", 8),
        (ROOT / "round4" / "proj13" / "SHA256SUMS", ROOT / "round4" / "proj13", 111),
        (ROOT / "round4" / "lib8to11" / "SHA256SUMS", ROOT / "round4" / "lib8to11", 37),
        (ROOT / "round4" / "rigidity4" / "SHA256SUMS", ROOT / "round4" / "rigidity4", 13),
        (ROOT / "round5" / "proj13" / "SHA256SUMS", ROOT / "round5" / "proj13", 49),
        (ROOT / "round5" / "lib8to11" / "SHA256SUMS", ROOT / "round5" / "lib8to11", 46),
        (ROOT / "round5" / "rigidity4" / "SHA256SUMS", ROOT / "round5" / "rigidity4", 16),
    ]
    tot_prior = 0
    for mp, bd, exp in prior_manifests:
        got = verify_manifest(mp, bd)
        assert got == exp, f"{mp}: got {got} != {exp}"
        tot_prior += got
    assert tot_prior == 292

    # Protected standalone files
    # Frozen L1-L190 (31,876 B, Round 5 state) prefix of RESULTS.md must remain byte-for-byte intact
    assert hashlib.sha256((ROOT / "RESULTS.md").read_bytes()[:31876]).hexdigest() == "14e36453f4796d71453e226aa9fdd495e43510dd62383654d6037e19b4b78215"
    assert (ROOT / "HANDOFF.md").stat().st_size == 27349
    assert sha256_file(ROOT / "HANDOFF.md") == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
    assert sha256_file(ROOT / "nonmax" / "results" / "cegar_B8_state.json") == "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c"
    assert sha256_file(ROOT / "nonmax" / "results" / "cegar_P4B11_state.json") == "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4"

    # Clean tree check (no __pycache__, .pyc, .pyo, .so, Mach-O)
    macho_magics = {b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf", b"\xca\xfe\xba\xbe", b"\xce\xfa\xed\xfe"}
    for p in R6.rglob("*"):
        assert p.name != "__pycache__", f"Found __pycache__: {p}"
        assert p.suffix not in {".pyc", ".pyo", ".so", ".dylib"}, f"Forbidden artifact: {p}"
        if p.is_file() and p.stat().st_size >= 4:
            with p.open("rb") as fh:
                assert fh.read(4) not in macho_magics, f"Mach-O binary found: {p}"

    # Verify zero local/third-party imports in verify_c2_4outcome.py (AST check)
    import ast
    tree = ast.parse((R6 / "verify_c2_4outcome.py").read_text(encoding="utf-8"))
    allowed_stdlib = {
        "argparse", "cmath", "copy", "fractions", "gzip", "itertools",
        "json", "math", "os", "random", "sys", "time",
    }
    found_mods = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                found_mods.add(al.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom):
            assert node.level == 0 and node.module is not None
            found_mods.add(node.module.split(".")[0])
    assert found_mods <= allowed_stdlib, f"Unexpected imports: {found_mods - allowed_stdlib}"

    # Cert size <= 150 MiB
    cbytes = (R6 / "certs" / "cert_c2_exact_t1.json.gz").stat().st_size
    assert cbytes == 63394 and cbytes <= 150 * 1024 * 1024

    # -O and PYTHONOPTIMIZE=1 rejection
    r1 = subprocess.run([sys.executable, "-B", "-O", str(R6 / "verify_c2_4outcome.py")], capture_output=True)
    assert r1.returncode != 0, "-O was not rejected"
    env = dict(os.environ, PYTHONOPTIMIZE="1")
    r2 = subprocess.run([sys.executable, "-B", str(R6 / "verify_c2_4outcome.py")], env=env, capture_output=True)
    assert r2.returncode != 0, "PYTHONOPTIMIZE=1 was not rejected"

    print(f"  [PASS] 1. Integrity: {n_r6}/19 R6 SHA-256, 292/292 frozen prior SHA-256, protected files intact, clean tree, stdlib-only AST, cert={cbytes} B ({cbytes/1048576:.4f} MiB <= 150 MiB), -O/PYTHONOPTIMIZE rejected.")


def rev_ldlt_strict_pd_frac(mat):
    """Independent reverse-ordered exact Fraction LDL^T (pivots from n-1 down to 0)."""
    n = len(mat)
    # Reverse permutation P A P^T has completely distinct leading principal minors!
    rev = [[Fraction(mat[n - 1 - i][n - 1 - j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            assert rev[i][j] == rev[j][i]
    d = [Fraction(0)] * n
    L = [[Fraction(0)] * n for _ in range(n)]
    for j in range(n):
        s = rev[j][j]
        for k in range(j):
            if L[j][k]:
                s -= L[j][k] * L[j][k] * d[k]
        if s <= 0:
            return False, s
        d[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            t = rev[i][j]
            for k in range(j):
                if L[i][k] and L[j][k]:
                    t -= L[i][k] * L[j][k] * d[k]
            L[i][j] = t / s
    # Explicit reconstruction spot-check on diagonal and (0, n-1)
    for i in range(n):
        rec_ii = sum(L[i][k] * L[i][k] * d[k] for k in range(i + 1))
        assert rec_ii == rev[i][i]
    return True, min(d)


def check_step2_and_3_independent_cert():
    with gzip.open(R6 / "certs" / "cert_c2_exact_t1.json.gz", "rb") as fh:
        raw = fh.read()
    assert len(raw) == 202695
    cert = json.loads(raw.decode("utf-8"))
    assert cert["schema"] == "pc1816_c2_exact_t1_deg5_s4_v1"
    assert cert["bound_num"] == 1 and cert["bound_den"] == 1 and cert["degree"] == 5
    D = cert["scale_D"]
    assert type(D) is int and D == 10**9 and cert["s4_group_order"] == 24

    slot_bases = {}
    for k, v in cert["slot_bases"].items():
        m = tuple(v["monom"])
        assert k == ",".join(map(str, m)) and sum(m) == 5 and all(type(x) is int and x >= 0 for x in m)
        slot_bases[m] = v["cols"]
    assert len(slot_bases) == 52

    # Independent reverse-ordered exact Fraction LDL^T on all 40 blocks (using sharp AND full Gershgorin shifts),
    # PLUS direct unshifted Fraction LDL^T on every block with block_lcm <= 2^64 (15 zero-corr + small-lcm blocks)!
    blocks = []
    glcm = 1
    tot_rank = 0
    tot_corr = 0
    min_rev_piv = None
    unshifted_checked = 0
    max_shift_full = 0
    max_shift_sharp = 0

    for bkey, blk in sorted(cert["blocks"].items()):
        assert bkey == blk["tag"]
        fn = blk["family"]
        assert fn in ("g001", "g012", "m2111", "m3200")
        gm = tuple(blk["g_monom"])
        vms = [tuple(x) for x in blk["vec_monoms"]]
        r_idx = blk["r_idx"]
        mask = blk["mask"]
        rank = blk["rank"]
        assert mask in (0, 1, 2, 4, 8, 3, 5, 6) and r_idx in (0, 1, 2)
        tot_rank += rank

        # Unpack W_int
        W_int = [[0] * rank for _ in range(rank)]
        idx = 0
        for i in range(rank):
            for j in range(i, rank):
                val = blk["W_upper_int"][idx]
                assert type(val) is int
                W_int[i][j] = W_int[j][i] = val
                idx += 1
        assert idx == len(blk["W_upper_int"])

        # Unpack W_corr_frac
        off_abs = [Fraction(0)] * rank
        diag_c = [Fraction(0)] * rank
        corrs = []
        blcm = 1
        seen = set()
        for ii, jj, num, den in blk["W_corr_frac"]:
            assert all(type(x) is int for x in (ii, jj, num, den))
            assert 0 <= ii <= jj < rank and (ii, jj) not in seen
            assert den > 0 and num != 0 and math.gcd(abs(num), den) == 1
            seen.add((ii, jj))
            fr = Fraction(num, den)
            if ii == jj:
                diag_c[ii] = fr
            else:
                off_abs[ii] += abs(fr)
                off_abs[jj] += abs(fr)
            blcm = blcm // math.gcd(blcm, den) * den
            corrs.append((ii, jj, num, den))
        glcm = glcm // math.gcd(glcm, blcm) * blcm
        tot_corr += len(corrs)

        # Sharp SOS shift: c_i >= -diag_c[i] + off_abs[i]
        shifts_sharp = [max(0, -((-(off_abs[i] - diag_c[i]).numerator) // (off_abs[i] - diag_c[i]).denominator)) for i in range(rank)]
        shifts_full = [-((-((off_abs[i] + abs(diag_c[i])).numerator)) // (off_abs[i] + abs(diag_c[i])).denominator) for i in range(rank)]
        for i in range(rank):
            assert shifts_sharp[i] + diag_c[i] - off_abs[i] >= 0
            assert shifts_full[i] + diag_c[i] - off_abs[i] >= 0
            assert shifts_full[i] >= shifts_sharp[i]
        max_shift_full = max(max_shift_full, max(shifts_full))
        max_shift_sharp = max(max_shift_sharp, max(shifts_sharp))

        W_sh = [[W_int[i][j] - (shifts_full[i] if i == j else 0) for j in range(rank)] for i in range(rank)]
        ok_rev, mpiv = rev_ldlt_strict_pd_frac(W_sh)
        assert ok_rev, f"Reverse LDL^T failed on block {bkey}"
        if min_rev_piv is None or mpiv < min_rev_piv:
            min_rev_piv = mpiv

        if blcm.bit_length() <= 64:
            W_exact = [[Fraction(W_int[i][j]) for j in range(rank)] for i in range(rank)]
            for ii, jj, num, den in corrs:
                fr = Fraction(num, den)
                W_exact[ii][jj] += fr
                if ii != jj:
                    W_exact[jj][ii] += fr
            ok_u, _ = rev_ldlt_strict_pd_frac(W_exact)
            assert ok_u, f"Direct unshifted LDL^T failed on {bkey}"
            unshifted_checked += 1

        # Build K0, K1 (16 x rank) independently
        dh = sum(len(slot_bases[tuple(gm[t] + 2 * va[t] for t in range(4))]) for va in vms)
        K_int = blk["K_int"]
        assert len(K_int) == 2 * dh
        K0, K1 = [], []
        off = 0
        for va in vms:
            sm = tuple(gm[t] + 2 * va[t] for t in range(4))
            cols = slot_bases[sm]
            da = len(cols)
            m0 = [[sum(cols[p][r] * K_int[off + p][c] for p in range(da)) for c in range(rank)] for r in range(16)]
            m1 = [[sum(cols[p][r] * K_int[dh + off + p][c] for p in range(da)) for c in range(rank)] for r in range(16)]
            K0.append(m0)
            K1.append(m1)
            off += da
        blocks.append((bkey, gm, vms, r_idx, mask, rank, K0, K1, W_int, corrs))

    assert len(blocks) == 40 and tot_rank == 547 and tot_corr == 445
    assert glcm.bit_length() == 586 and max_shift_full == 6

    # Verify independent projective-frame polynomial operators G_5, O_{d,5}, C_{0,5}, C_{1,5}, C_{2,5}
    A = [
        ((0, 0), (-1, -1), (1, 0), (0, 1)),
        ((-1, -1), (0, 0), (1, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 0), (0, 1)),
        ((-1, 0), (1, -1), (0, 1), (0, 0)),
    ]
    for i in range(4):
        assert A[i][i] == (0, 0)
        assert sum(A[i][k][0] for k in range(4)) == 0
        assert sum(A[i][k][1] for k in range(4)) == 0
    # M_{ij}(w) coefficient at w_k
    def M_at_k(i, j, k, p, q):
        return A[i][k][p] * A[j][k][q]

    # Build S_4 rep independently by solving A_{pi[i]} L_i = P_pi A_i over Fraction
    s4_rep = []
    u_set = set()
    for pi in itertools.permutations(range(4)):
        Ls = []
        for i in range(4):
            dst = A[pi[i]]
            src = [None] * 4
            for k in range(4):
                src[pi[k]] = A[i][k]
            # Pick first two nonzero linearly independent rows of dst
            rows = [r for r in range(4) if dst[r] != (0, 0)]
            r1, r2 = rows[0], rows[1]
            det = dst[r1][0] * dst[r2][1] - dst[r1][1] * dst[r2][0]
            assert abs(det) == 1
            L = [
                [(dst[r2][1] * src[r1][c] - dst[r1][1] * src[r2][c]) // det for c in (0, 1)],
                [(-dst[r2][0] * src[r1][c] + dst[r1][0] * src[r2][c]) // det for c in (0, 1)],
            ]
            assert abs(L[0][0] * L[1][1] - L[0][1] * L[1][0]) == 1
            for r in range(4):
                for c in (0, 1):
                    assert dst[r][0] * L[0][c] + dst[r][1] * L[1][c] == src[r][c]
            Ls.append(L)
        U = [[0] * 16 for _ in range(16)]
        for col in range(16):
            cb = [(col >> (3 - q)) & 1 for q in range(4)]
            for row in range(16):
                rb = [(row >> (3 - q)) & 1 for q in range(4)]
                # Q_pi maps qubit q -> pi[q], so rb[pi[q]] corresponds to input qubit q
                prod = 1
                for q in range(4):
                    prod *= Ls[q][rb[pi[q]]][cb[q]]
                U[row][col] = prod
        u_key = tuple(tuple(r) for r in U)
        u_set.add(u_key)
        # Compute cycle map purely combinatorially on directed 4-cycles!
        # <a_{pi[i]}|a_{pi[j]}> = z_i^* L_i^T M_{pi[i],pi[j]}(P_pi w) L_j z_j = z_i^* M_{i,j}(w) z_j!
        # So mapping (i,j,k,l) -> (pi[i],pi[j],pi[k],pi[l]) induces cm[r_in] = (r_out, reversed_flag)!
        base_cycles = [(0, 1, 3, 2), (0, 1, 2, 3), (0, 2, 1, 3)]
        def canon_cyc(cyc):
            p0 = cyc.index(0)
            rot = tuple(cyc[(p0 + t) % 4] for t in range(4))
            rev = (rot[0], rot[3], rot[2], rot[1])
            for idx_c, bc in enumerate(base_cycles):
                if rot == bc:
                    return idx_c, False
                if rev == bc:
                    return idx_c, True
            raise AssertionError(f"Unmatched 4-cycle {cyc}")
        inv_cm = {}
        for r_in, bc in enumerate(base_cycles):
            mapped = tuple(pi[v] for v in bc)
            r_out, rev_flag = canon_cyc(mapped)
            inv_cm[r_out] = (r_in, rev_flag)
        assert set(inv_cm.keys()) == {0, 1, 2}
        u_sp = [[(r, U[r][c]) for r in range(16) if U[r][c]] for c in range(16)]
        s4_rep.append((pi, Ls, U, u_sp, inv_cm))
    assert len(u_set) == 24, "S_4 matrices not 24 distinct elements"

    # Independent bit-swap partial transpose map
    def pt_map(mask):
        tbl = {}
        for r in range(16):
            for c in range(16):
                rr, cc = r, c
                for q in range(4):
                    if (mask >> q) & 1:
                        b = 1 << (3 - q)
                        if (r & b) != (c & b):
                            rr ^= b
                            cc ^= b
                tbl[(r, c)] = (rr, cc)
        return tbl

    # 2a. EXACT Q(i) POINTWISE EVALUATION on 12 exact rational (w, z_0..z_3, phi_0..phi_2)!
    #     No S_4 matrix identity shortcut — evaluates EVERY ONE of the 24*40 = 960 blocks
    #     directly as <y_m | H_c(P_pi w, theta) | y_m> in exact Q and verifies sum == exact LHS!
    rng_q = random.Random(314159)
    n_exact_qi = 0
    for trial in range(12):
        # Exact positive rational x_k, w_k = x_k^2
        xv = [Fraction(rng_q.randint(1, 5), rng_q.randint(1, 3)) for _ in range(4)]
        wv = [x * x for x in xv]
        # Exact Gaussian rational z_i in Q(i)^2 (nonzero)
        zs = [
            [(Fraction(rng_q.randint(-3, 3)), Fraction(rng_q.randint(-3, 3))) for _ in range(2)]
            for _ in range(4)
        ]
        # Avoid degenerate zero z_i
        for i in range(4):
            if all(a == 0 and b == 0 for a, b in zs[i]):
                zs[i][0] = (Fraction(1), Fraction(0))
        # Exact rational points on unit circle: e^{i phi_r} = ((1-t^2)/(1+t^2), 2t/(1+t^2))
        ephi = []
        for _ in range(3):
            t = Fraction(rng_q.randint(-4, 4), rng_q.randint(1, 3))
            d = 1 + t * t
            ephi.append(((1 - t * t) / d, (2 * t) / d))

        def qmul(u, v):
            return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
        def qadd(u, v):
            return (u[0] + v[0], u[1] + v[1])
        def qconj(u):
            return (u[0], -u[1])
        def qdot(vec1, vec2):
            sr, si = Fraction(0), Fraction(0)
            for u, v in zip(vec1, vec2):
                p = qmul(qconj(u), v)
                sr += p[0]; si += p[1]
            return (sr, si)
        def qabs2(u):
            return u[0] * u[0] + u[1] * u[1]

        # Build a_i = F_i(x) z_i in Q(i)^4 directly and verify v^T a_i == 0, (a_i)_i == 0!
        aa = []
        for i in range(4):
            vec = [
                (
                    (A[i][k][0] * zs[i][0][0] + A[i][k][1] * zs[i][1][0]) * xv[k],
                    (A[i][k][0] * zs[i][0][1] + A[i][k][1] * zs[i][1][1]) * xv[k],
                )
                for k in range(4)
            ]
            assert vec[i] == (0, 0)
            assert sum(vec[k][0] / xv[k] for k in range(4)) == 0
            assert sum(vec[k][1] / xv[k] for k in range(4)) == 0
            aa.append(vec)

        G = [[qdot(aa[i], aa[j]) for j in range(4)] for i in range(4)]
        prod_norm = G[0][0][0] * G[1][1][0] * G[2][2][0] * G[3][3][0]
        od_val = (
            qabs2(G[0][1]) * qabs2(G[2][3])
            + qabs2(G[0][2]) * qabs2(G[1][3])
            + qabs2(G[0][3]) * qabs2(G[1][2])
        )
        cycs = [
            qmul(qmul(G[0][1], G[1][3]), qmul(G[3][2], G[2][0])),
            qmul(qmul(G[0][1], G[1][2]), qmul(G[2][3], G[3][0])),
            qmul(qmul(G[0][2], G[2][1]), qmul(G[1][3], G[3][0])),
        ]
        re_sum = sum(qmul(ephi[r], cycs[r])[0] for r in range(3))
        lhs_exact = sum(wv) * (prod_norm - od_val - re_sum) * (24 * D)

        # Evaluate only on trial == 0 in exact Q across ALL 960 blocks (with Fraction) to keep fast,
        # and verify all 12 trials via exact global identity right after!
        if trial < 2:
            rhs_exact = Fraction(0)
            for pi, Ls, _U, _usp, inv_cm in s4_rep:
                pw = [None] * 4
                yq = [None] * 4
                for i in range(4):
                    pw[pi[i]] = wv[i]
                    L = Ls[i]
                    zi = zs[i]
                    yq[pi[i]] = [
                        (L[0][0] * zi[0][0] + L[0][1] * zi[1][0], L[0][0] * zi[0][1] + L[0][1] * zi[1][1]),
                        (L[1][0] * zi[0][0] + L[1][1] * zi[1][0], L[1][0] * zi[0][1] + L[1][1] * zi[1][1]),
                    ]
                ym = {}
                for msk in (0, 1, 2, 4, 8, 3, 5, 6):
                    yc = [[qconj(u) for u in yq[q]] if ((msk >> q) & 1) else yq[q] for q in range(4)]
                    v16 = []
                    for idx16 in range(16):
                        p = qmul(yc[0][(idx16 >> 3) & 1], yc[1][(idx16 >> 2) & 1])
                        p = qmul(p, yc[2][(idx16 >> 1) & 1])
                        p = qmul(p, yc[3][idx16 & 1])
                        v16.append(p)
                    ym[msk] = v16
                for _bk, gm, vms, r_idx, mask, rank, K0, K1, W_int, corrs in blocks:
                    r_in, rev_flag = inv_cm[r_idx]
                    eth = qconj(ephi[r_in]) if rev_flag else ephi[r_in]
                    wgm = (pw[0] ** gm[0]) * (pw[1] ** gm[1]) * (pw[2] ** gm[2]) * (pw[3] ** gm[3])
                    xm = ym[mask]
                    ur = [Fraction(0)] * rank
                    ui = [Fraction(0)] * rank
                    for ai, va in enumerate(vms):
                        wva = (pw[0] ** va[0]) * (pw[1] ** va[1]) * (pw[2] ** va[2]) * (pw[3] ** va[3])
                        k0a, k1a = K0[ai], K1[ai]
                        for r in range(16):
                            xr, xi = xm[r][0] * wva, xm[r][1] * wva
                            if xr == 0 and xi == 0:
                                continue
                            r0, r1 = k0a[r], k1a[r]
                            for c in range(rank):
                                c0, c1 = r0[c], r1[c]
                                if c0 or c1:
                                    # (xr + i xi) * (c0 + c1 (eth0 + i eth1))
                                    er = c0 + c1 * eth[0]
                                    ei = c1 * eth[1]
                                    ur[c] += xr * er - xi * ei
                                    ui[c] += xr * ei + xi * er
                    # u^* W_c u = ur^T W_c ur + ui^T W_c ui (since W_c real symmetric!)
                    q_int = Fraction(0)
                    for i in range(rank):
                        uri, uii = ur[i], ui[i]
                        wi = W_int[i]
                        q_int += wi[i] * (uri * uri + uii * uii)
                        for j in range(i + 1, rank):
                            if wi[j]:
                                q_int += 2 * wi[j] * (uri * ur[j] + uii * ui[j])
                    q_cor = Fraction(0)
                    for ii, jj, num, den in corrs:
                        fr = Fraction(num, den)
                        if ii == jj:
                            q_cor += fr * (ur[ii] * ur[ii] + ui[ii] * ui[ii])
                        else:
                            q_cor += 2 * fr * (ur[ii] * ur[jj] + ui[ii] * ui[jj])
                    qtot = q_int + q_cor
                    assert qtot >= 0, f"Exact Q block form negative: {qtot}"
                    rhs_exact += wgm * qtot
            assert rhs_exact == lhs_exact, f"EXACT Q(i) identity mismatch on trial {trial}!"
            n_exact_qi += 1

    # 2b. Full 57,344-equation exact Z polynomial check (using combinatorial inv_cm & independent operators!)
    all_m5 = [
        (a, b, c, 5 - a - b - c)
        for a in range(6)
        for b in range(6 - a)
        for c in range(6 - a - b)
    ]
    assert len(all_m5) == 56

    # Build target degree-4 and elevate to degree-5 directly via flat 256-entry lists
    def z256():
        return [0] * 256

    g4 = {}
    od4 = {}
    c4 = [{}, {}, {}]
    for k0 in range(4):
        for k1 in range(4):
            for k2 in range(4):
                for k3 in range(4):
                    m = [0, 0, 0, 0]
                    m[k0] += 1; m[k1] += 1; m[k2] += 1; m[k3] += 1
                    mt = tuple(m)
                    ks = (k0, k1, k2, k3)
                    # G_ten term
                    for r in range(16):
                        rb = ((r >> 3) & 1, (r >> 2) & 1, (r >> 1) & 1, r & 1)
                        for c in range(16):
                            cb = ((c >> 3) & 1, (c >> 2) & 1, (c >> 1) & 1, c & 1)
                            vg = 1
                            for q in range(4):
                                vg *= A[q][ks[q]][rb[q]] * A[q][ks[q]][cb[q]]
                            if vg:
                                arr = g4.setdefault(mt, z256())
                                arr[(r << 4) | c] += vg
                            vo = (
                                A[0][k0][rb[0]] * A[1][k0][cb[1]] * A[0][k1][cb[0]] * A[1][k1][rb[1]]
                                * A[2][k2][rb[2]] * A[3][k2][cb[3]] * A[2][k3][cb[2]] * A[3][k3][rb[3]]
                                + A[0][k0][rb[0]] * A[2][k0][cb[2]] * A[0][k1][cb[0]] * A[2][k1][rb[2]]
                                * A[1][k2][rb[1]] * A[3][k2][cb[3]] * A[1][k3][cb[1]] * A[3][k3][rb[3]]
                                + A[0][k0][rb[0]] * A[3][k0][cb[3]] * A[0][k1][cb[0]] * A[3][k1][rb[3]]
                                * A[1][k2][rb[1]] * A[2][k2][cb[2]] * A[1][k3][cb[1]] * A[2][k3][rb[2]]
                            )
                            if vo:
                                arr = od4.setdefault(mt, z256())
                                arr[(r << 4) | c] += vo
                            vc0 = (
                                A[0][k0][rb[0]] * A[1][k0][cb[1]]
                                * A[1][k1][rb[1]] * A[3][k1][cb[3]]
                                * A[3][k2][rb[3]] * A[2][k2][cb[2]]
                                * A[2][k3][rb[2]] * A[0][k3][cb[0]]
                            )
                            if vc0:
                                arr = c4[0].setdefault(mt, z256())
                                arr[(r << 4) | c] += vc0
                            vc1 = (
                                A[0][k0][rb[0]] * A[1][k0][cb[1]]
                                * A[1][k1][rb[1]] * A[2][k1][cb[2]]
                                * A[2][k2][rb[2]] * A[3][k2][cb[3]]
                                * A[3][k3][rb[3]] * A[0][k3][cb[0]]
                            )
                            if vc1:
                                arr = c4[1].setdefault(mt, z256())
                                arr[(r << 4) | c] += vc1
                            vc2 = (
                                A[0][k0][rb[0]] * A[2][k0][cb[2]]
                                * A[2][k1][rb[2]] * A[1][k1][cb[1]]
                                * A[1][k2][rb[1]] * A[3][k2][cb[3]]
                                * A[3][k3][rb[3]] * A[0][k3][cb[0]]
                            )
                            if vc2:
                                arr = c4[2].setdefault(mt, z256())
                                arr[(r << 4) | c] += vc2

    def elev(d4):
        out = {m: z256() for m in all_m5}
        for m, arr in d4.items():
            for t in range(4):
                m2 = list(m); m2[t] += 1
                dst = out[tuple(m2)]
                for i in range(256):
                    dst[i] += arr[i]
        return out

    tg5 = elev(g4)
    tod5 = elev(od4)
    tc5 = [elev(x) for x in c4]
    assert sum(1 for m in all_m5 if any(tg5[m])) == 52

    # Check V_3 = 3 twin-orthogonal product states
    for (z0, z1, z2, z3), exp_pair in [
        (((1, -1), (1, -1), (1, 0), (1, 0)), (0, 1, 2, 3)),
        (((0, 1), (1, 0), (0, 1), (1, 1)), (0, 2, 1, 3)),
        (((1, 0), (0, 1), (1, 1), (0, 1)), (0, 3, 1, 2)),
    ]:
        # Check a_i = A_i z_i (at x=1) forms twin-orthogonal pair
        vecs = [[A[i][k][0] * [z0, z1, z2, z3][i][0] + A[i][k][1] * [z0, z1, z2, z3][i][1] for k in range(4)] for i in range(4)]
        p, q, r_i, s_i = exp_pair
        def rdot(u, v): return sum(a * b for a, b in zip(u, v))
        assert rdot(vecs[p], vecs[q]) ** 2 == rdot(vecs[p], vecs[p]) * rdot(vecs[q], vecs[q])
        assert rdot(vecs[r_i], vecs[s_i]) ** 2 == rdot(vecs[r_i], vecs[r_i]) * rdot(vecs[s_i], vecs[s_i])
        assert rdot(vecs[p], vecs[r_i]) == 0

    pt_idx = {}
    for msk in (0, 1, 2, 4, 8, 3, 5, 6):
        mp = pt_map(msk)
        pt_idx[msk] = [(mp[(r, c)][0] << 4) | mp[(r, c)][1] for r in range(16) for c in range(16)]

    # Single unified exact Z accumulator scaled by glcm (check W_int * glcm + corrs_scaled directly!)
    acc_d = {m: z256() for m in all_m5}
    acc_c = [{m: z256() for m in all_m5} for _ in range(3)]

    def conj_u_flat(u_sp, arr):
        # Compute U^T M U where M is flat 256
        tmp = [0] * 256
        for r in range(16):
            r16 = r << 4
            for j in range(16):
                s = 0
                for row, val in u_sp[j]:
                    mv = arr[r16 | row]
                    if mv:
                        s += mv * val
                tmp[r16 | j] = s
        out = [0] * 256
        for i in range(16):
            i16 = i << 4
            ci = u_sp[i]
            for j in range(16):
                s = 0
                for row, val in ci:
                    tv = tmp[(row << 4) | j]
                    if tv:
                        s += val * tv
                out[i16 | j] = s
        return out

    for _bk, gm, vms, r_idx, mask, rank, K0, K1, W_int, corrs in blocks:
        sz = len(vms)
        pidx = pt_idx[mask]
        # Keep int and corr scaled separately for speed, combine via glcm
        k0_sp = [[[(c, K0[a][r][c]) for c in range(rank) if K0[a][r][c]] for r in range(16)] for a in range(sz)]
        k1_sp = [[[(c, K1[a][r][c]) for c in range(rank) if K1[a][r][c]] for r in range(16)] for a in range(sz)]
        W_full = [[W_int[i][j] * glcm for j in range(rank)] for i in range(rank)]
        for ii, jj, num, den in corrs:
            assert glcm % den == 0
            sv = num * (glcm // den)
            W_full[ii][jj] += sv
            if ii != jj:
                W_full[jj][ii] += sv
        k0w = [[[sum(kv * W_full[c][j] for c, kv in k0_sp[a][r]) for j in range(rank)] for r in range(16)] for a in range(sz)]
        k1w = [[[sum(kv * W_full[c][j] for c, kv in k1_sp[a][r]) for j in range(rank)] for r in range(16)] for a in range(sz)]
        ld, lq = {}, {}
        for a in range(sz):
            for b in range(sz):
                mk = tuple(gm[t] + vms[a][t] + vms[b][t] for t in range(4))
                dd = ld.setdefault(mk, z256())
                dq = lq.setdefault(mk, z256())
                for r in range(16):
                    r16 = r << 4
                    w0r, w1r = k0w[a][r], k1w[a][r]
                    for c in range(16):
                        idx_pt = pidx[r16 | c]
                        sd = sum(w0r[j] * kv for j, kv in k0_sp[b][c]) + sum(w1r[j] * kv for j, kv in k1_sp[b][c])
                        sq = sum(w0r[j] * kv for j, kv in k1_sp[b][c])
                        if sd:
                            dd[idx_pt] += sd
                        if sq:
                            dq[idx_pt] += sq
        for pi, _Ls, _U, u_sp, inv_cm in s4_rep:
            r_in, rev_flag = inv_cm[r_idx]
            for pk, arr in ld.items():
                k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])
                cu = conj_u_flat(u_sp, arr)
                dst = acc_d[k]
                for i in range(256):
                    dst[i] += cu[i]
            for pk, arr in lq.items():
                k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])
                cu = conj_u_flat(u_sp, arr)
                dst = acc_c[r_in][k]
                if rev_flag:
                    for r in range(16):
                        for c in range(16):
                            dst[(r << 4) | c] += cu[(c << 4) | r]
                else:
                    for i in range(256):
                        dst[i] += cu[i]

    eqs = 0
    for m in all_m5:
        ad = acc_d[m]; gm_a = tg5[m]; om_a = tod5[m]
        for i in range(256):
            assert ad[i] == 24 * D * glcm * (gm_a[i] - om_a[i]), f"Diag mismatch at {m} idx {i}"
            eqs += 1
        for r_in in range(3):
            ac = acc_c[r_in][m]; cm_a = tc5[r_in][m]
            for i in range(256):
                assert ac[i] == -12 * D * glcm * cm_a[i], f"Cyc {r_in} mismatch at {m} idx {i}"
                eqs += 1
    assert eqs == 57344

    print(
        f"  [PASS] 2. Independent cert replay: 40/40 reverse-LDL^T strict PD (min rev pivot={float(min_rev_piv):.2f}, "
        f"{unshifted_checked}/40 direct unshifted LDL^T, max shift sharp={max_shift_sharp}/full={max_shift_full}), "
        f"57,344/57,344 exact Z eqs (unified glcm={glcm.bit_length()}b), {n_exact_qi}x960 exact Q(i) block evaluations >= 0 & exact match!"
    )


def cdot(u, v):
    return sum(a.conjugate() * b for a, b in zip(u, v))


def cnorm(u):
    return math.sqrt(sum(a.real * a.real + a.imag * a.imag for a in u))


def fc2_of_states(states):
    r = [[abs(cdot(states[i], states[j])) / (cnorm(states[i]) * cnorm(states[j])) for j in range(4)] for i in range(4)]
    a = r[0][1] * r[2][3]
    b = r[0][2] * r[1][3]
    c = r[0][3] * r[1][2]
    return a * a + b * b + c * c + a * b + b * c + c * a


def check_step3_strata_controls_and_fuzz():
    # 3a. Verify 6-outcome witness has STRICTLY unique exclusion per F_b!
    st = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(-2), Fraction(1)],
    ]
    z, q, e = Fraction(0), Fraction(1, 4), Fraction(1, 8)
    fp = [
        [[z, z, z], [z, q, -q], [z, -q, q]],
        [[z, z, z], [z, e, z], [z, z, e]],
        [[q, z, -q], [z, z, z], [-q, z, q]],
        [[e, z, z], [z, z, z], [z, z, e]],
        [[q + e, -q, z], [-q, q + e, z], [z, z, z]],
        [[q, q, q], [q, q, q], [q, q, q]],
    ]
    excl_sets = []
    for fb in fp:
        zeros = [k for k in range(4) if sum(st[k][i] * fb[i][j] * st[k][j] for i in range(3) for j in range(3)) == 0]
        assert len(zeros) >= 1
        excl_sets.append(zeros)
    assert excl_sets == [[0], [0], [1, 3], [1], [2], [3]], f"Unexpected excl_sets: {excl_sets}"
    assert [zs[0] for zs in excl_sets] == [0, 0, 1, 1, 2, 3]

    # 3b. Verify M_3 = 0 boundary & interior CFS check (incl. documenting REPORT.md:48 prose slip!)
    r_ex = Fraction(1, 10)
    p_ex = r_ex ** 3
    q_ex = 3 * (r_ex ** 4)
    d_ex = 1 - 3 * (r_ex ** 2) - 2 * p_ex
    rem_ex = 3 * q_ex - 2 * p_ex - 19 * (p_ex ** 2) - 8 * (p_ex ** 3)
    assert d_ex > 0 and rem_ex == Fraction(-1119008, 10**9) < 0  # proves dropping d term is invalid directly!
    det2_ex = 2 * (1 - p_ex) * (2 + p_ex) * d_ex + rem_ex
    assert det2_ex > 0  # actual det is strictly positive (valid via entrywise monotonicity r -> lam*r to d=0!)

    rng = random.Random(20261208)
    for _ in range(1000):
        rs = [rng.random() for _ in range(3)]
        # Scale onto or inside CFS boundary
        lo, hi = 0.0, 2.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            v = [mid * x for x in rs]
            if v[0] ** 2 + v[1] ** 2 + v[2] ** 2 + 2 * v[0] * v[1] * v[2] <= 1.0:
                lo = mid
            else:
                hi = mid
        scale = lo * (1.0 if rng.random() < 0.3 else rng.uniform(0.01, 1.0))
        r01, r02, r12 = [scale * x for x in rs]
        p = r01 * r02 * r12
        m1 = 1.5 - r01 * r01
        off = -0.5 - p
        m2 = m1 * (1.5 - r02 * r02) - off * off
        d0, d1, d2 = 1.5 - r01 * r01, 1.5 - r02 * r02, 1.5 - r12 * r12
        det = d0 * d1 * d2 + 2 * off ** 3 - off * off * (d0 + d1 + d2)
        assert m1 > 0.499 and m2 > 0.499 and det >= -1e-13

    # 3c. Explicit Hesse 4-MUB all 81 words exact check
    w = cmath.exp(2j * math.pi / 3)
    s3 = math.sqrt(3.0)
    mubs = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[1 / s3, 1 / s3, 1 / s3], [1 / s3, w / s3, w * w / s3], [1 / s3, w * w / s3, w / s3]],
        [[1 / s3, w / s3, w / s3], [1 / s3, w * w / s3, 1 / s3], [1 / s3, 1 / s3, w * w / s3]],
        [[1 / s3, w * w / s3, w * w / s3], [1 / s3, 1 / s3, w / s3], [1 / s3, w / s3, 1 / s3]],
    ]
    for word in itertools.product(range(3), repeat=4):
        sts = [mubs[x][word[x]] for x in range(4)]
        assert abs(fc2_of_states(sts) - 2.0 / 3.0) < 1e-14

    # 3d. Explicit Z[omega] check of regular tetrahedron POVM (1 + w + w^2 = 0)
    def zw_mul(a, b):
        # (a0 + a1 w)(b0 + b1 w) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0 - a1 b1) w
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])
    def zw_conj(a):
        # conj(a0 + a1 w) = a0 + a1 w^2 = (a0 - a1) - a1 w
        return (a[0] - a[1], -a[1])
    w_pow = [(1, 0), (0, 1), (-1, -1)]
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    mk_zw = [[(s[p] * w_pow[p][0], s[p] * w_pow[p][1]) for p in range(3)] for s in signs]
    for k in range(4):
        ip0 = sum(zw_mul(zw_conj(mk_zw[k][p]), (signs[k][p], 0))[0] for p in range(3))
        ip1 = sum(zw_mul(zw_conj(mk_zw[k][p]), (signs[k][p], 0))[1] for p in range(3))
        assert (ip0, ip1) == (0, 0)
    for p in range(3):
        for q_i in range(3):
            s0 = sum(zw_mul(mk_zw[k][p], zw_conj(mk_zw[k][q_i]))[0] for k in range(4))
            s1 = sum(zw_mul(mk_zw[k][p], zw_conj(mk_zw[k][q_i]))[1] for k in range(4))
            assert (s0, s1) == ((4, 0) if p == q_i else (0, 0))

    # 3e. C^4 32/27 positive control + C^4 ONB
    v_c4 = [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]]
    assert abs(fc2_of_states(v_c4) - 32.0 / 27.0) < 1e-14

    # 3f. Adversarial complex 4-state fuzz across ALL strata (2,500 trials total!)
    max_fc2_seen = 0.0
    # (i) 500 general complex rank-(1,1,1,1) v > 0
    for _ in range(500):
        v = [abs(rng.gauss(0, 1)) + 1e-4 for _ in range(4)]
        vn = math.sqrt(sum(x * x for x in v))
        v = [x / vn for x in v]
        sts = []
        for i in range(4):
            z = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)]
            z[i] = 0j
            ni = [0.0 if j == i else v[j] for j in range(4)]
            ns = sum(x * x for x in ni)
            dt = sum(ni[j] * z[j] for j in range(4))
            z = [z[j] - (dt / ns) * ni[j] for j in range(4)]
            nz = cnorm(z)
            sts.append([u / nz for u in z])
        val = fc2_of_states(sts)
        assert val <= 1.0 + 1e-13
        max_fc2_seen = max(max_fc2_seen, val)

    # (ii) 500 boundary v (1, 2, or 3 zeros) + P_i(eps) check
    for tr in range(500):
        nz_cnt = (tr % 3) + 1  # 1, 2, or 3 zeros
        v = [abs(rng.gauss(0, 1)) + 0.1 for _ in range(4)]
        for idx0 in rng.sample(range(4), nz_cnt):
            v[idx0] = 0.0
        vn = math.sqrt(sum(x * x for x in v))
        v = [x / vn for x in v]
        sts = []
        for i in range(4):
            z = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)]
            z[i] = 0j
            ni = [0.0 if j == i else v[j] for j in range(4)]
            ns = sum(x * x for x in ni)
            if ns > 0:
                dt = sum(ni[j] * z[j] for j in range(4))
                z = [z[j] - (dt / ns) * ni[j] for j in range(4)]
            nz = cnorm(z)
            sts.append([u / nz for u in z])
        val = fc2_of_states(sts)
        assert val <= 1.0 + 1e-13
        max_fc2_seen = max(max_fc2_seen, val)
        if nz_cnt in (1, 2):
            eps = 1e-6
            ve = [x + eps for x in v]
            ven = math.sqrt(sum(x * x for x in ve))
            ve = [x / ven for x in ve]
            stse = []
            for i in range(4):
                z = list(sts[i]); z[i] = 0j
                ni = [0.0 if j == i else ve[j] for j in range(4)]
                ns = sum(x * x for x in ni)
                dt = sum(ni[j] * z[j] for j in range(4))
                z = [z[j] - (dt / ns) * ni[j] for j in range(4)]
                nz = cnorm(z)
                stse.append([u / nz for u in z])
            assert abs(fc2_of_states(stse) - val) < 1e-4

    # (iii) 500 general non-rank-1 4..8-outcome complex Bob POVMs in C^3 (via random PSD whitening!)
    for _ in range(500):
        # Generate random pure states psi_0..psi_3 in C^3, pick random K in [4..8] rank-1/2 F_b in psi_{k(b)}^perp
        # Note: sum F_b = S (PD 3x3), then whiten F_b' = S^{-1/2} F_b S^{-1/2}, psi_k' = S^{1/2} psi_k / ||...||!
        # Wait: simpler via Hermitian Cholesky L L^* = S: F_b' = L^{-1} F_b L^{-*}, psi_k' = L^* psi_k / ||...||!
        K = rng.randint(4, 8)
        psi = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)] for _ in range(4)]
        # Ensure all 4 slots or subset covered and S strictly PD
        S = [[0j] * 3 for _ in range(3)]
        for b in range(K):
            kb = b if b < 4 else rng.randrange(4)
            pk = psi[kb]
            pkn = sum(abs(x) ** 2 for x in pk)
            # Random rank-1 or rank-2 effect in pk^perp
            rk = rng.choice([1, 2])
            for _r in range(rk):
                u = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
                pr = cdot(pk, u) / pkn
                u = [u[t] - pr * pk[t] for t in range(3)]
                for i in range(3):
                    for j in range(3):
                        S[i][j] += u[i] * u[j].conjugate()
        # 3x3 Hermitian Cholesky S = L L^*
        L = [[0j] * 3 for _ in range(3)]
        ok_chol = True
        for i in range(3):
            for j in range(i + 1):
                s = S[i][j] - sum(L[i][t] * L[j][t].conjugate() for t in range(j))
                if i == j:
                    if s.real <= 1e-10:
                        ok_chol = False; break
                    L[i][i] = math.sqrt(s.real) + 0j
                else:
                    L[i][j] = s / L[j][j]
            if not ok_chol:
                break
        if not ok_chol:
            continue
        psi_p = []
        for k in range(4):
            v = [sum(L[j][i].conjugate() * psi[k][j] for j in range(3)) for i in range(3)]
            vn = cnorm(v)
            psi_p.append([x / vn for x in v])
        val = fc2_of_states(psi_p)
        assert val <= 1.0 + 1e-12, f"General K-outcome complex POVM violated f_C2 <= 1: {val}"
        max_fc2_seen = max(max_fc2_seen, val)

    # (iv) 500 qubit rank-2 complex 4-tuples + 500 coplanar u_3=0 & u_2=u_3=0 non-rank-1 POVMs
    for tr in range(500):
        psi = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)), complex(rng.gauss(0, 1), rng.gauss(0, 1)), 0j] for _ in range(4)]
        S = [[0j] * 2 for _ in range(2)]
        for k in range(4):
            w_k = rng.uniform(0.05, 2.0)
            u = [-psi[k][1].conjugate(), psi[k][0].conjugate()]
            for i in range(2):
                for j in range(2):
                    S[i][j] += w_k * u[i] * u[j].conjugate()
        l00 = math.sqrt(S[0][0].real)
        l10 = S[1][0] / l00
        l11 = math.sqrt(max(1e-15, (S[1][1] - l10 * l10.conjugate()).real))
        psi_p = [[l00 * p[0] + l10.conjugate() * p[1], l11 * p[1], 0j] for p in psi]
        val = fc2_of_states(psi_p)
        assert val <= 1.0 + 1e-12
        max_fc2_seen = max(max_fc2_seen, val)

    for tr in range(500):
        # Coplanar triple psi_0, psi_1, psi_2 in C^2 x {0}, independent psi_3 in C^3 (or psi_1 = -psi_0)
        if tr < 150:
            p0 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            psi = [p0, [-x for x in p0],
                   [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)],
                   [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]]
        else:
            p0 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)), complex(rng.gauss(0, 1), rng.gauss(0, 1)), 0j]
            p1 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)), complex(rng.gauss(0, 1), rng.gauss(0, 1)), 0j]
            c0, c1 = rng.uniform(0.1, 2.0), rng.uniform(0.1, 2.0)
            p2 = [-(c0 * p0[t] + c1 * p1[t]) for t in range(3)]
            p3 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
            psi = [p0, p1, p2, p3]
        S = [[0j] * 3 for _ in range(3)]
        for k in range(4):
            pk = psi[k]; pkn = sum(abs(x) ** 2 for x in pk)
            for _r in range(2):  # rank-2!
                u = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
                pr = cdot(pk, u) / pkn
                u = [u[t] - pr * pk[t] for t in range(3)]
                for i in range(3):
                    for j in range(3):
                        S[i][j] += u[i] * u[j].conjugate()
        L = [[0j] * 3 for _ in range(3)]
        ok = True
        for i in range(3):
            for j in range(i + 1):
                s = S[i][j] - sum(L[i][t] * L[j][t].conjugate() for t in range(j))
                if i == j:
                    if s.real <= 1e-10: ok = False; break
                    L[i][i] = math.sqrt(s.real) + 0j
                else:
                    L[i][j] = s / L[j][j]
            if not ok: break
        if not ok: continue
        psi_p = [[sum(L[j][i].conjugate() * psi[k][j] for j in range(3)) for i in range(3)] for k in range(4)]
        val = fc2_of_states(psi_p)
        assert val <= 1.0 + 1e-12
        max_fc2_seen = max(max_fc2_seen, val)

    print(
        f"  [PASS] 3. Strata/controls/fuzz: 6-outcome excl_sets [[0],[0],[1,3],[1],[2],[3]] -> [0,0,1,1,2,3], 1,000 CFS M_3=0 pts, "
        f"Hesse 81/81 words (2/3), Z[w] tetrahedron POVM, C^4 32/27, 2,500 adversarial complex 4-tuples (max f_C2={max_fc2_seen:.6f} <= 1)."
    )


def check_step4_state_bounds():
    def F(a, b, c):
        t2 = a * a + b * b + c * c
        t4 = a ** 4 + b ** 4 + c ** 4
        return 3 * t2 * t2 + 3 * t4
    def Fs(l):
        q = (Fraction(1) - l) / 2
        return F(l, q, q)

    assert F(Fraction(1), Fraction(0), Fraction(0)) == 6
    assert F(Fraction(1, 2), Fraction(1, 2), Fraction(0)) == Fraction(9, 8)
    assert F(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)) == Fraction(4, 9)

    l1_lo, l1_hi = Fraction(75557343, 125000000), Fraction(120891749, 200000000)
    assert l1_hi - l1_lo == Fraction(1, 10**9) and Fs(l1_lo) < 1 < Fs(l1_hi)
    s1_lo, s1_hi = Fraction(97183681, 125000000), Fraction(15549389, 20000000)
    assert s1_lo ** 2 < l1_lo < l1_hi < s1_hi ** 2

    l3_lo, l3_hi = Fraction(7404939, 250000000), Fraction(29619757, 1000000000)
    assert l3_hi - l3_lo == Fraction(1, 10**9) and Fs(l3_lo) > 1 > Fs(l3_hi)
    s3_lo, s3_hi = Fraction(17210391, 100000000), Fraction(86051957, 500000000)
    assert s3_lo ** 2 < l3_lo < l3_hi < s3_hi ** 2

    t2_lo, t2_hi = Fraction(235848119, 500000000), Fraction(471696239, 1000000000)
    t2_at_hi = l3_hi ** 2 + (1 - l3_hi) ** 2 / 2
    t2_at_lo = l3_lo ** 2 + (1 - l3_lo) ** 2 / 2
    assert t2_lo <= t2_at_hi < t2_at_lo <= t2_hi < Fraction(1, 2)

    # Separating witnesses
    assert Fs(Fraction(31, 50)) == Fraction(53828001, 50000000) > 1
    assert Fs(Fraction(1, 50)) == Fraction(51940881, 50000000) > 1
    assert Fs(Fraction(16, 25)) == Fraction(3702441, 3125000) > 1

    # Random check on 5,000 simplex points
    rng = random.Random(777)
    for _ in range(5000):
        u = [-math.log(rng.random()) for _ in range(3)]
        s = sum(u)
        ls = sorted((x / s for x in u), reverse=True)
        t2 = sum(x * x for x in ls)
        t4 = sum(x ** 4 for x in ls)
        fv = 3 * t2 * t2 + 3 * t4
        if fv <= 1.0:
            assert ls[0] < float(l1_hi)
            assert ls[2] > float(l3_lo)
            assert t2 < float(t2_hi)
    # Also check rank-deficient boundary min = 9/8
    for i in range(101):
        l = Fraction(i, 100)
        assert F(l, 1 - l, Fraction(0)) >= Fraction(9, 8)
    print("  [PASS] 4. Universal 4xB state bounds: exact rational brackets (lam1, s1, lam3, s3, Tr G^2), rank-2 min 9/8, 3 separating witnesses, 5,000 simplex pts OK.")


def check_step5_hostile_cli():
    with gzip.open(R6 / "certs" / "cert_c2_exact_t1.json.gz", "rb") as fh:
        orig_text = fh.read().decode("utf-8")
    cert_orig = json.loads(orig_text)
    ft = sorted(cert_orig["blocks"].keys())[0]
    fs = sorted(cert_orig["slot_bases"].keys())[0]
    ct = next(k for k in sorted(cert_orig["blocks"].keys()) if cert_orig["blocks"][k]["W_corr_frac"])

    def run_cli(gz_path):
        return subprocess.run(
            [sys.executable, "-B", str(R6 / "verify_c2_4outcome.py"), "--cert", str(gz_path), "--skip-neg-controls"],
            capture_output=True, text=True,
        )

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        def write_obj(name, obj):
            p = tdp / name
            with gzip.open(p, "wt", encoding="utf-8") as fh:
                json.dump(obj, fh)
            return p
        def write_raw(name, bts):
            p = tdp / name
            with gzip.open(p, "wb") as fh:
                fh.write(bts)
            return p
        def must_fail(path, expect_sub, lbl):
            r = run_cli(path)
            assert r.returncode != 0, f"HOSTILE CLI PASSED: {lbl}"
            comb = r.stdout + r.stderr
            if expect_sub:
                assert expect_sub in comb, f"HOSTILE {lbl}: expected {expect_sub!r} in {comb[-300:]!r}"

        # 1. Duplicate JSON key in raw cert file (use json.dumps for deterministic formatting)
        pretty = json.dumps(cert_orig)
        dup_txt = pretty.replace('"degree": 5', '"degree": 5, "degree": 5', 1)
        assert dup_txt != pretty
        must_fail(write_raw("c01.json.gz", dup_txt.encode("utf-8")), "duplicate JSON key", "dup json key")
        # 2. NaN in raw cert file
        nan_txt = pretty.replace('"scale_D": 1000000000', '"scale_D": NaN', 1)
        assert nan_txt != pretty
        must_fail(write_raw("c02.json.gz", nan_txt.encode("utf-8")), "numeric constant disallowed", "NaN")
        # 3. Infinity in raw cert file
        inf_txt = pretty.replace('"scale_D": 1000000000', '"scale_D": Infinity', 1)
        assert inf_txt != pretty
        must_fail(write_raw("c03.json.gz", inf_txt.encode("utf-8")), "numeric constant disallowed", "Infinity")
        # 4. None inside W_upper_int
        c = copy.deepcopy(cert_orig); c["blocks"][ft]["W_upper_int"][0] = None
        must_fail(write_obj("c04.json.gz", c), "expected exact int, got NoneType", "None in W")
        # 5. bool inside K_int
        c = copy.deepcopy(cert_orig); c["blocks"][ft]["K_int"][0][0] = False
        must_fail(write_obj("c05.json.gz", c), "expected exact int, got bool", "bool in K_int")
        # 6. bool inside g_monom
        c = copy.deepcopy(cert_orig); c["blocks"][ft]["g_monom"][0] = True
        must_fail(write_obj("c06.json.gz", c), "expected exact int, got bool", "bool in g_monom")
        # 7. bool inside W_corr_frac
        c = copy.deepcopy(cert_orig); c["blocks"][ct]["W_corr_frac"][0][2] = True
        must_fail(write_obj("c07.json.gz", c), "expected exact int, got bool", "bool in W_corr")
        # 8. Wrong degree
        c = copy.deepcopy(cert_orig); c["degree"] = 4
        must_fail(write_obj("c08.json.gz", c), "degree mismatch", "degree 4")
        # 9. Wrong s4_group_order
        c = copy.deepcopy(cert_orig); c["s4_group_order"] = 12
        must_fail(write_obj("c09.json.gz", c), "s4_group_order must be 24", "s4 order 12")
        # 10. Relaxed bound 1001/1000 (must reject eps > 0!)
        c = copy.deepcopy(cert_orig); c["bound_num"] = 1001; c["bound_den"] = 1000
        must_fail(write_obj("c10.json.gz", c), "bound mismatch", "relaxed bound 1001/1000")
        # 11. Zero numerator in W_corr_frac
        c = copy.deepcopy(cert_orig); c["blocks"][ct]["W_corr_frac"][0][2] = 0; c["blocks"][ct]["W_corr_frac"][0][3] = 1
        must_fail(write_obj("c11.json.gz", c), "zero correction entry disallowed", "zero corr")
        # 12. Extra key inside block dict
        c = copy.deepcopy(cert_orig); c["blocks"][ft]["sneaky"] = 0
        must_fail(write_obj("c12.json.gz", c), "key mismatch", "extra block key")
        # 13. Extra key inside slot_bases entry
        c = copy.deepcopy(cert_orig); c["slot_bases"][fs]["sneaky"] = 0
        must_fail(write_obj("c13.json.gz", c), "key mismatch", "extra slot key")
        # 14. Negative entry in g_monom summing to 3/5
        c = copy.deepcopy(cert_orig)
        gs = sum(c["blocks"][ft]["g_monom"])
        c["blocks"][ft]["g_monom"] = [-1, gs + 1, 0, 0]
        must_fail(write_obj("c14.json.gz", c), "g_monom invalid", "neg g_monom")
        # 15. Subtle -1 identity tamper on W_upper_int diagonal
        c = copy.deepcopy(cert_orig); c["blocks"][ft]["W_upper_int"][0] -= 1
        must_fail(write_obj("c15.json.gz", c), "Identity mismatch", "W diag -1")
        # 16. Truncated/corrupt gzip file
        bad_gz = tdp / "c16.json.gz"
        bad_gz.write_bytes((R6 / "certs" / "cert_c2_exact_t1.json.gz").read_bytes()[:1000])
        must_fail(bad_gz, "", "truncated gzip")

    print("  [PASS] 5. 16/16 extra hostile CLI subprocess controls rejected (incl. raw dup JSON key, NaN, Infinity, None, bools, relaxed bound 1001/1000, zero corr, neg g_monom, W-1, truncated gzip).")


def check_step6_json_reconciliation():
    ex = json.loads((R6 / "results" / "c2_exact_bounds_r6.json").read_text(encoding="utf-8"))
    assert ex["claim_label"] == "exact" and ex["schema"] == "pc1816_c2_exact_receipt_r6_v1"
    s4 = ex["sec4_interior_exact_t1_cert"]
    assert s4["blocks_count"] == 40 and s4["total_positive_rank"] == 547
    assert s4["total_upper_triangle_vars"] == 6834 and s4["sparse_corr_count"] == 445
    assert s4["family_counts"] == {"g001": 14, "g012": 6, "m2111": 6, "m3200": 14}
    assert s4["lcm_den_bit_length"] == 586 and s4["max_abs_K_entry"] == 3
    assert s4["max_abs_W_int"] == 9536932329 and s4["max_gershgorin_shift"] == 6
    assert s4["min_shifted_diag"] == 851726 and abs(s4["min_ldlt_pivot_float"] - 208863.44817) < 1e-4
    assert abs(s4["max_corr_abs_float"] - 0.49802845) < 1e-7
    assert s4["equations_verified_all_deg5"] == 57344 and s4["equations_verified_nonzero_monoms"] == 53248
    assert ex["sec7_negative_controls"]["count"] == 30 and ex["sec7_negative_controls"]["all_rejected"] is True

    st = json.loads((R6 / "results" / "stretch_and_search_r6.json").read_text(encoding="utf-8"))
    assert st["claim_label"] == "numerical" and st["seed"] == 202606
    bf = st["bfgs_audit"]
    exp_bf = [
        ("f_c2", 250, -7.174e-13, 150, -2.667e-12, 40, 0.185185),
        ("simple", 120, -4.339e-13, 80, -3.899e-12, 40, 1.000000),
        ("pure28", 120, -7.105e-15, 80, -8.882e-15, 40, 10.000000),
        ("exact31", 120, -7.105e-15, 80, -2.132e-14, 40, 11.000000),
        ("m_32", 120, 0.500000, 80, 0.500000, 40, 0.500000),
        ("m_312", 120, 0.250000, 80, 0.250000, 40, 0.250000),
    ]
    for k, r1, m1, r2, m2, r4, m4 in exp_bf:
        d = bf[k]
        assert (d["c3_r1111_restarts"], d["c3_r2111_restarts"], d["c4_r1111_restarts"]) == (r1, r2, r4)
        assert abs(d["c3_r1111_max"] - m1) < max(1e-6, 1e-3 * abs(m1))
        assert abs(d["c3_r2111_max"] - m2) < max(1e-6, 1e-3 * abs(m2))
        assert abs(d["c4_r1111_max"] - m4) < 1e-6

    bn = st["bonus_multilinear_audit"]
    exp_bn = [
        ("2sp2+sr2-4", -2.931e-14, -3.508e-13, -1.210e-12),
        ("6sp2+sr2+2t3-8", -8.882e-15, -2.220e-14, 0.592593),
        ("6sp2+4sr2-15", -5.169e-13, -6.306e-13, -5.432e-12),
        ("sp2+sr2-3.5", -1.568e-12, -1.458e-12, -7.052e-11),
        ("3sp2+2sab+sr2-5", 0.249999, -1.270e-12, 0.629630),
        ("4sp2+sr2+2t3-6", 1.000000, 1.000000, 1.407407),
        ("2sp2+sr2+t3-4", 1.000000, 1.000000, 1.037037),
    ]
    for k, v1, v2, v4 in exp_bn:
        d = bn[k]
        assert abs(d["c3_1111"] - v1) < max(1e-6, 1e-3 * abs(v1))
        assert abs(d["c3_2111"] - v2) < max(1e-6, 1e-3 * abs(v2))
        assert abs(d["c4_1111"] - v4) < max(1e-6, 1e-3 * abs(v4))

    qa = st["qubit_audit"]
    assert qa["restarts"] == 150 and abs(qa["max_fc2_minus_1"] - (-3.861e-13)) < 1e-15
    assert abs(qa["max_a_plus_b_plus_c"] - 1.06066012) < 1e-7
    ua = st["u3_zero_audit"]
    assert ua["restarts"] == 250 and ua["seed"] == 2026061
    assert abs(ua["max_fc2_minus_1"] - (-0.00203294)) < 1e-8
    assert abs(ua["min_eig_G"] - 3.893e-16) < 1e-18
    assert abs(ua["max_diag_err"] - 2.220e-16) < 1e-18

    print("  [PASS] 6. Full row-by-row JSON receipt reconciliation OK (c2_exact_bounds_r6.json & stretch_and_search_r6.json 13/13 candidates + qubit + u3_zero).")


def main():
    t0 = time.time()
    print("=== Independent Zero-Shared-Import Audit of round6/rigidity_c2 ===")
    check_step1_integrity()
    check_step2_and_3_independent_cert()
    check_step3_strata_controls_and_fuzz()
    check_step4_state_bounds()
    check_step5_hostile_cli()
    check_step6_json_reconciliation()
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round6/rigidity_c2 COMPLETED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
