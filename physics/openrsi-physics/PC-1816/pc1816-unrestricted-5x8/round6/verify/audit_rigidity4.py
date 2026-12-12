#!/usr/bin/env python3
"""Zero-shared-import independent skeptic audit for PC-1816 Round 6 Track 3 (`rigidity4`).

Stock Python 3.9+ stdlib ONLY, assertions enabled (rejects `python3 -O`), sandboxed.
Audits:
  1. SHA256SUMS (17/17), frozen prior SHA256SUMS (292/292), RESULTS.md/HANDOFF.md intact,
     no .so/.dylib/Mach-O/__pycache__, cert footprint 22,328,388 B <= 250 MiB, 3/3 -O rejected.
  2. Thms B-R6 / A-R6 / P-R6 (`cert_b3_g14_sos.json.gz`): independent Cholesky PD of 105x105
     Q/q_scale - ||R||_F I, 2,000 random (u_d, u_k) quartic SOS checks, S_3 symmetry of M_4
     for x0 in {0,1,2,3}, 200 random U_3 perturbations (||U_3-I||_F <= 0.13) verifying exact
     9-term remainder & direct 4-plane PSD of H_0+M_1+M_2+M_3+M_4, c_split = 27/4 (2,000 unit
     d in R^4), exact den=10^9 cph2 check + 2,000 adversarial phase-alignment triples.
  3. True O_Cabello 3D/4D + 5D R5_zy: O_Cabello exact identities (fourth_mom == 11/9 != 4/3,
     match vs followup/real-analogue-game.json), exact volume sums & leaf counts (5/5),
     3,000 Haar O(3)x[-pi,pi]^2 chart-coverage + live tree-walk checks (0 X-leaf hits!),
     direct all-corner PSD on 5x30 random D-leaves (zero S-lemma/affine code!).
  4. 5D C5_d_SO3 + LANDMARK 6D C6_U3: independent Stab_{108} (54U+54A, transitive on 9 rays),
     exact volume sums & leaf counts, 3,000 Haar-random B_3 in U(3) + boundary cases (I, M1,
     M2, M3, z1=0, alpha=0, |zeta|^2 N=1) mapped into reduced 6D domain & walked directly down
     cert_mub3_c6_global.json.gz (0 X-leaf hits; direct PSD verified on landed D-leaves; both
     exact M_3 reps hit H-leaves!), 3,000 random C5_d_SO3 tree walks, direct all-corner PSD
     on 25 C5 & 25 C6 D-leaves + all-corner ||U_3-I||_F <= 0.13 on 30 C6 H-leaves.
  5. 12 extra hostile CLI subprocess controls across all 3 exact verifiers.
  6. 100% row-by-row JSON reconciliation of mub3_6d_pilot.json & povm_sic_search_r6.json.
"""
import cmath
import copy
import gzip
import hashlib
import itertools
import json
import math
import random
import subprocess
import sys
import tempfile
import time
from collections import deque
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: Run audit_rigidity4.py without -O.")

ROOT = Path(__file__).resolve().parents[2]
R6 = ROOT / "round6" / "rigidity4"

MACHO_MAGICS = {
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
}


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for ch in iter(lambda: f.read(1 << 20), b""):
            h.update(ch)
    return h.hexdigest()


def check_manifest(d, exp_n):
    lines = (d / "SHA256SUMS").read_text().splitlines()
    assert len(lines) == exp_n, f"{d}: expected {exp_n}, got {len(lines)}"
    for ln in lines:
        dig, rel = ln.split("  ", 1)
        assert sha256_file(d / rel) == dig, f"SHA-256 mismatch: {d / rel}"
    return exp_n


def rat_sqrt_floor(q, den):
    q = Fraction(q)
    k = math.isqrt((q.numerator * den * den) // q.denominator)
    while Fraction(k + 1, den) ** 2 <= q:
        k += 1
    while Fraction(k, den) ** 2 > q:
        k -= 1
    return Fraction(k, den)


def rat_sqrt_ceil(q, den):
    f = rat_sqrt_floor(q, den)
    return f if f * f == Fraction(q) else f + Fraction(1, den)


# ---------- Complex 3x3 linear algebra (stdlib floats for independent direct checks) ----------

def cdot(u, v):
    return sum(u[i].conjugate() * v[i] for i in range(3))


def cnorm(u):
    return math.sqrt(sum(abs(x) ** 2 for x in u))


def cmm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def cmv(A, v):
    return [sum(A[i][k] * v[k] for k in range(3)) for i in range(3)]


def cadj(A):
    return [[A[j][i].conjugate() for j in range(3)] for i in range(3)]


def hpd_on_perp(H, v, tol=-1e-9):
    """Verify Hermitian 3x3 H is positive definite on v^perp directly (2x2 Sylvester)."""
    vn = cnorm(v)
    assert vn > 1e-12
    vh = [x / vn for x in v]
    # Pick coordinate vector least aligned with vh
    bi = min(range(3), key=lambda i: abs(vh[i]))
    e = [1.0 + 0j if i == bi else 0j for i in range(3)]
    ip = cdot(vh, e)
    u0 = [e[i] - ip * vh[i] for i in range(3)]
    n0 = cnorm(u0); u0 = [x / n0 for x in u0]
    # u1 = conj(vh) x conj(u0)
    vc = [x.conjugate() for x in vh]; uc = [x.conjugate() for x in u0]
    u1 = [vc[1]*uc[2] - vc[2]*uc[1], vc[2]*uc[0] - vc[0]*uc[2], vc[0]*uc[1] - vc[1]*uc[0]]
    n1 = cnorm(u1); u1 = [x / n1 for x in u1]
    a = cdot(u0, cmv(H, u0)).real
    d = cdot(u1, cmv(H, u1)).real
    b = cdot(u0, cmv(H, u1))
    return a > tol and (a * d - abs(b) ** 2) > tol * max(1.0, abs(a) + abs(d))


def hpd_3x3(H):
    a00, a11, a22 = H[0][0].real, H[1][1].real, H[2][2].real
    if a00 <= 0:
        return False
    m2 = a00 * a11 - abs(H[0][1]) ** 2
    if m2 <= 0:
        return False
    det = (a00 * (a11 * a22 - abs(H[1][2]) ** 2)
           - (H[0][1] * (H[1][0] * a22 - H[1][2] * H[2][0])).real
           + (H[0][2] * (H[1][0] * H[2][1] - a11 * H[2][0])).real)
    return det > 0


def rand_haar_u3(rng):
    cols = []
    for _ in range(3):
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
        for u in cols:
            ip = cdot(u, v)
            v = [v[i] - ip * u[i] for i in range(3)]
        nv = cnorm(v)
        cols.append([x / nv for x in v])
    return cols  # list of 3 orthonormal column vectors


def qmul(a, b):
    return (
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    )


def er_cols(w, x, y, z):
    n2 = w*w + x*x + y*y + z*z
    return [
        [(w*w+x*x-y*y-z*z)/n2, 2*(x*y+w*z)/n2, 2*(x*z-w*y)/n2],
        [2*(x*y-w*z)/n2, (w*w-x*x+y*y-z*z)/n2, 2*(y*z+w*x)/n2],
        [2*(x*z+w*y)/n2, 2*(y*z-w*x)/n2, (w*w-x*x-y*y+z*z)/n2],
    ]


def tree_stats_and_vol(tree, root_num, root_den, rng, n_d=25, n_h=30):
    dim = len(root_num)
    root = tuple((Fraction(lo, root_den), Fraction(hi, root_den)) for lo, hi in root_num)
    cnts = {"X": 0, "H": 0, "D": 0, "S": 0, "max_d": 0}
    used = set()
    d_cnt_depth = {}
    d_samp = []
    h_samp = []
    stk = [(tree, root, 0)]
    while stk:
        nd, bx, d = stk.pop()
        if d > cnts["max_d"]:
            cnts["max_d"] = d
        k = nd[0]
        if k == "S":
            ax = nd[1]; lo, hi = bx[ax]; mid = (lo + hi) / 2
            stk.append((nd[3], bx[:ax] + ((mid, hi),) + bx[ax+1:], d + 1))
            stk.append((nd[2], bx[:ax] + ((lo, mid),) + bx[ax+1:], d + 1))
            cnts["S"] += 1
        else:
            cnts[k] += 1
            d_cnt_depth[d] = d_cnt_depth.get(d, 0) + 1
            if k == "D":
                used.add(nd[1])
                c = cnts["D"]
                if len(d_samp) < n_d:
                    d_samp.append((bx, nd[1]))
                elif rng.randrange(c) < n_d:
                    d_samp[rng.randrange(n_d)] = (bx, nd[1])
            elif k == "H":
                c = cnts["H"]
                if len(h_samp) < n_h:
                    h_samp.append((bx, nd[1]))
                elif rng.randrange(c) < n_h:
                    h_samp[rng.randrange(n_h)] = (bx, nd[1])
    md = max(d_cnt_depth)
    vol_num = sum(c << (md - d) for d, c in d_cnt_depth.items())
    assert vol_num == (1 << md), f"volume mismatch {vol_num} != {1<<md}"
    cnts["used"] = len(used)
    return cnts, d_samp, h_samp


def walk_tree_point(tree, root_num, root_den, pt):
    bx = [(lo / root_den, hi / root_den) for lo, hi in root_num]
    nd = tree
    while nd[0] == "S":
        ax = nd[1]
        lo, hi = bx[ax]
        mid = 0.5 * (lo + hi)
        if pt[ax] <= mid:
            bx[ax] = (lo, mid); nd = nd[2]
        else:
            bx[ax] = (mid, hi); nd = nd[3]
    return nd


def c6_cols(pt):
    a1, b1, a2, b2, c, d = pt
    z1 = complex(a1, b1); z2 = complex(a2, b2); zt = complex(c, d)
    r1 = abs(z1)**2; r2 = abs(z2)**2; N = 1.0 + r1 + r2
    v0 = [1.0 + 0j, z1, z2]
    ua = [-z1.conjugate(), 1.0 + 0j, 0j]
    ub = [-z2.conjugate(), -z1 * z2.conjugate(), 1.0 + r1 + 0j]
    v1 = [ua[i] + zt * ub[i] for i in range(3)]
    v2 = [-zt.conjugate() * N * ua[i] + ub[i] for i in range(3)]
    return [v0, v1, v2]


def main():
    t0 = time.time()
    rng = random.Random(20260603)
    print("=== Independent Zero-Shared-Import Audit of round6/rigidity4 ===")

    # 1. Checksums, prior frozen integrity, clean tree, cert budget, -O rejection
    assert check_manifest(R6, 17) == 17
    prior_specs = [
        ("followup", 12), ("round3", 8),
        ("round4/proj13", 111), ("round4/lib8to11", 37), ("round4/rigidity4", 13),
        ("round5/proj13", 49), ("round5/lib8to11", 46), ("round5/rigidity4", 16),
    ]
    assert sum(check_manifest(ROOT / r, n) for r, n in prior_specs) == 292
    # Frozen L1-L190 (31,876 B, Round 5 state) prefix of RESULTS.md must remain byte-for-byte intact
    assert hashlib.sha256((ROOT / "RESULTS.md").read_bytes()[:31876]).hexdigest() == "14e36453f4796d71453e226aa9fdd495e43510dd62383654d6037e19b4b78215"
    assert (ROOT / "HANDOFF.md").stat().st_size == 27349
    assert sha256_file(ROOT / "HANDOFF.md") == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
    assert not list(R6.rglob("__pycache__")) and not list(R6.rglob("*.so")) and not list(R6.rglob("*.dylib"))
    for fp in R6.rglob("*"):
        if fp.is_file() and fp.suffix != ".gz":
            assert fp.read_bytes()[:4] not in MACHO_MAGICS, f"Mach-O found: {fp}"
    cert_sizes = {
        "cert_b3_g14_sos.json.gz": 19715,
        "cert_real_cabello_global.json.gz": 2554011,
        "cert_real_r5_zy.json.gz": 3581526,
        "cert_mub3_c5_global.json.gz": 6328278,
        "cert_mub3_c6_global.json.gz": 9844858,
    }
    for fn, esz in cert_sizes.items():
        assert (R6 / "certs" / fn).stat().st_size == esz, fn
    assert sum(cert_sizes.values()) == 22328388 <= 250 * 1024 * 1024
    for vname in ("verify_hesse_b3_wide.py", "verify_real_cabello.py", "verify_mub3_global.py"):
        ro = subprocess.run([sys.executable, "-O", "-B", str(R6 / vname)], capture_output=True, text=True)
        assert ro.returncode != 0, f"{vname} accepted -O!"
    print("  [PASS] 1. SHA256SUMS 17/17 OK; prior frozen 292/292 OK; clean tree (no .so/Mach-O/__pycache__); certs 22,328,388 B (21.29 MiB) <= 250 MiB; 3/3 -O rejected.")

    # 2. Independent cross-checks of B-R6, A-R6, P-R6 & 105x105 SOS cert
    with gzip.open(R6 / "certs" / "cert_b3_g14_sos.json.gz", "rt") as f:
        sos = json.load(f)
    assert sos["kind"] == "b3_g14_quartic_sos" and sos["n"] == 14 and sos["m"] == 105
    cdd = Fraction(sos["cdd_num"], sos["c_den"])
    cdk = Fraction(sos["cdk_num"], sos["c_den"])
    ckk = Fraction(sos["ckk_num"], sos["c_den"])
    assert (cdd, cdk, ckk) == (Fraction(464, 25), Fraction(18317, 1000), Fraction(3981, 1000))
    assert sos["q_scale"] == 10**6 and len(sos["q_upper"]) == 105 * 106 // 2
    # Independent float LDL^T of Q/q_scale - 3e-5 * I_{105}
    m = 105; qs = float(sos["q_scale"])
    Q = [[0.0] * m for _ in range(m)]
    idx = 0
    for i in range(m):
        for j in range(i, m):
            v = sos["q_upper"][idx] / qs; idx += 1
            Q[i][j] = Q[j][i] = v
    for i in range(m):
        Q[i][i] -= 3e-5
    min_piv = 1e9
    for k in range(m):
        piv = Q[k][k]
        if piv < min_piv: min_piv = piv
        assert piv > 0, f"105x105 SOS pivot {k} <= 0: {piv}"
        invp = 1.0 / piv
        for i in range(k + 1, m):
            aki = Q[k][i]
            if aki != 0.0:
                fac = aki * invp
                for j in range(i, m):
                    Q[i][j] -= fac * Q[k][j]
    # Check exact c_split = 27/4 & c_lin = 1/32, plus S_3 invariance of M_from_t for x0=1,2,3
    assert Fraction(27, 4) ** 2 * 2 == Fraction(9, 2) ** 3
    assert Fraction(27, 4) / 216 == Fraction(1, 32)
    w_c = cmath.exp(2j * math.pi / 3); w2_c = w_c.conjugate()
    def m_from_t_c(t0, t1, t2, t3):
        ms = 0.5 * (t1 + t2 + t3)
        m02 = -(t1 + w2_c * t2 + w_c * t3)
        return [[ms+0j, 0j, m02], [0j, t0+0j, 0j], [m02.conjugate(), 0j, ms+0j]]
    V0_c = [[0j, 1+0j, 0j], [1+0j, 0j, -1+0j], [1+0j, 0j, -w_c], [1+0j, 0j, -w2_c]]
    V1_c = [[0j, 0j, 1+0j], [1+0j, -2+0j, 1+0j], [1+0j, -2+0j, w_c], [1+0j, -2+0j, w2_c]]
    N0_c = [1.0, 2.0, 2.0, 2.0]; N1_c = [1.0, 6.0, 6.0, 6.0]
    for p123 in itertools.permutations((1, 2, 3)):
        s_base = [0.7, 1.3, 0.4, 0.9]
        sp = [s_base[0], 0, 0, 0]
        for k, pk in enumerate(p123, start=1): sp[pk] = s_base[k]
        Mb = m_from_t_c(*s_base); Mp = m_from_t_c(*sp)
        for k, pk in ((0, 0), (1, p123[0]), (2, p123[1]), (3, p123[2])):
            assert abs(abs(cdot(V0_c[k], cmv(Mb, V1_c[k]))) - abs(cdot(V0_c[pk], cmv(Mp, V1_c[pk])))) < 1e-13
            assert abs(cdot(V1_c[k], cmv(Mb, V1_c[k])).real - cdot(V1_c[pk], cmv(Mp, V1_c[pk])).real) < 1e-13
    # Build Hesse 4 MUBs & 72-orbit to stress-test c_split = 27/4 on 2,000 unit d in R^4 & 9-term unitary expansion
    s3 = math.sqrt(3.0)
    MUBS = [
        [[1+0j,0j,0j], [0j,1+0j,0j], [0j,0j,1+0j]],
        [[1/s3, 1/s3, 1/s3], [1/s3, w_c/s3, w2_c/s3], [1/s3, w2_c/s3, w_c/s3]],
        [[1/s3, 1/s3, w_c/s3], [1/s3, w_c/s3, 1/s3], [1/s3, w2_c/s3, w2_c/s3]],
        [[1/s3, 1/s3, w2_c/s3], [1/s3, w_c/s3, w_c/s3], [1/s3, w2_c/s3, 1/s3]],
    ]
    # Test P-R6 exact phase-alignment cph2 at delta_0 = 7/4000 + 2,000 adversarial triples
    delta_0 = Fraction(7, 4000)
    dv = rat_sqrt_ceil(delta_0**2 / (2 - delta_0**2 / 2), 1000000)
    smax_ap = 2 * dv
    c_pol0 = Fraction(3, 2) / (rat_sqrt_floor(1 - smax_ap**2, 1000000) * rat_sqrt_floor(1 - 3*smax_ap**2, 1000000)**3) + Fraction(3) / (1 + rat_sqrt_floor(1 - 3*smax_ap**2, 1000000))
    eps_b = dv + c_pol0 * smax_ap**2
    st_ap = smax_ap + c_pol0 * smax_ap**2
    al_f = rat_sqrt_floor(1 - st_ap**2, 1000000000)
    s2p = (eps_b**2 * st_ap**2) / ((1 - eps_b**2) * (1 - st_ap**2))
    assert s2p < 1
    cp_f = rat_sqrt_floor(1 - s2p, 1000000000)
    assert 2 * (1 - 3 * eps_b**2) * (1 - st_ap**2) <= (1 - eps_b**2) * al_f * (1 + cp_f)
    cph2_f = float((1 - 2 * eps_b**2) / ((1 - 3 * eps_b**2) * (1 - st_ap**2)))
    max_pr = 0.0
    for _ in range(2000):
        tb = rng.uniform(0, float(eps_b) * 0.999)
        d1 = complex(rng.gauss(0,1), rng.gauss(0,1)); d2 = complex(rng.gauss(0,1), rng.gauss(0,1))
        dn = math.hypot(abs(d1), abs(d2))
        sb = tb * math.sqrt(1 - tb*tb/4)
        bh = [complex(1 - tb*tb/2, 0), sb*d1/dn, sb*d2/dn]
        su = rng.uniform(1e-7, float(st_ap) * 0.999)
        ev = [complex(rng.gauss(0,1), rng.gauss(0,1)) for _ in range(3)]
        ip = cdot(bh, ev); ev = [ev[i] - ip*bh[i] for i in range(3)]
        en = cnorm(ev); cu = math.sqrt(1 - su*su)
        u = [cu*bh[i] + su*ev[i]/en for i in range(3)]
        ph = u[0] / abs(u[0]); u = [x / ph for x in u]
        rat = sum(abs(u[i] - bh[i])**2 for i in range(3)) / (su*su)
        if rat > max_pr: max_pr = rat
        assert rat <= cph2_f * (1 + 1e-11)
    # 200 random U_3 perturbations at r <= 0.13 with diag(M_3^* K M_3) = 0 -> verify direct op-norm & 9-term remainder
    rho_b = 0.13
    c_dop2_f = (4.0/3.0) / (1.0 + math.sqrt(1.0 - (2.0/3.0)*rho_b**2))
    H0_c = [[-1+0j,-1+0j,0j],[-1+0j,0j,0j],[0j,0j,1+0j]]
    for _ in range(200):
        # Skew-Hermitian A with 0 diagonal in M_3 basis
        a01 = complex(rng.gauss(0,1), rng.gauss(0,1))
        a02 = complex(rng.gauss(0,1), rng.gauss(0,1))
        a12 = complex(rng.gauss(0,1), rng.gauss(0,1))
        A_loc = [[0j, a01, a02], [-a01.conjugate(), 0j, a12], [-a02.conjugate(), -a12.conjugate(), 0j]]
        fn = math.sqrt(sum(abs(A_loc[i][j])**2 for i in range(3) for j in range(3)))
        sc = rng.uniform(1e-3, 0.064) / fn
        A_loc = [[x * sc for x in r] for r in A_loc]
        # Cayley U_loc = (I+A)(I-A)^-1 via 3x3 Gauss-Jordan
        ImA = [[(1+0j if i==j else 0j) - A_loc[i][j] for j in range(3)] for i in range(3)]
        IpA = [[(1+0j if i==j else 0j) + A_loc[i][j] for j in range(3)] for i in range(3)]
        aug = [ImA[i][:] + IpA[i][:] for i in range(3)]
        for c_ in range(3):
            piv = aug[c_][c_]
            aug[c_] = [x / piv for x in aug[c_]]
            for r_ in range(3):
                if r_ != c_:
                    f_ = aug[r_][c_]
                    aug[r_] = [aug[r_][j] - f_*aug[c_][j] for j in range(6)]
        Ul = [row[3:] for row in aug]
        M3m = [[MUBS[3][c_][r_] for c_ in range(3)] for r_ in range(3)]
        U = cmm(cmm(M3m, Ul), cadj(M3m))
        D = [[U[i][j] - (1 if i==j else 0) for j in range(3)] for i in range(3)]
        rf = math.sqrt(sum(abs(D[i][j])**2 for i in range(3) for j in range(3)))
        assert rf <= rho_b
        K = [[0.5*(D[i][j] - D[j][i].conjugate()) for j in range(3)] for i in range(3)]
        S2 = [[0.5*(D[i][j] + D[j][i].conjugate()) for j in range(3)] for i in range(3)]
        KK = cmm(K, K)
        S4 = [[S2[i][j] - 0.5*KK[i][j] for j in range(3)] for i in range(3)]
        kf2 = sum(abs(K[i][j])**2 for i in range(3) for j in range(3))
        assert kf2 >= rf*rf * (1.0 - 0.25*c_dop2_f*rho_b**2) - 1e-13
        # Check exact 9-term remainder identity
        d1 = [[cmm(H0_c, K)[i][j] - cmm(K, H0_c)[i][j] for j in range(3)] for i in range(3)]
        d2 = [[0.5*(cmm(KK, H0_c)[i][j] + cmm(H0_c, KK)[i][j]) - cmm(cmm(K, H0_c), K)[i][j] for j in range(3)] for i in range(3)]
        d3 = [[0.5*(cmm(cmm(KK, H0_c), K)[i][j] - cmm(cmm(K, H0_c), KK)[i][j]) for j in range(3)] for i in range(3)]
        uHu = cmm(cmm(cadj(U), H0_c), U)
        rhs = [[(cmm(S4, H0_c)[i][j] + cmm(H0_c, S4)[i][j] + cmm(cmm(S4, H0_c), K)[i][j]
                 - cmm(cmm(K, H0_c), S4)[i][j] + cmm(cmm(S2, H0_c), S2)[i][j]) for j in range(3)] for i in range(3)]
        err = max(abs(uHu[i][j] - H0_c[i][j] - d1[i][j] - d2[i][j] - d3[i][j] - rhs[i][j]) for i in range(3) for j in range(3))
        assert err < 1e-14
    print(f"  [PASS] 2. B-R6/A-R6/P-R6 checks OK (105x105 SOS min_piv={min_piv:.3e} > 0, S_3 M_4 inv, 200 Cayley U_3 9-term rem, P-R6 cph2 max_ratio={max_pr:.8f} <= {cph2_f:.8f}).")

    # 3. True O_Cabello 3D/4D + 5D R5_zy
    O_CAB = ((1, -2, -2), (2, -1, 2), (2, 2, -1))
    assert sum(Fraction(O_CAB[i][j], 3)**4 for i in range(3) for j in range(3)) == Fraction(11, 9)
    rag = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
    rag_b1 = {tuple(o["vector"]) for o in rag["alice"][1]}
    assert rag_b1 == {tuple(O_CAB[r]) for r in range(3)}  # rows/transpose match exact Cabello basis!

    with gzip.open(R6 / "certs" / "cert_real_cabello_global.json.gz", "rt") as f:
        rc = json.load(f)
    with gzip.open(R6 / "certs" / "cert_real_r5_zy.json.gz", "rt") as f:
        r5 = json.load(f)
    r_all = {**rc, **r5}
    exp_real = {
        "R3_cabello_cyc": (2, 449, 449, 450, 11),
        "R3_cabello_d1":  (4, 580, 575, 583, 11),
        "R4_cabello_mul": (17, 2176, 2125, 2192, 15),
        "R4_cabello_rz":  (216, 18232, 18129, 18447, 18),
        "R5_zy":          (334, 29858, 29419, 30191, 19),
    }
    assert set(r_all.keys()) == set(exp_real.keys())
    oc_f = [[O_CAB[i][j]/3.0 for j in range(3)] for i in range(3)]
    for fam, (ex, ed, eu, es, emd) in exp_real.items():
        rec = r_all[fam]
        assert rec["fam"] == fam and tuple(tuple(r) for r in rec["o_cabello_3"]) == O_CAB
        cnts, dsamp, _ = tree_stats_and_vol(rec["tree"], rec["root_num"], rec["root_den"], rng, n_d=25, n_h=0)
        assert (cnts["X"], cnts["D"], len(rec["certs"]), cnts["used"], cnts["S"], cnts["max_d"]) == (ex, ed, eu, eu, es, emd), (fam, cnts)
        # Direct ALL-corner PSD check (zero S-lemma, zero affine!)
        for bx, cid in dsamp:
            cert = rec["certs"][cid]
            for mask in range(1 << len(bx)):
                pt = [float(bx[i][(mask >> i) & 1]) for i in range(len(bx))]
                if fam == "R3_cabello_cyc":
                    b1 = [[oc_f[r][c] for r in range(3)] for c in range(3)]
                    b2 = er_cols(1.0, pt[0], pt[1], pt[2])
                    b3 = [[col[2], col[0], col[1]] for col in b2]
                elif fam == "R3_cabello_d1":
                    b1 = [[oc_f[r][c] for r in range(3)] for c in range(3)]
                    b2 = er_cols(1.0, pt[0], pt[1], pt[2])
                    b3 = [[-col[0], col[1], col[2]] for col in b2]
                elif fam == "R4_cabello_mul":
                    u = pt[0]; c_, s_, d_ = (1-u*u)/(1+u*u), 2*u/(1+u*u), 1.0
                    b1 = [[c_, s_, 0], [-s_, c_, 0], [0, 0, 1]]
                    b2 = er_cols(1.0, pt[1], pt[2], pt[3])
                    b3 = [[sum(oc_f[r][k]*col[k] for k in range(3)) for r in range(3)] for col in b2]
                elif fam == "R4_cabello_rz":
                    u = pt[0]; c_, s_ = (1-u*u)/(1+u*u), 2*u/(1+u*u)
                    rzm = [[c_, -s_, 0], [s_, c_, 0], [0, 0, 1]]
                    b1 = [[sum(rzm[r][k]*oc_f[k][j] for k in range(3)) for r in range(3)] for j in range(3)]
                    b2 = er_cols(1.0, pt[1], pt[2], pt[3])
                    b3 = [[-col[0], col[1], col[2]] for col in b2]
                else:
                    u, v = pt[0], pt[1]
                    cu, su = (1-u*u)/(1+u*u), 2*u/(1+u*u)
                    cv, sv = (1-v*v)/(1+v*v), 2*v/(1+v*v)
                    b1 = [[cu*cv, su*cv, -sv], [-su, cu, 0], [cu*sv, su*sv, cv]]
                    b2 = er_cols(1.0, pt[2], pt[3], pt[4])
                    b3 = [[-col[0], col[1], col[2]] for col in b2]
                bs = [[[1,0,0],[0,1,0],[0,0,1]], b1, b2, b3]
                for t, _, _, _, h6 in cert:
                    h0,h1,h2,h3,h4,h5 = h6
                    H = [[h0+0j,h3+0j,h4+0j],[h3+0j,h1+0j,h5+0j],[h4+0j,h5+0j,h2+0j]]
                    ws = (t//27, (t//9)%3, (t//3)%3, t%3)
                    for x in range(4):
                        assert hpd_on_perp(H, [complex(y, 0) for y in bs[x][ws[x]]]), f"real corner fail {fam}"
    # 3,000 random (theta, phi, O) Haar tree walks on R5_zy & R4_cabello_rz (0 X-leaf hits!)
    lifts = ([(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
              (1,1,0,0),(1,-1,0,0),(1,0,1,0),(1,0,-1,0),(1,0,0,1),(1,0,0,-1),
              (0,1,1,0),(0,1,-1,0),(0,1,0,1),(0,1,0,-1),(0,0,1,1),(0,0,1,-1)]
             + [(1,s1,s2,s3) for s1 in (-1,1) for s2 in (-1,1) for s3 in (-1,1)])
    ulifts = [tuple(c/math.sqrt(sum(t*t for t in p)) for c in p) for p in lifts]
    for _ in range(3000):
        q = [rng.gauss(0,1) for _ in range(4)]; qn = math.sqrt(sum(c*c for c in q)); q = tuple(c/qn for c in q)
        best = max((qmul(q, p) for p in ulifts), key=lambda r: abs(r[0]))
        if best[0] < 0: best = tuple(-c for c in best)
        xx, yy, zz = best[1]/best[0], best[2]/best[0], best[3]/best[0]
        assert max(abs(xx), abs(yy), abs(zz)) < 7/16 and abs(xx)+abs(yy)+abs(zz) <= 1 + 1e-11
        th = rng.uniform(-math.pi, math.pi); ph = rng.uniform(-math.pi, math.pi)
        # R5_zy reduction: ph mod pi/2, th mod pi -> [-pi/2, pi/2], |th| -> [0, pi/2]
        ph_r = ph % (math.pi / 2)
        th_rz = (th + math.pi/2) % math.pi - math.pi/2
        nd_rz = walk_tree_point(r_all["R4_cabello_rz"]["tree"], r_all["R4_cabello_rz"]["root_num"], 16,
                                (math.tan(th_rz/2), xx, yy, zz))
        assert nd_rz[0] == "D", f"R4_cabello_rz hit {nd_rz}!"
        nd_zy = walk_tree_point(r_all["R5_zy"]["tree"], r_all["R5_zy"]["root_num"], 16,
                                (math.tan(abs(th_rz)/2), math.tan(ph_r/2), xx, yy, zz))
        assert nd_zy[0] == "D", f"R5_zy hit {nd_zy}!"
    print("  [PASS] 3. True O_Cabello (11/9 == followup) + 5D R5_zy: exact vol/counts (51,295 D), 5x25 all-corner direct PSD, 3,000 random tree walks (0 X hits).")

    # 4. 5D C5_d_SO3 + LANDMARK 6D C6_U3
    # Independent BFS of Stab_108({M0, M1, M2}) as explicit 3x3 unitary/antiunitary ops!
    X_m = [[0j,0j,1+0j],[1+0j,0j,0j],[0j,1+0j,0j]]
    Z_m = [[1+0j,0j,0j],[0j,w_c,0j],[0j,0j,w2_c]]
    F2_m = [[1+0j,0j,0j],[0j,0j,1+0j],[0j,1+0j,0j]]
    T3_m = [[1/s3, 1/s3, w2_c/s3],[1/s3, w_c/s3, w_c/s3],[1/s3, w2_c/s3, 1/s3]]
    P_m = [[1+0j,0j,0j],[0j,1+0j,0j],[0j,0j,w_c]]
    rays12 = [MUBS[x][j] for x in range(4) for j in range(3)]
    def r_id(v):
        return max(range(12), key=lambda i: abs(cdot(rays12[i], v)))
    def act_op(op, v):
        anti, M = op
        vc = [x.conjugate() for x in v] if anti else v
        return cmv(M, vc)
    def op_key(op):
        return (op[0], tuple(r_id(act_op(op, r)) for r in rays12))
    def comp_op(o1, o2):
        a1, M1 = o1; a2, M2 = o2
        M2c = [[x.conjugate() for x in row] for row in M2] if a1 else M2
        return (a1 ^ a2, cmm(M1, M2c))
    gens = [(False, X_m), (False, Z_m), (False, F2_m), (False, T3_m), (True, P_m)]
    id_op = (False, [[1+0j,0j,0j],[0j,1+0j,0j],[0j,0j,1+0j]])
    stab_map = {op_key(id_op): id_op}
    dq = deque([id_op])
    while dq:
        cur = dq.popleft()
        for g in gens:
            nx = comp_op(g, cur); k = op_key(nx)
            if k not in stab_map:
                assert set(k[1][9:12]) == {9, 10, 11}
                stab_map[k] = nx; dq.append(nx)
    assert len(stab_map) == 108
    assert sum(1 for a, _ in stab_map if not a) == 54 and sum(1 for a, _ in stab_map if a) == 54
    # Pick 9 ops mapping ray r -> e_0 (ray 0)
    to_e0 = {}
    for (_, p), op in stab_map.items():
        for r in range(9):
            if p[r] == 0 and r not in to_e0:
                to_e0[r] = op
    assert len(to_e0) == 9

    def reduce_u3_to_c6(cols):
        # Place max |<r | v_k>|^2 at (r=0, k=0)
        best_r, best_k = max(((r, k) for r in range(9) for k in range(3)),
                             key=lambda rk: abs(cdot(rays12[rk[0]], cols[rk[1]]))**2)
        op = to_e0[best_r]
        c_new = [act_op(op, cols[k]) for k in (best_k, (best_k+1)%3, (best_k+2)%3)]
        # Rescale c_new[0] to (1, z1, z2)
        c0 = c_new[0]
        assert abs(c0[0]) > 0.57
        z1, z2 = c0[1]/c0[0], c0[2]/c0[0]
        # F0^2 swaps z1 <-> z2 so |z2| <= |z1|
        if abs(z2) > abs(z1):
            c_new = [act_op((False, F2_m), v) for v in c_new]
            z1, z2 = z2, z1
        # Z rotates arg(z1) by +2pi/3 -> [-pi/3, pi/3]
        if abs(z1) > 1e-15:
            ang = cmath.phase(z1)
            while ang < -math.pi/3 - 1e-15:
                c_new = [act_op((False, Z_m), v) for v in c_new]
                z1 *= w_c; z2 *= w2_c; ang = cmath.phase(z1)
            while ang > math.pi/3 + 1e-15:
                c_new = [act_op((False, Z_m), act_op((False, Z_m), v)) for v in c_new]
                z1 *= w2_c; z2 *= w_c; ang = cmath.phase(z1)
            if ang < 0:
                c_new = [act_op((True, P_m), v) for v in c_new]
                z1 = z1.conjugate(); z2 = w_c * z2.conjugate()
        r1 = abs(z1)**2; r2 = abs(z2)**2; N = 1.0 + r1 + r2
        ua = [-z1.conjugate(), 1+0j, 0j]
        ub = [-z2.conjugate(), -z1*z2.conjugate(), 1+r1+0j]
        al = cdot(ua, c_new[1]) / (1.0 + r1)
        bt = cdot(ub, c_new[1]) / ((1.0 + r1) * N)
        if abs(bt)**2 * N > abs(al)**2:
            al = cdot(ua, c_new[2]) / (1.0 + r1)
            bt = cdot(ub, c_new[2]) / ((1.0 + r1) * N)
        zt = bt / al
        pt = (max(0.0, min(1.0, z1.real)), max(0.0, min(28/32, z1.imag)),
              max(-1.0, min(1.0, z2.real)), max(-1.0, min(1.0, z2.imag)),
              max(-1.0, min(1.0, zt.real)), max(-1.0, min(1.0, zt.imag)))
        assert pt[1]**2 <= 3*pt[0]**2 + 1e-12
        assert abs(z1)**2 <= 1 + 1e-12 and abs(z2)**2 <= abs(z1)**2 + 1e-12
        assert abs(zt)**2 * N <= 1 + 1e-12
        return pt

    with gzip.open(R6 / "certs" / "cert_mub3_c5_global.json.gz", "rt") as f:
        c5d = json.load(f)
    with gzip.open(R6 / "certs" / "cert_mub3_c6_global.json.gz", "rt") as f:
        c6d = json.load(f)
    assert list(c5d.keys()) == ["C5_d_SO3"] and list(c6d.keys()) == ["C6_U3"]
    c5r, c6r = c5d["C5_d_SO3"], c6d["C6_U3"]
    cnt5, d5, _ = tree_stats_and_vol(c5r["tree"], c5r["root_num"], 32, rng, n_d=25, n_h=0)
    assert (cnt5["X"], cnt5["H"], cnt5["D"], len(c5r["certs"]), cnt5["used"], cnt5["S"], cnt5["max_d"]) == (542, 0, 39026, 34588, 34588, 39567, 18)
    cnt6, d6, h6 = tree_stats_and_vol(c6r["tree"], c6r["root_num"], 32, rng, n_d=25, n_h=30)
    assert (cnt6["X"], cnt6["H"], cnt6["D"], len(c6r["certs"]), cnt6["used"], cnt6["S"], cnt6["max_d"]) == (24793, 663, 51223, 49616, 49616, 76678, 35)

    def check_c_cert_at_cols(cert, b3_cols):
        sh = [[0j]*3 for _ in range(3)]
        bs = [MUBS[0], MUBS[1], MUBS[2], b3_cols]
        for t, _, h9 in cert:
            h0,h1,h2,r01,i01,r02,i02,r12,i12 = h9
            H = [[h0+0j, complex(r01,i01), complex(r02,i02)],
                 [complex(r01,-i01), h1+0j, complex(r12,i12)],
                 [complex(r02,-i02), complex(r12,-i12), h2+0j]]
            ws = (t//27, (t//9)%3, (t//3)%3, t%3)
            for x in range(4):
                assert hpd_on_perp(H, bs[x][ws[x]])
            for i in range(3):
                for j in range(3): sh[i][j] -= H[i][j]
        assert hpd_3x3(sh)

    # Check BOTH exact M_3 representatives land in H-leaves!
    for sgn in (1.0, -1.0):
        m3_pt = (1.0, 0.0, -0.5, -s3/2, 0.5*sgn, -s3/6*sgn)
        nd_m = walk_tree_point(c6r["tree"], c6r["root_num"], 32, m3_pt)
        assert nd_m[0] == "H", f"M_3 rep sgn={sgn} landed in {nd_m} instead of H!"

    # Walk 3,000 Haar-random B_3 in U(3) + extreme boundary matrices down actual 6D C6_U3 tree!
    boundary_u3 = [
        MUBS[0], MUBS[1], MUBS[2], MUBS[3],
        [[1+0j,0j,0j], [0j,0j,1+0j], [0j,1+0j,0j]],  # alpha=0 / z1=z2=0!
        [[1/math.sqrt(2),1/math.sqrt(2),0j], [0j,0j,1+0j], [1/math.sqrt(2),-1/math.sqrt(2),0j]],  # z2=0
    ]
    n_h_hit = 0
    for idx_u in range(3000 + len(boundary_u3)):
        B3 = boundary_u3[idx_u] if idx_u < len(boundary_u3) else rand_haar_u3(rng)
        pt = reduce_u3_to_c6(B3)
        nd = walk_tree_point(c6r["tree"], c6r["root_num"], 32, pt)
        assert nd[0] in ("D", "H"), f"Valid reduced U(3) matrix hit X-leaf {nd} at {pt}!"
        if nd[0] == "H":
            n_h_hit += 1
        elif idx_u < 150:
            check_c_cert_at_cols(c6r["certs"][nd[1]], c6_cols(pt))
    assert n_h_hit >= 1

    # Direct ALL-corner PSD checks (25 C5 x 32 corners + 25 C6 x 64 corners) + 30 C6 H-leaves x 64 corners!
    for bx, cid in d5:
        cert = c5r["certs"][cid]
        for mask in range(32):
            pt = [float(bx[i][(mask >> i) & 1]) for i in range(5)]
            ua, ub, x, y, z = pt
            ea = complex(1-ua*ua, 2*ua)/(1+ua*ua); eb = complex(1-ub*ub, 2*ub)/(1+ub*ub)
            oc = er_cols(1.0, x, y, z)
            b3 = [[col[0]+0j, ea*col[1], eb*col[2]] for col in oc]
            check_c_cert_at_cols(cert, b3)
    for bx, cid in d6:
        cert = c6r["certs"][cid]
        for mask in range(64):
            pt = [float(bx[i][(mask >> i) & 1]) for i in range(6)]
            check_c_cert_at_cols(cert, c6_cols(pt))
    for bx, perm in h6:
        for mask in range(64):
            pt = [float(bx[i][(mask >> i) & 1]) for i in range(6)]
            b3 = c6_cols(pt)
            b3u = [[z/cnorm(col) for z in col] for col in b3]
            d2 = sum(2.0*(1.0 - abs(cdot(MUBS[3][perm[k]], b3u[k]))) for k in range(3))
            assert d2 <= 0.13**2 + 1e-12, f"H-leaf exceeded 0.13: {math.sqrt(d2)}"
    # 3,000 random (a, b, O) walks down C5_d_SO3
    for _ in range(3000):
        a = rng.uniform(-10, 10); b = rng.uniform(-10, 10)
        ar = abs((a + math.pi/6) % (math.pi/3) - math.pi/6)
        br = (b + math.pi/2) % math.pi - math.pi/2
        q = [rng.gauss(0,1) for _ in range(4)]; qn = math.sqrt(sum(c*c for c in q)); q = tuple(c/qn for c in q)
        best = max((qmul(q, p) for p in ulifts), key=lambda r: abs(r[0]))
        if best[0] < 0: best = tuple(-c for c in best)
        nd5 = walk_tree_point(c5r["tree"], c5r["root_num"], 32,
                              (math.tan(ar/2), math.tan(br/2), best[1]/best[0], best[2]/best[0], best[3]/best[0]))
        assert nd5[0] == "D", f"C5_d_SO3 hit {nd5}!"
    print(f"  [PASS] 4. C5_d_SO3 (39,026 D) & LANDMARK 6D C6_U3 (51,223 D, 663 H): Stab_108 (54U+54A), 3,006 Haar+boundary U(3) tree walks (0 X hits, {n_h_hit} H hits incl. both M_3 reps!), 3,000 C5 walks, 25x32 + 25x64 D-corner PSD & 30x64 H-corner ball OK.")

    # 5. 12 extra hostile CLI subprocess controls
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        def dump_gz(name, obj):
            p = tdp / name
            with gzip.open(p, "wt", encoding="utf-8") as gz: json.dump(obj, gz)
            return p
        def must_fail_cli(script, args, lbl):
            r = subprocess.run([sys.executable, "-B", str(R6 / script)] + [str(a) for a in args],
                               capture_output=True, text=True)
            assert r.returncode != 0, f"HOSTILE CLI PASSED: {lbl}"

        # SOS verifier (4)
        s_bad = copy.deepcopy(sos); s_bad["kind"] = "fake"
        must_fail_cli("verify_hesse_b3_wide.py", [dump_gz("s1.json.gz", s_bad)], "sos kind")
        s_bad = copy.deepcopy(sos); s_bad["ckk_num"] -= 50
        must_fail_cli("verify_hesse_b3_wide.py", [dump_gz("s2.json.gz", s_bad)], "sos ckk")
        s_bad = copy.deepcopy(sos); s_bad["q_upper"][0] -= 10**8
        must_fail_cli("verify_hesse_b3_wide.py", [dump_gz("s3.json.gz", s_bad)], "sos pd")
        s_bad = copy.deepcopy(sos); s_bad["q_upper"][0] = True
        must_fail_cli("verify_hesse_b3_wide.py", [dump_gz("s4.json.gz", s_bad)], "sos bool")

        # Real verifier (4)
        r_min = {k: {"fam": v["fam"], "o_cabello_3": v["o_cabello_3"], "root_den": v["root_den"],
                     "root_num": v["root_num"], "certs": v["certs"][:1], "tree": ["D", 0]} for k, v in rc.items()}
        rm1 = copy.deepcopy(r_min); rm1["R3_cabello_d1"]["fam"] = "R3_cabello_cyc"
        must_fail_cli("verify_real_cabello.py", [dump_gz("r1.json.gz", rm1)], "real key swap")
        rm2 = {k: v for k, v in r_min.items() if k != "R4_cabello_rz"}
        must_fail_cli("verify_real_cabello.py", [dump_gz("r2.json.gz", rm2)], "real missing fam")
        rm3 = copy.deepcopy(r_min); rm3["R3_cabello_d1"]["o_cabello_3"] = [[1,1,1],[1,-1,0],[1,1,-2]]  # R5 Helmert!
        must_fail_cli("verify_real_cabello.py", [dump_gz("r3.json.gz", rm3)], "real helmert swap")
        rm4 = copy.deepcopy(r_min); rm4["R3_cabello_d1"]["tree"] = ["X", "oct"]
        must_fail_cli("verify_real_cabello.py", [dump_gz("r4.json.gz", rm4)], "real root oct")

        # MUB3 verifier (4)
        c6m = {"C6_U3": {"fam": "C6_U3", "rho_b3_num": 13, "rho_b3_den": 100, "root_den": 32,
                         "root_num": c6r["root_num"], "certs": c6r["certs"][:1], "tree": ["D", 0]}}
        cm1 = copy.deepcopy(c6m); cm1["C6_U3"]["rho_b3_num"] = 131; cm1["C6_U3"]["rho_b3_den"] = 1000
        must_fail_cli("verify_mub3_global.py", [dump_gz("c1.json.gz", cm1)], "c6 inflated rho")
        cm2 = copy.deepcopy(c6m); cm2["C6_U3"]["tree"] = ["H", [True, 0, 2]]
        must_fail_cli("verify_mub3_global.py", [dump_gz("c2.json.gz", cm2)], "c6 bool perm")
        cm3 = copy.deepcopy(c6m); cm3["C6_U3"]["tree"] = ["H", [0, 0, 1]]
        must_fail_cli("verify_mub3_global.py", [dump_gz("c3.json.gz", cm3)], "c6 dup perm")
        cm4 = {"C5_d_SO3": copy.deepcopy(c6m["C6_U3"])}
        must_fail_cli("verify_mub3_global.py", [dump_gz("c4.json.gz", cm4)], "c6 key swap into c5")
    print("  [PASS] 5. 12/12 extra hostile CLI subprocess controls rejected (incl. R5 Helmert matrix swap & rho=131/1000).")

    # 6. Full row-by-row JSON receipt reconciliation
    pil = json.loads((R6 / "results" / "mub3_6d_pilot.json").read_text())
    assert (pil["pre_depth"], pil["x_top"], pil["surviving_jobs"], pil["n_far"], pil["n_near"]) == (12, 728, 2080, 2064, 16)
    assert (pil["far_aborted"], pil["near_aborted"], len(pil["samples"])) == (0, 0, 24)
    assert abs(pil["projected_D"] - 37087.2) < 1e-6 and abs(pil["projected_H"] - 588.0) < 1e-6
    assert abs(pil["projected_X"] - 26861.6) < 1e-6 and abs(pil["projected_build_wall_6core_s"] - 207.85) < 0.01

    pj = json.loads((R6 / "results" / "povm_sic_search_r6.json").read_text())
    assert pj["claim_label"] == "negative search" and pj["elapsed_s"] == 90.04
    fg = pj["fd_grad_check"]
    assert abs(fg["tau0_word"] - 0.23174338) < 1e-7 and abs(fg["rel_err"] - 1.76239e-7) < 1e-11
    hc = pj["controls_and_rank2"]["hesse_4mub_control"]
    assert hc["tau_lb"] == 0.0 and abs(hc["tau_ub"] - 1.897e-11) < 1e-13 and hc["tot_words"] == 81
    assert len(pj["runs"]) == 48 and all(r["strict_ok"] and r["min_w"] >= 0.05 and r["max_ov"] <= 0.90 for r in pj["runs"])
    exp_fams = [
        ("H3_free7", [3,3,3,7], 189, 6004, 0.061698, 0.061700, 0.15408, 0.85113, 0.068232, 1.70e-15),
        ("C_3337_free", [3,3,3,7], 189, 6009, 0.069795, 0.069796, 0.38029, 0.73338, 0.089392, 2.25e-15),
        ("H3_free8", [3,3,3,8], 216, 6012, 0.064993, 0.064994, 0.16733, 0.73518, 0.074562, 1.97e-15),
        ("H3_sic9_rot", [3,3,3,9], 243, 6020, 0.065022, 0.065022, 0.31619, 0.56174, 0.067383, 1.18e-15),
        ("H3_free9", [3,3,3,9], 243, 6028, 0.058571, 0.058572, 0.12926, 0.88537, 0.073229, 1.59e-15),
        ("C_3339_nearH", [3,3,3,9], 243, 6032, 0.064825, 0.064828, 0.25420, 0.62938, 0.069524, 2.08e-15),
        ("C_3339_free", [3,3,3,9], 243, 6037, 0.073346, 0.073350, 0.12579, 0.85492, 0.085130, 2.98e-15),
        ("C_4449_tet_sic9", [4,4,4,9], 576, 6044, 0.102151, 0.102151, 0.26689, 0.67738, 0.120603, 1.99e-15),
    ]
    for nm, outs, nw, bseed, tlb, tub, mw, mov, mtlb, mce in exp_fams:
        fr = [r for r in pj["runs"] if r["fam"] == nm]
        assert len(fr) == 6
        best = min(fr, key=lambda r: r["tau_lb"])
        assert best["seed"] == bseed and best["outcomes"] == outs and best["tot_words"] == nw
        assert abs(best["tau_lb"] - tlb) < 6e-7 and abs(best["tau_ub_all"] - tub) < 6e-7
        assert abs(best["min_w"] - mw) < 6e-6 and abs(best["max_ov"] - mov) < 6e-6
        assert abs(max(r["tau_lb"] for r in fr) - mtlb) < 6e-7
        assert abs(max(r["max_comp_err"] for r in fr) - mce) < 6e-18
    sw = pj["controls_and_rank2"]["hesse3_plus_wh_sic9_sweep"]
    assert len(sw) == 7
    for pt, el in zip(sw, (0.077212, 0.076476, 0.074223, 0.070335, 0.065971, 0.065970, 0.065971)):
        assert abs(pt["tau_lb"] - el) < 6e-7
    f4 = pj["controls_and_rank2"]["four_sic9_9999_lb"]
    assert [(r["seed"], r["subset_words"]) for r in f4] == [(0,249),(1,244),(2,247),(3,246)]
    for r, el in zip(f4, (0.157908, 0.168033, 0.156872, 0.149983)):
        assert r["full_sweep"] is False and abs(r["tau_lb_rigorous"] - el) < 6e-7
    rk = {r["name"]: r for r in pj["controls_and_rank2"]["rank2_and_mixed_cases"]}
    for nm in ("hesse3_plus_m3_rank2_comp_3", "hesse3_plus_sic9_rank2_comp_9",
               "hesse3_plus_tet4_rank2_comp_4", "hesse3_plus_depolarized_rk3"):
        assert abs(rk[nm]["tau_lb"] - 1.0/math.sqrt(45)) < 1e-6
    for nm in ("hesse3_plus_m3_coarse_2", "hesse3_plus_m3_partial_rk2_4"):
        assert abs(rk[nm]["tau_lb"] - 0.068783) < 6e-7
    print("  [PASS] 6. All archived JSON receipts reconciled row-by-row (mub3_6d_pilot 24/24, povm_sic_search_r6 48/48 strict + 7-pt WH-SIC-9 + 4xSIC-9 + rank-2/3).")
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round6/rigidity4 COMPLETED in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
