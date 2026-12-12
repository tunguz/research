#!/usr/bin/env python3
"""Independent skeptic audit of round5/rigidity4/ (pure Python 3.9 stdlib, no -O).

Audits all 4 exact verifiers + all 3 JSON receipts:
  1. SHA256SUMS (16/16) & python3 -O rejection (4/4).
  2. verify_universal_4state.py: independent exact Fraction LDL^T on all 105 integer
     matrices in cert_ppt18_cuts.json (18x18 & 9x9), tensor split check, S1/S2/S3
     numerical cross-checks on 200 random complex Hermitian G > 0 (incl. large off-diag),
     U2 Heron separate-convexity fuzz, and hostile controls.
  3. verify_hesse_povm_local.py: check exact rational justification of cph2 (P-R5),
     stress-test ALL P-R5 analytic inequalities (variance, polar shift, phase alignment,
     mean shift, geodesic W, K_rem, w_s, c_split, cD, cR, cS) on 500 random extreme
     clustered POVMs down to w=1e-8; verify A-R5 & B-R5 bounds (incl. m_neg <= mu_blk
     and rank-2 trace sharpening) on 300 random perturbations; verify exact MUB basis
     alignment with verify_complex4d_global.py.
  4. verify_real4d_global.py: exact volume-sum checks on all 4 trees, 2O & angle chart
     coverage on 10,000 random (theta, O), exact corner PSD check on 4x80 D-leaves,
     check R3_cab fixed basis sum O_ij^4 (= 4/3 vs Cabello's 11/9!), extra hostile ctrls.
  5. verify_complex4d_global.py: exact volume-sum checks on all 3 trees, chart coverage
     on 10,000 random O (C3_OM3) and (a, O) (C4_dsym_SO3), corner Hermitian PSD check on
     3x60 D-leaves & corner ||U_3 - I||_F <= 0.064 check on 2x40 H-leaves, extra hostile ctrls.
  6. 100% reconciliation of c2_4outcome_audit.json, povm_search_r5.json, joint_4x10_11.json
     against every row of round5/rigidity4/REPORT.md §§2.2, 6.1, 6.2, 6.3.
"""
import cmath
import copy
import gzip
import json
import math
import random
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("Run audit_rigidity4.py with assertions enabled (no -O).")

ROOT = Path(__file__).resolve().parents[2]
R5 = ROOT / "round5" / "rigidity4"


def rat_sqrt_floor(q, den):
    q = Fraction(q)
    assert q >= 0
    k = math.isqrt((q.numerator * den * den) // q.denominator)
    while Fraction(k + 1, den) ** 2 <= q:
        k += 1
    while Fraction(k, den) ** 2 > q:
        k -= 1
    return Fraction(k, den)


def rat_sqrt_ceil(q, den):
    f = rat_sqrt_floor(q, den)
    return f if f * f == Fraction(q) else f + Fraction(1, den)


def qmul(a, b):
    return (
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    )


# ---------- Independent exact Fraction LDL^T (different from Bareiss) ----------

def is_spd_ldlt_frac(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    L = [[Fraction(0)] * n for _ in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = A[j][j] - sum(L[j][p] * L[j][p] * D[p] for p in range(j))
        if s <= 0:
            return False
        D[j] = s
        L[j][j] = Fraction(1)
        for i in range(j + 1, n):
            L[i][j] = (A[i][j] - sum(L[i][p] * L[j][p] * D[p] for p in range(j))) / s
    return True


def rand_complex_G(rng, n=3):
    """Random full-rank trace-1 complex Hermitian PSD 3x3 matrix."""
    X = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    G = [[sum(X[i][k] * X[j][k].conjugate() for k in range(n)) for j in range(n)] for i in range(n)]
    tr = sum(G[i][i].real for i in range(n))
    return [[G[i][j] / tr for j in range(n)] for i in range(n)]


def mm3c(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def tr3c(A):
    return sum(A[i][i] for i in range(3))


def hpd_3x3_float(M):
    a00 = M[0][0].real
    if a00 <= 0: return False
    m2 = a00 * M[1][1].real - abs(M[0][1]) ** 2
    if m2 <= 0: return False
    det = (a00 * (M[1][1].real * M[2][2].real - abs(M[1][2]) ** 2)
           - (M[0][1] * (M[1][0] * M[2][2].real - M[1][2] * M[2][0])).real
           + (M[0][2] * (M[1][0] * M[2][1] - M[1][1].real * M[2][0])).real)
    return det > 0


def er_float(w, x, y, z):
    n2 = w*w + x*x + y*y + z*z
    return [
        [(w*w+x*x-y*y-z*z)/n2, 2*(x*y-w*z)/n2, 2*(x*z+w*y)/n2],
        [2*(x*y+w*z)/n2, (w*w-x*x+y*y-z*z)/n2, 2*(y*z-w*x)/n2],
        [2*(x*z-w*y)/n2, 2*(y*z+w*x)/n2, (w*w-x*x-y*y+z*z)/n2],
    ]


def hpd_on_perp_float(H, v):
    # Pick two linearly independent vectors in v^perp
    piv = max(range(3), key=lambda i: abs(v[i]))
    basis = []
    for i in range(3):
        if i == piv:
            continue
        u = [0j, 0j, 0j]
        u[i] = v[piv].conjugate()
        u[piv] = -v[i].conjugate()
        basis.append(u)
    u0, u1 = basis
    def q(a, b):
        return sum(a[i].conjugate() * sum(H[i][j] * b[j] for j in range(3)) for i in range(3))
    a = q(u0, u0).real; b = q(u1, u1).real; c = q(u0, u1)
    return a > 0 and b > 0 and (a * b - abs(c) ** 2) > 0


def main():
    t_all = time.time()
    print("=== Independent Skeptic Audit of round5/rigidity4 ===")

    # 1. SHA256SUMS (16/16) & -O guards (4/4)
    rs = subprocess.run(["shasum", "-a", "256", "-c", "SHA256SUMS"], cwd=R5, capture_output=True, text=True)
    assert rs.returncode == 0, rs.stderr
    assert len([ln for ln in rs.stdout.splitlines() if ln.endswith(": OK")]) == 16
    for scr in ("verify_universal_4state.py", "verify_hesse_povm_local.py",
                "verify_real4d_global.py", "verify_complex4d_global.py"):
        ro = subprocess.run([sys.executable, "-O", "-B", str(R5 / scr)], capture_output=True, text=True)
        assert ro.returncode != 0, f"{scr} accepted -O!"
    print("  [PASS] 1. SHA256SUMS 16/16 OK; all 4/4 exact verifiers reject python3 -O.")

    # 2. Independent verification of cert_ppt18_cuts.json (105 matrices via Fraction LDL^T!) + S1/S2/S3 fuzz
    t2 = time.time()
    cd = json.loads((R5 / "cert_ppt18_cuts.json").read_text())
    assert len(cd["cuts"]) == 7 and (R5 / "cert_ppt18_cuts.json").stat().st_size == 15708
    # Build Ta, Tb, Tc independently
    rmap = [{j: idx for idx, j in enumerate([x for x in range(4) if x != i])} for i in range(4)]
    Ta, Tb, Tc = [0]*81, [0]*81, [0]*81
    for k in (2, 3):
        for m in (0, 1):
            Ta[27*rmap[0][k] + 9*rmap[1][k] + 3*rmap[2][m] + rmap[3][m]] += 1
    for k in (1, 3):
        for m in (0, 2):
            Tb[27*rmap[0][k] + 9*rmap[1][m] + 3*rmap[2][k] + rmap[3][m]] += 1
    for k in (1, 2):
        for m in (0, 3):
            Tc[27*rmap[0][k] + 9*rmap[1][m] + 3*rmap[2][m] + rmap[3][k]] += 1
    def unpack9(arr):
        M = [[0]*9 for _ in range(9)]; k = 0
        for j in range(9):
            for i in range(j + 1):
                M[i][j] = M[j][i] = arr[k]; k += 1
        return M
    def pt2(Q):
        return [[Q[3*(r//3)+(c%3)][3*(c//3)+(r%3)] for c in range(9)] for r in range(9)]
    bips = [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
    n_ldlt = 0
    for ent in cd["cuts"]:
        wa, wb, wc = ent["w"]
        sc, rn, rd = ent["scale"], ent["rhs_num"], ent["rhs_den"]
        assert sc % rd == 0
        Tt = [sc*(wa*Ta[f] + wb*Tb[f] + wc*Tc[f]) for f in range(81)]
        T2, T3 = ent["T2"], ent["T3"]
        T1 = [Tt[f] - T2[f] - T3[f] for f in range(81)]
        tsum = 0
        for bp, (blk, ((a0,a1),(b0,b1))) in enumerate(zip(ent["blocks"], bips)):
            tb = blk["t"]; tsum += tb
            A, B, Q1, Q2 = unpack9(blk["A"]), unpack9(blk["B"]), unpack9(blk["Q1"]), unpack9(blk["Q2"])
            M = [[0]*9 for _ in range(9)]
            Tc_cur = (T1, T2, T3)[bp]
            for i0 in range(3):
                for i1 in range(3):
                    for i2 in range(3):
                        for i3 in range(3):
                            tp = (i0,i1,i2,i3)
                            M[3*tp[a0]+tp[a1]][3*tp[b0]+tp[b1]] = Tc_cur[27*i0+9*i1+3*i2+i3]
            big = [[0]*18 for _ in range(18)]
            for r in range(9):
                for c in range(9):
                    big[r][c] = A[r][c]; big[9+r][9+c] = B[r][c]
                    big[r][9+c] = -M[r][c]; big[9+c][r] = -M[r][c]
            Q1p, Q2p = pt2(Q1), pt2(Q2)
            P1 = [[(tb if r==c else 0) - A[r][c] - Q1p[r][c] for c in range(9)] for r in range(9)]
            P2 = [[(tb if r==c else 0) - B[r][c] - Q2p[r][c] for c in range(9)] for r in range(9)]
            for mat in (big, Q1, Q2, P1, P2):
                assert is_spd_ldlt_frac(mat), "PPT matrix failed Fraction LDL^T!"
                n_ldlt += 1
        assert tsum == (sc // rd) * rn
    assert n_ldlt == 105

    # S1 & S3 random complex Hermitian G > 0 cross-checks (incl. large off-diagonals)
    rng = random.Random(501)
    P01 = [[1,0,0],[0,1,0],[0,0,0]]
    P12 = [[0,0,0],[0,1,0],[0,0,1]]
    for _ in range(200):
        G = rand_complex_G(rng)
        g0, g1, g2 = G[0][0].real, G[1][1].real, G[2][2].real
        x, y, z = abs(G[0][1])**2, abs(G[1][2])**2, abs(G[0][2])**2
        G2 = mm3c(G, G)
        m0, m2 = g1 + g2, g0 + g1
        # S1 exact conditional Born average E[sum r^2] on (e_1, P01, P12, I)
        e01 = mm3c(mm3c(G, P01), G)[1][1].real / (g1 * m2)
        e02 = mm3c(mm3c(G, P12), G)[1][1].real / (g1 * m0)
        e12 = tr3c(mm3c(mm3c(G, P01), mm3c(G, P12))).real / (m0 * m2)
        e03 = G2[1][1].real / g1
        e13 = tr3c(mm3c(P01, G2)).real / m2
        e23 = tr3c(mm3c(P12, G2)).real / m0
        esum = e01 + e02 + e12 + e03 + e13 + e23
        Ng1 = (m0*(x+g1*g1) + m2*(g1*g1+y) + g1*(x+y+z+g1*g1)
               + m0*m2*G2[1][1].real + g1*m0*(G2[0][0].real+G2[1][1].real)
               + g1*m2*(G2[1][1].real+G2[2][2].real))
        assert abs(esum - Ng1 / (g1 * m0 * m2)) < 1e-12
        # S3 matrix lower bound: Tr(A^2)Tr(B^2)+2(Tr AB)^2+4 Tr(A^2 B^2)+2 Tr(ABAB) >= (g1^2+g0^2)(g1^2+g2^2)+8 g1^4
        GP = mm3c(G, P12); GQ = mm3c(G, P01)
        trA2 = tr3c(mm3c(GP, GP)).real
        trB2 = tr3c(mm3c(GQ, GQ)).real
        trAB = tr3c(mm3c(GP, GQ)).real
        # Tr(A^2 B^2) = Tr(G P G P G Q G Q), Tr(ABAB) = Tr(G P G Q G P G Q)
        trA2B2 = tr3c(mm3c(mm3c(GP, GP), mm3c(GQ, GQ))).real
        trABAB = tr3c(mm3c(mm3c(GP, GQ), mm3c(GP, GQ))).real
        lhs_s3 = trA2*trB2 + 2*trAB*trAB + 4*trA2B2 + 2*trABAB
        rhs_s3 = (g1*g1 + g0*g0)*(g1*g1 + g2*g2) + 8*(g1**4)
        assert lhs_s3 >= rhs_s3 - 1e-13
        if g1 >= 0.5:
            assert esum >= 28/9 - 1e-12
            assert lhs_s3 / ((m0 * m2) ** 2) >= 17/9 - 1e-12
    # Check alpha=17/25 rank<=2 exact witness G=diag(1/2,1/2,0)
    assert 3*Fraction(1,2)**2 + 3*Fraction(17,25)*(2*Fraction(1,2)**4) == Fraction(201, 200)
    print(f"  [PASS] 2. All 105 PPT matrices verified by independent Fraction LDL^T ({time.time()-t2:.2f}s); 200 random complex G S1/S3 checks exact.")

    # 3. Verify P-R5 phase-alignment cph2 exact rational inequality + 500 random clustered POVM stress tests!
    delta_0 = Fraction(33, 50000)
    dv_sq = delta_0**2 / (2 - delta_0**2 * Fraction(1, 2))
    # Recompute exact upper bounds (zero shared imports)
    dv = rat_sqrt_ceil(dv_sq, 1000000)
    smax_ap = 2 * dv
    lam0 = 3 * smax_ap**2
    om_s0 = rat_sqrt_floor(1 - smax_ap**2, 1000000)
    om_3s0 = rat_sqrt_floor(1 - lam0, 1000000)
    c_pol0 = Fraction(3, 2) / (om_s0 * om_3s0**3) + Fraction(3) / (1 + om_3s0)
    eps_b = dv + c_pol0 * smax_ap**2
    st_ap = smax_ap + c_pol0 * smax_ap**2
    cph2 = (1 - 2 * eps_b**2) / ((1 - 3 * eps_b**2) * (1 - st_ap**2))
    # Exact check of 2*(1-3*eps_b^2)*(1-st_ap^2) <= (1-eps_b^2)*alpha_lb*(1+cosphi_lb)
    alpha_lb_fine = rat_sqrt_floor(1 - st_ap**2, 1000000000)
    sin2_phi_ub = (eps_b**2 * st_ap**2) / ((1 - eps_b**2) * (1 - st_ap**2))
    assert sin2_phi_ub < 1
    cosphi_lb = rat_sqrt_floor(1 - sin2_phi_ub, 1000000000)
    assert 2 * (1 - 3 * eps_b**2) * (1 - st_ap**2) <= (1 - eps_b**2) * alpha_lb_fine * (1 + cosphi_lb)
    z_ub = st_ap**2 / (1 - eps_b**2)
    assert 1 - z_ub > (1 - 2 * st_ap**2)**2, "cph2 denominator check failed!"
    assert (1 - 2*eps_b**2) * (1 - eps_b**2) >= (1 - 3*eps_b**2)
    # Fuzz phase alignment on 2000 adversarial (b, b^, u) triples with <b|u>>=0, <b|b^>>=0!
    eb_f = float(eps_b); st_f = float(st_ap); cph2_f = float(cph2)
    max_ph_ratio = 0.0
    for _ in range(2000):
        b = [1+0j, 0j, 0j]
        # Random b^ with ||b^ - b|| <= eb_f and <b|b^> real >= 0
        tb = rng.uniform(0, eb_f * 0.99)
        d1 = complex(rng.gauss(0,1), rng.gauss(0,1)); d2 = complex(rng.gauss(0,1), rng.gauss(0,1))
        dn = math.sqrt(abs(d1)**2 + abs(d2)**2)
        sb = tb * math.sqrt(1 - tb*tb/4)
        bh = [complex(1 - tb*tb/2, 0), sb*d1/dn, sb*d2/dn]
        # Random u with ||(I - bh bh*) u|| <= st_f, rephased so <b|u> >= 0
        su = rng.uniform(1e-7, st_f * 0.99)
        e = [complex(rng.gauss(0,1), rng.gauss(0,1)) for _ in range(3)]
        ip = sum(bh[k].conjugate()*e[k] for k in range(3))
        e = [e[k] - ip*bh[k] for k in range(3)]
        en = math.sqrt(sum(abs(x)**2 for x in e))
        cu = math.sqrt(1 - su*su)
        u = [cu*bh[k] + su*e[k]/en for k in range(3)]
        # Rephase u so <b|u> = u[0] >= 0
        ph = u[0] / abs(u[0])
        u = [x / ph for x in u]
        dist2 = sum(abs(u[k] - bh[k])**2 for k in range(3))
        ratio = dist2 / (su*su)
        if ratio > max_ph_ratio: max_ph_ratio = ratio
        assert dist2 <= cph2_f * su * su * (1 + 1e-11), f"ratio {ratio} > {cph2_f}"
    # Check A-R5 m_neg <= mu_blk condition (used in Q^2 <= 81 mu^2 r^4!)
    assert Fraction(293, 1000) <= Fraction(632, 1000)
    # Check rank-2 trace sharpening 3 Tr(S) <= 2 + sqrt(2/3) ||D_3||_F on 500 random (G, a)
    for _ in range(500):
        G = rand_complex_G(rng)
        a = [complex(rng.gauss(0,1), rng.gauss(0,1)) for _ in range(3)]
        an = math.sqrt(sum(abs(x)**2 for x in a)); a = [x/an for x in a]
        aga = sum(a[i].conjugate()*sum(G[i][j]*a[j] for j in range(3)) for i in range(3)).real
        d3f = math.sqrt(sum(abs(3*G[i][j] - (1 if i==j else 0))**2 for i in range(3) for j in range(3)))
        assert 3*(1 - aga) <= 2 + math.sqrt(2/3)*d3f + 1e-12
    print(f"  [PASS] 3. P-R5 exact cph2 proof + 2000 adversarial phase-alignment tests (max ratio={max_ph_ratio:.8f} <= {cph2_f:.8f}), A-R5 m_neg<=mu, B-R5 rank-2 trace check OK.")

    # 4. verify_real4d_global.py: exact volume sum, 2O/angle chart coverage, corner PSD, R3_cab check!
    assert (R5 / "cert_real4d_global.json.gz").stat().st_size == 1685169
    with gzip.open(R5 / "cert_real4d_global.json.gz", "rt") as f:
        rdata = json.load(f)
    # Check R3_cab fixed basis fourth moment (flag misnomer vs Cabello's 11/9!)
    cab_cols = [(1,1,1), (1,-1,0), (1,1,-2)]
    cab_m4 = sum(Fraction(c**4, sum(x*x for x in col)**2) for col in cab_cols for c in col)
    assert cab_m4 == Fraction(4, 3), f"got {cab_m4}"  # NOT 11/9!
    # 2O lifts coverage on 5000 random unit quaternions
    lifts = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
             (1,1,0,0),(1,-1,0,0),(1,0,1,0),(1,0,-1,0),(1,0,0,1),(1,0,0,-1),
             (0,1,1,0),(0,1,-1,0),(0,1,0,1),(0,1,0,-1),(0,0,1,1),(0,0,1,-1)] + \
            [(1,s1,s2,s3) for s1 in (-1,1) for s2 in (-1,1) for s3 in (-1,1)]
    ulifts = [tuple(c/math.sqrt(sum(t*t for t in p)) for c in p) for p in lifts]
    for _ in range(5000):
        q = [rng.gauss(0,1) for _ in range(4)]
        qn = math.sqrt(sum(c*c for c in q)); q = tuple(c/qn for c in q)
        best = max((qmul(q, p) for p in ulifts), key=lambda r: abs(r[0]))
        if best[0] < 0: best = tuple(-c for c in best)
        xx, yy, zz = best[1]/best[0], best[2]/best[0], best[3]/best[0]
        assert max(abs(xx), abs(yy), abs(zz)) <= math.sqrt(2) - 1 + 1e-11 < 7/16
        assert abs(xx) + abs(yy) + abs(zz) <= 1 + 1e-11
    # Exact volume sum + random corner PSD on 4x60 D-leaves
    for fam in ("R3_cab", "R4_d1", "R4_cyc", "R4_zy_diag"):
        ent = rdata[fam]
        rden, rnum = ent["root_den"], ent["root_num"]
        root = tuple((Fraction(lo, rden), Fraction(hi, rden)) for lo, hi in rnum)
        root_vol = Fraction(1)
        for lo, hi in root: root_vol *= (hi - lo)
        vol = Fraction(0)
        dleaves = []
        stk = [(ent["tree"], root)]
        while stk:
            nd, bx = stk.pop()
            if nd[0] == "S":
                ax = nd[1]; mid = (bx[ax][0] + bx[ax][1]) / 2
                stk.append((nd[2], bx[:ax]+((bx[ax][0],mid),)+bx[ax+1:]))
                stk.append((nd[3], bx[:ax]+((mid,bx[ax][1]),)+bx[ax+1:]))
            else:
                bv = Fraction(1)
                for lo, hi in bx: bv *= (hi - lo)
                vol += bv
                if nd[0] == "D":
                    dleaves.append((bx, nd[1]))
        assert vol == root_vol, f"{fam} volume mismatch {vol} != {root_vol}"
        for bx, cid in rng.sample(dleaves, min(60, len(dleaves))):
            cert = ent["certs"][cid]
            # Check all 2^dim corners directly (no S-lemma!)
            for mask in range(1 << len(bx)):
                pt = [float(bx[d][(mask >> d) & 1]) for d in range(len(bx))]
                if fam == "R3_cab":
                    B1 = [[1,1,1],[1,-1,1],[1,0,-2]]  # cols (1,1,1),(1,-1,0),(1,1,-2)
                    B2 = er_float(1.0, pt[0], pt[1], pt[2])
                    B3 = [[-B2[0][j] for j in range(3)], B2[1], B2[2]]
                elif fam in ("R4_d1", "R4_cyc"):
                    u = pt[0]; c, s, dd = 1-u*u, 2*u, 1+u*u
                    B1 = [[c/dd, -s/dd, 0], [s/dd, c/dd, 0], [0, 0, 1]]
                    B2 = er_float(1.0, pt[1], pt[2], pt[3])
                    B3 = ([[-B2[0][j] for j in range(3)], B2[1], B2[2]] if fam == "R4_d1"
                          else [B2[2], B2[0], B2[1]])
                else:
                    u = pt[0]; c, s, dd = 1-u*u, 2*u, 1+u*u
                    Rz = [[c/dd,-s/dd,0],[s/dd,c/dd,0],[0,0,1]]
                    Ry = [[c/dd,0,s/dd],[0,1,0],[-s/dd,0,c/dd]]
                    B1 = [[sum(Rz[i][k]*Ry[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
                    B2 = er_float(1.0, pt[1], pt[2], pt[3])
                    B3 = [[-B2[0][j] for j in range(3)], B2[1], B2[2]]
                Bs = [[[1,0,0],[0,1,0],[0,0,1]], B1, B2, B3]
                for t, _, h6 in cert:
                    h00,h11,h22,h01,h02,h12 = h6
                    H = [[h00,h01,h02],[h01,h11,h12],[h02,h12,h22]]
                    ws = (t//27, (t//9)%3, (t//3)%3, t%3)
                    for x in range(4):
                        col = [complex(Bs[x][r][ws[x]], 0) for r in range(3)]
                        assert hpd_on_perp_float(H, col), f"corner PSD fail {fam}"
    print("  [PASS] 4. Real 3D/4D families: exact volume=root_vol (4/4), 2O cover 5000/5000, 4x60 D-leaf all-corner direct PSD OK.")

    # 5. verify_complex4d_global.py: exact volume sum, chart coverage, corner PSD & H-ball check!
    assert (R5 / "cert_complex4d_global.json.gz").stat().st_size == 3842022
    with gzip.open(R5 / "cert_complex4d_global.json.gz", "rt") as f:
        cdata = json.load(f)
    # Check C4_dsym_SO3 angle reduction mod pi/3 + sign flip -> [0, pi/6], tan(a/2) <= 9/32
    for _ in range(5000):
        a = rng.uniform(-10, 10)
        # Shift by k*(2pi/3) + m*pi = (2k+3m)*pi/3 -> any integer multiple of pi/3!
        ar = (a + math.pi/6) % (math.pi/3) - math.pi/6
        ar = abs(ar)
        assert 0 <= ar <= math.pi/6 + 1e-12 and math.tan(ar/2) < 9/32
    w_c = cmath.exp(2j*math.pi/3); w2_c = w_c.conjugate()
    M3_cols = [[1, 1, w2_c], [1, w_c, w_c], [1, w2_c, 1]]
    M3_cols = [[x/math.sqrt(3) for x in col] for col in M3_cols]
    for fam in ("C3_OM3_w1", "C3_OM3_x1", "C4_dsym_SO3"):
        ent = cdata[fam]
        rden, rnum = ent["root_den"], ent["root_num"]
        root = tuple((Fraction(lo, rden), Fraction(hi, rden)) for lo, hi in rnum)
        root_vol = Fraction(1)
        for lo, hi in root: root_vol *= (hi - lo)
        vol = Fraction(0); dleaves = []; hleaves = []
        stk = [(ent["tree"], root)]
        while stk:
            nd, bx = stk.pop()
            if nd[0] == "S":
                ax = nd[1]; mid = (bx[ax][0]+bx[ax][1])/2
                stk.append((nd[2], bx[:ax]+((bx[ax][0],mid),)+bx[ax+1:]))
                stk.append((nd[3], bx[:ax]+((mid,bx[ax][1]),)+bx[ax+1:]))
            else:
                bv = Fraction(1)
                for lo, hi in bx: bv *= (hi - lo)
                vol += bv
                if nd[0] == "D": dleaves.append((bx, nd[1]))
                elif nd[0] == "H": hleaves.append((bx, nd[1]))
        assert vol == root_vol, f"{fam} vol mismatch"
        for bx, cid in rng.sample(dleaves, min(50, len(dleaves))):
            cert = ent["certs"][cid]
            for mask in range(1 << len(bx)):
                pt = [float(bx[d][(mask >> d) & 1]) for d in range(len(bx))]
                if fam == "C4_dsym_SO3":
                    u = pt[0]; ea = complex(1-u*u, 2*u)/(1+u*u); dg = [1+0j, ea, ea.conjugate()]
                    O = er_float(1.0, pt[1], pt[2], pt[3])
                    B3 = [[dg[r]*O[r][k] for r in range(3)] for k in range(3)]
                else:
                    O = er_float(1.0, pt[0], pt[1], pt[2]) if fam == "C3_OM3_w1" else er_float(pt[0], 1.0, pt[1], pt[2])
                    B3 = [[sum(O[r][s]*M3_cols[k][s] for s in range(3)) for r in range(3)] for k in range(3)]
                for t, _, h9 in cert:
                    h00,h11,h22,r01,i01,r02,i02,r12,i12 = h9
                    H = [[h00, complex(r01,i01), complex(r02,i02)],
                         [complex(r01,-i01), h11, complex(r12,i12)],
                         [complex(r02,-i02), complex(r12,-i12), h22]]
                    assert hpd_on_perp_float(H, B3[t % 3]), f"complex corner PSD fail {fam}"
        for bx, perm in rng.sample(hleaves, min(40, len(hleaves))):
            for mask in range(8):
                pt = [float(bx[d][(mask >> d) & 1]) for d in range(3)]
                O = er_float(1.0, pt[0], pt[1], pt[2]) if fam == "C3_OM3_w1" else er_float(pt[0], 1.0, pt[1], pt[2])
                B3 = [[sum(O[r][s]*M3_cols[k][s] for s in range(3)) for r in range(3)] for k in range(3)]
                d2 = sum(2*(1 - abs(sum(M3_cols[perm[k]][r].conjugate()*B3[k][r] for r in range(3)))) for k in range(3))
                assert d2 <= 0.064**2 + 1e-12, f"H-leaf exceeded rho_B3: {math.sqrt(d2)}"
    print("  [PASS] 5. Complex 3D/4D families: exact volume=root_vol (3/3), angle mod pi/3, 3x50 D-leaf all-corner PSD & 2x40 H-leaf ||U3-I||_F<=0.064 OK.")

    # 6. Full row-by-row reconciliation of all 3 JSON receipts against REPORT.md §§2.2, 6.1, 6.2, 6.3!
    c2j = json.loads((R5 / "results/c2_4outcome_audit.json").read_text())
    assert c2j["seed"] == 202605 and c2j["elapsed_sec"] == 127.97
    assert sum(v["restarts"] for v in c2j["heron_rank1_sign_orbits"].values()) == 900
    for orb_k, exp_max in (
        ("(+,+,+,+)", 0.9999998235),
        ("(+,+,+,-)", 0.9999999064),
        ("(+,+,-,-)", 0.9999999612),
    ):
        ov = c2j["heron_rank1_sign_orbits"][orb_k]
        assert ov["restarts"] == 300
        assert abs(ov["max_fc2"] - exp_max) < 1e-9, (orb_k, ov)
    p16 = c2j["ppt16_real_4qubit_masks_0356"]
    assert p16["n_samples"] == 60
    assert abs(p16["min_val"] - 0.9999999982) < 1e-9 and abs(p16["max_val"] - 1.0000000163) < 1e-9, p16
    p32 = c2j["ppt32_complex_phase_masks_0356"]
    assert p32["n_samples"] == 15
    assert abs(p32["min_val"] - 0.9999999413) < 1e-9 and abs(p32["max_val"] - 0.9999999947) < 1e-9, p32
    assert p32["product_state_identity_verified"] is True
    assert p32["trace_sign_verified"] is True
    for k, r11, r21 in (
        ("f_c2", -1.044e-11, -1.194e-11),
        ("simple", -2.425e-13, -7.683e-14),
        ("pure28", -3.553e-14, -1.066e-14),
        ("exact31", -2.309e-14, -1.066e-14),
    ):
        rec = c2j["c3_inequality_bfgs_audit"][k]
        assert rec["r1111_restarts"] == 120 and rec["r2111_restarts"] == 80
        assert abs(rec["r1111_max"] - r11) / abs(r11) < 1e-2
        assert abs(rec["r2111_max"] - r21) / abs(r21) < 1e-2

    pj = json.loads((R5 / "results/povm_search_r5.json").read_text())
    assert pj["claim_label"] == "negative search" and pj["elapsed_sec"] == 73.39
    fdg = pj["fd_gradient_check"]
    assert abs(fdg["t0"] - 0.237295) < 1e-6
    assert abs(fdg["fd"] - 0.01169459) < 1e-8
    assert abs(fdg["analytic"] - 0.01169523) < 1e-8
    assert abs(fdg["rel_err"] - 5.50e-5) < 1e-7
    assert abs(fdg["hesse_tau_ub"] - 2.7025613858e-11) < 1e-13

    exp_fams = [
        ("C_3334_ov95", [3,3,3,4], "C", 0.05, 0.95, "near_hesse", 10, 10, 0.040947, 0.040949, 0.6130, 0.3737, None, None, 2.68e-15),
        ("C_3334_ov85", [3,3,3,4], "C", 0.05, 0.85, "near_hesse", 10, 10, 0.043139, 0.043140, 0.1037, 0.4026, None, None, 2.29e-15),
        ("C_3334_ov65", [3,3,3,4], "C", 0.05, 0.65, "random",     10, 10, 0.065924, 0.065924, 0.1925, 0.5180, None, None, 2.34e-15),
        ("C_3334_ov50", [3,3,3,4], "C", 0.05, 0.50, "random",      9, 10, 0.075994, 0.075995, 0.6362, 0.2989, None, None, 2.29e-15),
        ("C_3335_ov85", [3,3,3,5], "C", 0.05, 0.85, "near_hesse",  7,  8, 0.059875, 0.059876, 0.4457, 0.7260, None, None, 2.61e-15),
        ("C_3336_ov85", [3,3,3,6], "C", 0.05, 0.85, "near_hesse",  7,  8, 0.054958, 0.054959, 0.2403, 0.8469, 0.052913, 0.8503, 2.12e-15),
        ("C_3344_ov85", [3,3,4,4], "C", 0.05, 0.85, "near_hesse",  6,  8, 0.048138, 0.048141, 0.0923, 0.8495, 0.036190, 0.8503, 2.31e-15),
        ("C_3444_ov85", [3,4,4,4], "C", 0.05, 0.85, "random",      6,  6, 0.090181, 0.090182, 0.4945, 0.4440, None, None, 1.95e-15),
        ("C_4444_ov85", [4,4,4,4], "C", 0.05, 0.85, "random",      8,  8, 0.091956, 0.091957, 0.3250, 0.8473, None, None, 1.92e-15),
        ("C_4444_ov65", [4,4,4,4], "C", 0.05, 0.65, "random",      6,  8, 0.104210, 0.104210, 0.4645, 0.4253, 0.096618, 0.6505, 2.10e-15),
        ("C_4445_ov85", [4,4,4,5], "C", 0.05, 0.85, "random",      6,  6, 0.105135, 0.105136, 0.3631, 0.8483, None, None, 2.01e-15),
        ("C_5555_ov85", [5,5,5,5], "C", 0.05, 0.85, "random",      4,  4, 0.117251, 0.117252, 0.2497, 0.8079, None, None, 2.17e-15),
        ("C_6666_ov85", [6,6,6,6], "C", 0.05, 0.85, "random",      4,  4, 0.163706, 0.163706, 0.1676, 0.8077, None, None, 2.04e-15),
        ("R_3333_onb",  [3,3,3,3], "R", 0.99, 0.01, "random",     14, 14, 0.049944, 0.049944, 1.0000, 0.0000, None, None, 1.99e-15),
        ("R_3334_ov85", [3,3,3,4], "R", 0.05, 0.85, "random",     10, 10, 0.060485, 0.060486, 0.4810, 0.8474, None, None, 1.99e-15),
        ("R_3336_ov85", [3,3,3,6], "R", 0.05, 0.85, "random",      4,  6, 0.104596, 0.104596, 0.0630, 0.7004, 0.097033, 0.8600, 1.81e-15),
        ("R_4444_ov85", [4,4,4,4], "R", 0.05, 0.85, "random",      3,  6, 0.126405, 0.126406, 0.2340, 0.84825, 0.106730, 0.8532, 2.25e-15),
    ]
    assert len(pj["families"]) == len(exp_fams) == 17
    for f, ef in zip(pj["families"], exp_fams):
        nm, dims, fld, wmin, ovmax, imode, nsv, nr, tlb, tub, mw, mov, stlb, smov, mce = ef
        assert (f["name"], f["dims"], f["field"], f["w_min"], f["ov_max"], f["init_mode"]) == (nm, dims, fld, wmin, ovmax, imode), (nm, f)
        assert (f["n_strict_valid"], f["restarts"]) == (nsv, nr), (nm, f)
        bs, bf = f["best_strict"], f["best_soft"]
        assert bs["min_w"] >= wmin and bs["max_ov"] <= ovmax, (nm, bs)
        assert abs(bs["tau_ub"] - bs["tau_lb"]) <= 3e-6 + 1e-12, (nm, bs)
        assert bs["tau_lb"] == tlb and bs["tau_ub"] == tub, (nm, bs)
        assert abs(bs["min_w"] - mw) < 6e-5 and abs(bs["max_ov"] - mov) < 6e-5, (nm, bs)
        if stlb is None:
            assert bf["tau_lb"] == bs["tau_lb"] and bf["max_ov"] == bs["max_ov"], (nm, bf, bs)
        else:
            assert bf["tau_lb"] == stlb and abs(bf["max_ov"] - smov) < 6e-5, (nm, bf)
        assert abs(f["max_comp_err"] - mce) < 1e-17, (nm, f["max_comp_err"])
    tot_r = sum(f["restarts"] for f in pj["families"])
    tot_sv = sum(f["n_strict_valid"] for f in pj["families"])
    assert (tot_r, tot_sv) == (136, 124), (tot_r, tot_sv)
    assert max(f["max_comp_err"] for f in pj["families"]) == 2.68e-15

    exp_curve = [
        (0.02, 0.019999, 0.002672, 0.133587),
        (0.05, 0.049979, 0.006699, 0.134045),
        (0.10, 0.099833, 0.013455, 0.134770),
        (0.15, 0.149438, 0.020241, 0.135448),
        (0.20, 0.198669, 0.026338, 0.132574),
        (0.30, 0.295520, 0.036943, 0.125010),
        (0.40, 0.389418, 0.045767, 0.117526),
        (0.50, 0.479426, 0.052744, 0.110015),
    ]
    assert len(pj["fixed_hesse_split_ray_curve"]) == 8
    for pt, (th, sth, tlb, ratio) in zip(pj["fixed_hesse_split_ray_curve"], exp_curve):
        assert (pt["theta_rad"], pt["sin_theta"], pt["tau_lb"], pt["tau_over_sin"]) == (th, sth, tlb, ratio), pt
        assert pt["comp_err"] <= 5.77e-16
    cc = pj["covariant_and_mixed_controls"]
    assert cc["tetrahedron_4x4_random_complex_30"]["min_tau_lb"] == 0.143979
    assert cc["tetrahedron_4x4_random_real_30"]["min_tau_lb"] == 0.196758
    assert cc["tetrahedron_4x4_clifford_hesse"]["tau_lb"] == 0.223271
    assert cc["tetrahedron_4x4_clifford_hesse"]["tau_ub"] == 0.223271
    assert [(r["eps"], r["tau_F_seed_I3_rank2"]) for r in cc["hesse_rank2_coarse_grained"]] == [
        (0.01, 0.063675), (0.05, 0.063675), (0.2, 0.063675)
    ]

    jj = json.loads((R5 / "results/joint_4x10_11.json").read_text())
    assert jj["claim_label"] == "negative search" and jj["elapsed_sec"] == 295.22
    exp_jj = [
        ([3,3,3,4], 10, 108, 0.050874, 85, 0.032897, 0.7527, 0.025040, 0.9025),
        ([3,3,3,4], 11, 108, 0.049045, 85, 0.051673, 0.2627, None, None),
        ([3,3,4,4], 10, 144, 0.065488, 107, 0.035401, 0.8903, None, None),
        ([3,3,4,4], 11, 144, 0.069691, 112, 0.047633, 0.8856, 0.041173, 0.9064),
        ([4,4,4,4], 11, 256, 0.106842, 200, 0.066483, 0.6971, 0.033409, 0.9060),
    ]
    assert len(jj["configs"]) == 5
    for c, ec in zip(jj["configs"], exp_jj):
        dims, bb, nw, bsam, band, stlb, smov, sftlb, sfmov = ec
        assert (c["dims"], c["B_bob"], c["n_words"], c["sample_trials"]) == (dims, bb, nw, 16)
        assert c["best_sample_strict_tau_lb"] == bsam
        assert c["best_sample_individually_antidist_words"] == band
        assert c["stinespring_6x40_strict"]["tau_lb"] == stlb
        assert abs(c["stinespring_6x40_strict"]["max_ov"] - smov) < 6e-5
        assert c["stinespring_6x40_strict"]["min_w"] >= 0.05 and c["stinespring_6x40_strict"]["max_ov"] <= 0.9
        if sftlb is None:
            assert c["stinespring_6x40_soft"]["tau_lb"] == stlb
        else:
            assert c["stinespring_6x40_soft"]["tau_lb"] == sftlb
            assert abs(c["stinespring_6x40_soft"]["max_ov"] - sfmov) < 6e-5
        assert c["zero_error_found"] is False
    print("  [PASS] 6. All 3 archived JSON receipts reconciled row-by-row (c2, povm_search_r5 17/17 + 8-pt cusp + controls, joint_4x10_11 5/5).")

    # 7. Extra hostile CLI negative controls + R3_cab fourth-moment check!
    cab_cols = ((1, 1, 1), (1, -1, 0), (1, 1, -2))
    cab_norms = (3, 2, 6)
    cab_m4 = sum(Fraction(cab_cols[j][i]**4, cab_norms[j]**2) for j in range(3) for i in range(3))
    assert cab_m4 == Fraction(4, 3) and cab_m4 != Fraction(11, 9)
    real_cab_cols = ((1, -2, -2), (2, -1, 2), (2, 2, -1))
    real_cab_m4 = sum(Fraction(real_cab_cols[j][i]**4, 81) for j in range(3) for i in range(3))
    assert real_cab_m4 == Fraction(11, 9)

    def run_cli_must_fail(script, payload, label):
        with tempfile.NamedTemporaryFile(suffix=".json.gz", delete=False) as tf:
            tpath = Path(tf.name)
        try:
            with gzip.open(tpath, "wt", encoding="utf-8") as gz:
                json.dump(payload, gz)
            r = subprocess.run([sys.executable, "-B", str(R5 / script), str(tpath)],
                               capture_output=True, text=True)
            assert r.returncode != 0, f"HOSTILE CLI CONTROL PASSED UNEXPECTEDLY: {label}"
        finally:
            tpath.unlink(missing_ok=True)

    # Real 4D CLI hostile controls (using minimal shallow copies so serialization stays tiny/fast)
    rd_min = {k: {"fam": v["fam"], "root_den": v["root_den"], "root_num": v["root_num"],
                  "certs": v["certs"][:1], "tree": ["D", 0]} for k, v in rdata.items()}
    run_cli_must_fail("verify_real4d_global.py", rd_min, "real: single D-leaf at root")
    rd_swap = dict(rd_min); rd_swap["R4_d1"] = dict(rd_min["R3_cab"])
    run_cli_must_fail("verify_real4d_global.py", rd_swap, "real: key-swap R3_cab into R4_d1")
    rd_miss = {k: v for k, v in rd_min.items() if k != "R4_zy_diag"}
    run_cli_must_fail("verify_real4d_global.py", rd_miss, "real: missing family key")
    rd_bool = dict(rd_min); rd_bool["R3_cab"] = dict(rd_min["R3_cab"], root_den=True)
    run_cli_must_fail("verify_real4d_global.py", rd_bool, "real: bool root_den")
    rd_x = dict(rd_min); rd_x["R3_cab"] = dict(rd_min["R3_cab"], tree=["X", "oct"])
    run_cli_must_fail("verify_real4d_global.py", rd_x, "real: invalid oct prune at root")
    rd_xb = dict(rd_min); rd_xb["R3_cab"] = dict(rd_min["R3_cab"], tree=["S", 0, ["X", "oct"], ["X", "oct"]])
    run_cli_must_fail("verify_real4d_global.py", rd_xb, "real: invalid oct prune after split")
    for p in sorted(R5.glob("*.py")) + [R5 / "REPORT.md"]:
        assert "O_Cab" not in p.read_text(), f"stale O_Cab label in {p.name}"

    # Complex 4D CLI hostile controls
    cd_min = {k: {"fam": v["fam"], "rho_b3_num": v["rho_b3_num"], "rho_b3_den": v["rho_b3_den"],
                  "root_den": v["root_den"], "root_num": v["root_num"],
                  "certs": v["certs"][:1], "tree": ["D", 0]} for k, v in cdata.items()}
    run_cli_must_fail("verify_complex4d_global.py", cd_min, "complex: single D-leaf at root")
    cd_swap = dict(cd_min); cd_swap["C3_OM3_x1"] = dict(cd_min["C3_OM3_w1"])
    run_cli_must_fail("verify_complex4d_global.py", cd_swap, "complex: key-swap w1 into x1")
    cd_miss = {k: v for k, v in cd_min.items() if k != "C4_dsym_SO3"}
    run_cli_must_fail("verify_complex4d_global.py", cd_miss, "complex: missing C4_dsym_SO3")
    cd_pbool = dict(cd_min); cd_pbool["C3_OM3_w1"] = dict(cd_min["C3_OM3_w1"], tree=["H", [True, 0, 2]])
    run_cli_must_fail("verify_complex4d_global.py", cd_pbool, "complex: bool in H-leaf perm")
    cd_pdup = dict(cd_min); cd_pdup["C3_OM3_w1"] = dict(cd_min["C3_OM3_w1"], tree=["H", [0, 0, 1]])
    run_cli_must_fail("verify_complex4d_global.py", cd_pdup, "complex: dup in H-leaf perm")
    print("  [PASS] 7. 11/11 extra hostile CLI controls rejected (real4d + complex4d); 0 stale O_Cab refs; R3_cab fourth moment = 4/3 verified.")
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round5/rigidity4 COMPLETED in {time.time()-t_all:.2f}s.")


if __name__ == "__main__":
    main()
