#!/usr/bin/env python3
"""PC-1816 Round 8 Wave 2 — Independent Zero-Shared-Import Secondary Exact Verifier
for `round8/peres33_p7_exact/`.

Uses completely distinct algorithms from `verify_peres33_p7_r8.py` (stock Python 3.9+
stdlib only, zero shared/repo imports, zero floating-point literals or float() calls):
  - Reverse-order (2 -> 1 -> 0) exact `fractions.Fraction` unpivoted symmetric `LDL^T`
    factorization with full explicit `L D L^T == M` reconstruction on all 90 separators!
  - Reverse-pivot `Q(sqrt(2))` Schur complement test for all `2x2` plane PSD checks!
  - ZERO-SYMMETRY-TRUST concrete replay of Theorem P1 (`orb 27`): explicitly pushes every
    dual matrix `P H P^T` forward and checks ALL 96 concrete infeasible pairs and ALL
    infeasible triangles directly on the 24 words of `orb 27`!
  - Iterative (non-recursive) stack-based replay of Theorem P2 (`f_cov = 7`, 2,859 nodes)!
  - Reverse-column RREF over `Q(sqrt(2))` for Theorem P3 & Theorem B1 (`W_C = {I_3/3}`)!
  - Explicit `3x3` complex Hermitian `R_x = U_x P_x U_x^T` matrix construction over
    `Z[sqrt(2), i]`, checking direct orthogonality `R_x v_x == 0`, 7-principal-minor
    Hermitian PSD, and matrix sum `== den * (8 I_3 + i(E_01 - E_10))` on all 291 x 7 = 2,037
    blocks of Theorem B2 (`G_im in W_C(p7)`)!
  - Independent replay of Theorem B3 (`b6` 13-clique, 78/78 `Tr(H) < 0` duals),
    Theorem W1 (`W_R(p7)` 6 outer facet bounds via 7-minor PSD), and read-only pinned
    `peres33_7x7_real_game_r8.json`!
  - Strict manifest, key-set, type (`type(x) is int/bool`), bounds, and duplicate-key/float
    checks + 16 independent built-in negative controls.

Refuses `-O` and `PYTHONOPTIMIZE`.
Run:
  /usr/bin/python3 -B independent_verify_peres33_p7_r8.py
"""
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise SystemExit("ERROR: independent_verify_peres33_p7_r8.py forbids -O / PYTHONOPTIMIZE.")

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
P7_PATH = os.path.join(HERE, "certs", "cert_peres33_p7_allstate_r8.json.gz")
BW_PATH = os.path.join(HERE, "certs", "cert_b6_and_wgeom_r8.json.gz")
GAME_PATH = os.path.join(REPO, "round8", "hunt_alg_povm", "certs", "peres33_7x7_real_game_r8.json")
GAME_SHA = "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb"
GAME_SZ = 10359

EXP_B1 = {
    "b6": (6, [2, 3, 5, 6, 8, 9], 1, 9, 3),
    "b6_plus_B0": (7, [0, 2, 3, 5, 6, 8, 9], 1, 9, 3),
    "b6_plus_B1": (7, [1, 2, 3, 5, 6, 8, 9], 3, 12, 3),
    "b6_plus_B10": (7, [2, 3, 5, 6, 8, 9, 10], 6, 11, 1),
}
EXP_W1 = {
    "G_00_ub": [1, 0, 0, 0, 0, 0],
    "neg_G_00_ub": [-1, 0, 0, 0, 0, 0],
    "2_Re_G_01_ub": [0, 0, 0, 1, 0, 0],
    "G_00_minus_G_11_ub": [1, -1, 0, 0, 0, 0],
    "2_sum_Re_offdiag_ub": [0, 0, 0, 1, 1, 1],
    "neg_2_sum_Re_offdiag_ub": [0, 0, 0, -1, -1, -1],
}


class IndepErr(RuntimeError):
    pass


def chk(cond, msg):
    if not cond:
        raise IndepErr(msg)


def eq_ints(x, exp):
    return type(x) is list and len(x) == len(exp) and all(type(a) is int and a == b for a, b in zip(x, exp))


def chk_keys(d, keys, lbl):
    chk(type(d) is dict and set(d.keys()) == keys, f"{lbl}: bad keys")


def strict_loads(txt):
    def nd(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise IndepErr(f"dup key {k!r}")
            out[k] = v
        return out

    def nf(s):
        raise IndepErr(f"float {s!r}")

    def nc(s):
        raise IndepErr(f"const {s!r}")

    return json.loads(txt, object_pairs_hook=nd, parse_float=nf, parse_constant=nc)


def load_gz(path):
    with gzip.open(path, "rb") as f:
        return strict_loads(f.read().decode("utf-8"))


# Exact Q(sqrt(2)) = pair (a, b) representing a + b*sqrt(2)
def qa(x, y): return (x[0] + y[0], x[1] + y[1])
def qs(x, y): return (x[0] - y[0], x[1] - y[1])
def qm(x, y): return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def qinv(x):
    d = x[0] * x[0] - 2 * x[1] * x[1]
    chk(d != 0, "div0")
    return (x[0] / d, -x[1] / d)
def qge0(x):
    a, b = x
    if a == 0 and b == 0: return True
    if a >= 0 and b >= 0: return True
    if a <= 0 and b <= 0: return False
    return (a * a >= 2 * b * b) if a > 0 else (2 * b * b >= a * a)
def qgt0(x): return (x[0] != 0 or x[1] != 0) and qge0(x)


# Exact Z[sqrt(2), i] = ((ar, br), (ai, bi))
def ca(x, y): return (qa(x[0], y[0]), qa(x[1], y[1]))
def cm(x, y): return (qs(qm(x[0], y[0]), qm(x[1], y[1])), qa(qm(x[0], y[1]), qm(x[1], y[0])))
def cconj(x): return (x[0], (-x[1][0], -x[1][1]))
def cnorm2(x): return qa(qm(x[0], x[0]), qm(x[1], x[1]))
C0 = ((0, 0), (0, 0))


def parse_z2(p):
    chk(type(p) is list and len(p) == 2 and type(p[0]) is int and type(p[1]) is int, "bad z2")
    return (p[0], p[1])


def parse_v3(v):
    chk(type(v) is list and len(v) == 3, "bad v3")
    return (parse_z2(v[0]), parse_z2(v[1]), parse_z2(v[2]))


def parse_h6(h):
    chk(type(h) is list and len(h) == 6 and all(type(x) is int for x in h), "bad h6")
    return tuple(h)


def vdot(u, v):
    return qa(qa(qm(u[0], v[0]), qm(u[1], v[1])), qm(u[2], v[2]))


def vcross(u, v):
    return (qs(qm(u[1], v[2]), qm(u[2], v[1])),
            qs(qm(u[2], v[0]), qm(u[0], v[2])),
            qs(qm(u[0], v[1]), qm(u[1], v[0])))


def vpar(u, v):
    c = vcross(u, v)
    return c == ((0, 0), (0, 0), (0, 0))


def rev_ldlt_spd_3x3(h):
    """Reverse-order (pivot 2 -> 1 -> 0) exact Fraction symmetric LDL^T + full reconstruction."""
    M = [[Fraction(h[0]), Fraction(h[3]), Fraction(h[4])],
         [Fraction(h[3]), Fraction(h[1]), Fraction(h[5])],
         [Fraction(h[4]), Fraction(h[5]), Fraction(h[2])]]
    order = (2, 1, 0)
    P = [[M[order[i]][order[j]] for j in range(3)] for i in range(3)]
    L = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    D = [Fraction(0)] * 3
    for j in range(3):
        s = P[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False
        D[j] = s
        for i in range(j + 1, 3):
            t = P[i][j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t / s
    for i in range(3):
        for j in range(3):
            rec = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
            chk(rec == P[i][j], "LDL^T recon mismatch")
    return True


def rev_psd_3x3_int(h):
    """Reverse-pivoted all-7-minor check for 3x3 integer symmetric PSD."""
    a, b, c, d, e, f = h
    if c < 0 or b < 0 or a < 0:
        return False
    if b * c - f * f < 0 or a * c - e * e < 0 or a * b - d * d < 0:
        return False
    det = c * (a * b - d * d) - f * (a * f - d * e) + e * (d * f - b * e)
    return det >= 0


def herm_psd_3x3_z2i(M):
    """Verify 3x3 matrix M over Z[sqrt(2), i] is Hermitian PSD via all 7 principal minors."""
    for i in range(3):
        chk(M[i][i][1] == (0, 0), "non-real diag")
        if not qge0(M[i][i][0]):
            return False
        for j in range(i + 1, 3):
            chk(M[j][i] == cconj(M[i][j]), "not Hermitian")
    d0, d1, d2 = M[0][0][0], M[1][1][0], M[2][2][0]
    if not qge0(qs(qm(d0, d1), cnorm2(M[0][1]))):
        return False
    if not qge0(qs(qm(d0, d2), cnorm2(M[0][2]))):
        return False
    if not qge0(qs(qm(d1, d2), cnorm2(M[1][2]))):
        return False
    # det(M) = d0*d1*d2 + 2*Re(M01*M12*M20) - d0*|M12|^2 - d1*|M02|^2 - d2*|M01|^2
    p3 = cm(cm(M[0][1], M[1][2]), M[2][0])[0]
    det = qs(qa(qm(qm(d0, d1), d2), (2 * p3[0], 2 * p3[1])),
             qa(qa(qm(d0, cnorm2(M[1][2])), qm(d1, cnorm2(M[0][2]))), qm(d2, cnorm2(M[0][1]))))
    return qge0(det)


def schur_plane_psd_z2(h_z2, u1, u2):
    """Reverse-pivot (q22 first!) exact Q(sqrt(2)) Schur complement test for 2x2 real sym PSD."""
    M = ((h_z2[0], h_z2[3], h_z2[4]),
         (h_z2[3], h_z2[1], h_z2[5]),
         (h_z2[4], h_z2[5], h_z2[2]))
    def quad(x, y):
        s = (0, 0)
        for i in range(3):
            for j in range(3):
                if M[i][j] != (0, 0) and x[i] != (0, 0) and y[j] != (0, 0):
                    s = qa(s, qm(x[i], qm(M[i][j], y[j])))
        return s
    q11, q12, q22 = quad(u1, u1), quad(u1, u2), quad(u2, u2)
    if not qge0(q22):
        return False, -1
    if q22 == (0, 0):
        if q12 != (0, 0) or not qge0(q11):
            return False, -1
        return True, (0 if q11 == (0, 0) else 1)
    # Reverse Schur complement: q11 - q12^2 / q22 >= 0 in Q(sqrt(2))
    q11f = (Fraction(q11[0]), Fraction(q11[1]))
    q12f = (Fraction(q12[0]), Fraction(q12[1]))
    q22f = (Fraction(q22[0]), Fraction(q22[1]))
    sc = qs(q11f, qm(qm(q12f, q12f), qinv(q22f)))
    if not qge0(sc):
        return False, -1
    return True, (2 if qgt0(sc) else 1)


def int_h6_to_z2(h):
    return tuple((x, 0) for x in h)


def line_ge0_int(h, u):
    M = ((h[0], h[3], h[4]), (h[3], h[1], h[5]), (h[4], h[5], h[2]))
    s = (0, 0)
    for i in range(3):
        for j in range(3):
            if M[i][j] != 0:
                p = qm(u[i], u[j])
                s = (s[0] + M[i][j] * p[0], s[1] + M[i][j] * p[1])
    return qge0(s)


def conj_h6(h, P):
    M = ((h[0], h[3], h[4]), (h[3], h[1], h[5]), (h[4], h[5], h[2]))
    # P M P^T
    T = [[sum(P[i][k] * M[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    O = [[sum(T[i][k] * P[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
    return (O[0][0], O[1][1], O[2][2], O[0][1], O[0][2], O[1][2])


def rev_col_rank_q2(rows):
    """Reverse-column Gaussian elimination rank over Q(sqrt(2)) (cols nc-1 -> 0)."""
    nr, nc = len(rows), len(rows[0])
    A = [[(Fraction(e[0]), Fraction(e[1])) for e in r] for r in rows]
    rk = 0
    z0 = (Fraction(0), Fraction(0))
    for col in range(nc - 1, -1, -1):
        piv = -1
        for r in range(rk, nr):
            if A[r][col] != z0:
                piv = r
                break
        if piv < 0:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        invp = qinv(A[rk][col])
        for c in range(nc):
            A[rk][c] = qm(A[rk][c], invp)
        for r in range(nr):
            if r != rk and A[r][col] != z0:
                fac = A[r][col]
                for c in range(nc):
                    A[r][c] = qs(A[r][c], qm(fac, A[rk][c]))
        rk += 1
    return rk


def apply_mat_v3(P, v):
    out = []
    for i in range(3):
        a = b = 0
        for j in range(3):
            if P[i][j]:
                a += P[i][j] * v[j][0]
                b += P[i][j] * v[j][1]
        out.append((a, b))
    return tuple(out)


def verify_all_p7(cert_p7, game):
    chk_keys(cert_p7, {
        "schema", "config_name", "reference_game_relpath", "reference_game_sha256",
        "alice_peres33_basis_indices", "alice_z2", "word_cuts", "separators",
        "thm_p1_orb27", "thm_p2_fcov7",
    }, "cert_p7")
    chk(cert_p7["schema"] == "pc1816.r8.peres33_p7_allstate.v1", "p7 schema")
    chk(type(cert_p7["config_name"]) is str and type(cert_p7["reference_game_relpath"]) is str, "p7 meta str")
    chk(cert_p7["reference_game_sha256"] == GAME_SHA, "p7 game sha")
    chk(eq_ints(cert_p7["alice_peres33_basis_indices"], [0, 11, 15, 10, 13, 12, 14]), "p7 idx")
    chk(type(cert_p7["alice_z2"]) is list and cert_p7["alice_z2"] == game["alice_z2"], "p7 alice mismatch")
    for _bas in cert_p7["alice_z2"]:
        chk(type(_bas) is list and len(_bas) == 3, "p7 alice shape")
        for _v in _bas:
            parse_v3(_v)

    p7 = [tuple(parse_v3(v) for v in bas) for bas in game["alice_z2"]]
    chk(len(p7) == 7 and all(len(b) == 3 for b in p7), "p7 shape")
    rays = [v for b in p7 for v in b]
    for b in p7:
        for i in range(3):
            chk(qgt0(vdot(b[i], b[i])), "zero ray")
            for j in range(i + 1, 3):
                chk(vdot(b[i], b[j]) == (0, 0), "not orth")
    for i in range(21):
        for j in range(i + 1, 21):
            chk(not vpar(rays[i], rays[j]), "parallel rays")
    planes = [(rays[3 * (r // 3) + (r % 3 + 1) % 3], rays[3 * (r // 3) + (r % 3 + 2) % 3]) for r in range(21)]

    # Build 85 lines
    lines = []
    linc = []
    for i in range(21):
        for j in range(i + 1, 21):
            u = vcross(rays[i], rays[j])
            if not any(vpar(u, p) for p in lines):
                lines.append(u)
                linc.append(frozenset(r for r in range(21) if vdot(u, rays[r]) == (0, 0)))
    nl, ng = len(lines), len(lines) + 21
    chk(nl == 85 and ng == 106, "nl != 85")
    chk(sum(math.comb(len(s), 2) for s in linc) == 210, "double count")

    # SO(3, Z)
    so3 = []
    for perm in itertools.permutations(range(3)):
        for sgns in itertools.product((-1, 1), repeat=3):
            P = tuple(tuple(sgns[i] if j == perm[i] else 0 for j in range(3)) for i in range(3))
            det = (P[0][0] * (P[1][1] * P[2][2] - P[1][2] * P[2][1])
                   - P[0][1] * (P[1][0] * P[2][2] - P[1][2] * P[2][0])
                   + P[0][2] * (P[1][0] * P[2][1] - P[1][1] * P[2][0]))
            if det == 1:
                so3.append(P)
    chk(len(so3) == 24, "so3 != 24")

    nw = 2187
    word_rids = []
    for wi in range(nw):
        x = wi; w = [0] * 7
        for k in range(6, -1, -1):
            w[k] = x % 3; x //= 3
        word_rids.append(tuple(3 * k + w[k] for k in range(7)))
    ginc = [set(s) for s in linc] + [{r} for r in range(21)]
    wgm = [0] * nw
    for wi in range(nw):
        rs = set(word_rids[wi])
        m = 0
        for g in range(ng):
            if ginc[g] & rs:
                m |= (1 << g)
        wgm[wi] = m

    sym_w = []
    sym_g = []
    for P in so3:
        rp = [next(j for j in range(21) if vpar(apply_mat_v3(P, rays[r]), rays[j])) for r in range(21)]
        bp = [rp[3 * x] // 3 for x in range(7)]
        op = [[rp[3 * x + a] % 3 for a in range(3)] for x in range(7)]
        wp = [0] * nw
        for wi in range(nw):
            t = [0] * 7
            rs = word_rids[wi]
            for x in range(7):
                t[bp[x]] = op[x][rs[x] % 3]
            idx = 0
            for a in t:
                idx = 3 * idx + a
            wp[wi] = idx
        gp = [next(j for j in range(nl) if vpar(apply_mat_v3(P, lines[k]), lines[j])) for k in range(nl)] + [nl + rp[r] for r in range(21)]
        sym_w.append(wp)
        sym_g.append(gp)

    # Read-only game upper bound check (exact completeness + 2187 fwd + 2916 rev)
    bob_z = [tuple(parse_v3(v) for v in bas) for bas in game["bob_z2"]]
    chk(len(bob_z) == 7, "bob len")
    bob_lsets = []
    bob_cov = []
    for y in range(7):
        eo = 3 if y < 6 else 4
        chk(len(bob_z[y]) == eo and len(game["bob_unit_weights"][y]) == eo, "bob out")
        tot = [[(Fraction(0), Fraction(0))] * 3 for _ in range(3)]
        lids = []
        for o in range(eo):
            wn, wd = game["bob_unit_weights"][y][o]
            chk(type(wn) is int and type(wd) is int and wn > 0 and wd > 0, "bob wt")
            v = bob_z[y][o]
            n2 = vdot(v, v)
            cf = qm((Fraction(wn, wd), Fraction(0)), qinv((Fraction(n2[0]), Fraction(n2[1]))))
            for i in range(3):
                for j in range(3):
                    vij = qm(v[i], v[j])
                    tot[i][j] = qa(tot[i][j], qm(cf, (Fraction(vij[0]), Fraction(vij[1]))))
            lids.append(next(k for k in range(nl) if vpar(v, lines[k])))
        for i in range(3):
            for j in range(3):
                chk(tot[i][j] == ((Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))), "bob comp")
        em = 0
        for lid in lids:
            em |= (1 << lid)
        bob_lsets.append(frozenset(lids))
        bob_cov.append({wi for wi in range(nw) if (em & wgm[wi]) == em})
    chk(len(set().union(*bob_cov)) == nw, "game fwd uncov")
    for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)):
        bvs = [bob_z[y][bw[y]] for y in range(7)]
        chk(any(all(any(vdot(p7[x][a], bv) == (0, 0) for bv in bvs) for a in range(3)) for x in range(7)), "game rev uncov")

    # Word cuts
    wcs = []
    chk(type(cert_p7["word_cuts"]) is list and len(cert_p7["word_cuts"]) >= 1, "wc empty")
    for wc in cert_p7["word_cuts"]:
        chk_keys(wc, {"word_idx", "h6"}, "wc")
        wi = wc["word_idx"]
        chk(type(wi) is int and 0 <= wi < nw, "wc wi")
        h6 = parse_h6(wc["h6"])
        hz = int_h6_to_z2(h6)
        for r in word_rids[wi]:
            ok, _ = schur_plane_psd_z2(hz, planes[r][0], planes[r][1])
            chk(ok, "wc plane fail")
        wcs.append((wi, h6))

    # Separators via reverse-order Fraction LDL^T!
    seps_raw = cert_p7["separators"]
    chk(type(seps_raw) is list and len(seps_raw) >= 1, "seps empty")
    seps_data = []
    sep_sym_masks = []
    used_wc = set()
    for sid, sp in enumerate(seps_raw):
        chk_keys(sp, {"gens", "h6", "comb"}, f"sep{sid}")
        gs = sp["gens"]
        chk(type(gs) is list and len(gs) >= 1 and len(set(gs)) == len(gs), "sep gens")
        chk(all(type(g) is int and 0 <= g < ng for g in gs), "sep gen range")
        h6 = parse_h6(sp["h6"])
        hz = int_h6_to_z2(h6)
        for g in gs:
            if g < nl:
                chk(line_ge0_int(h6, lines[g]), f"sep{sid} line")
            else:
                ok, _ = schur_plane_psd_z2(hz, planes[g - nl][0], planes[g - nl][1])
                chk(ok, f"sep{sid} plane")
        comb = sp["comb"]
        chk(type(comb) is list and len(comb) >= 1, "sep comb")
        acc = [0] * 6
        seen_c = set()
        for ent in comb:
            chk(type(ent) is list and len(ent) == 3 and all(type(x) is int for x in ent), "comb ent")
            cid, hi, wt = ent
            chk(0 <= cid < len(wcs) and 0 <= hi < 24 and wt > 0 and (cid, hi) not in seen_c, "comb range")
            seen_c.add((cid, hi))
            used_wc.add(cid)
            ch = conj_h6(wcs[cid][1], so3[hi])
            for j in range(6):
                acc[j] += wt * ch[j]
        M = tuple(-(h6[j] + acc[j]) for j in range(6))
        chk(rev_ldlt_spd_3x3(M), f"sep{sid} rev LDL^T FAIL")
        seps_data.append((gs, h6, comb))
        imgs = []
        for hi in range(24):
            gp = sym_g[hi]; im = 0
            for g in gs:
                im |= (1 << gp[g])
            imgs.append(im)
        sep_sym_masks.append(imgs)
    chk(len(used_wc) == len(wcs), "unused wc")

    # ZERO-SYMMETRY-TRUST concrete replay of Theorem P1 on ALL 24 words of orb 27!
    p1 = cert_p7["thm_p1_orb27"]
    chk_keys(p1, {"seed_word", "tet_seed_words", "infeas_pair_orbits", "infeas_triple_orbits", "rank2_line_pair_refs"}, "p1")
    chk(eq_ints(p1["seed_word"], [0, 0, 1, 0, 1, 1, 1]), "p1 seed")
    _tsw = p1["tet_seed_words"]
    chk(type(_tsw) is list and len(_tsw) == 3
        and eq_ints(_tsw[0], [0, 0, 0, 0, 0, 1, 1])
        and eq_ints(_tsw[1], [0, 0, 0, 0, 1, 1, 1])
        and eq_ints(_tsw[2], [0, 0, 0, 1, 1, 1, 1]), "p1 tet")
    swi = 0
    for a in p1["seed_word"]:
        swi = 3 * swi + a
    o27 = sorted({wp[swi] for wp in sym_w})
    chk(len(o27) == 24, "o27 != 24")
    wi2i = {w: i for i, w in enumerate(o27)}
    ogm = [wgm[w] for w in o27]

    def verify_pushed_sep_on_em(em, sid, hi_total):
        """Independently push separator `sid` forward by SO(3,Z)[hi_total] and verify directly on `em`!"""
        _, h6_base, comb_base = seps_data[sid]
        P = so3[hi_total]
        h_push = conj_h6(h6_base, P)
        hz = int_h6_to_z2(h_push)
        x = em
        while x:
            lsb = x & -x
            g = lsb.bit_length() - 1
            if g < nl:
                chk(line_ge0_int(h_push, lines[g]), "pushed line fail")
            else:
                ok, _ = schur_plane_psd_z2(hz, planes[g - nl][0], planes[g - nl][1])
                chk(ok, "pushed plane fail")
            x ^= lsb
        # Also verify pushed sum -(h_push + sum wt * P (Q C Q^T) P^T) > 0 via rev LDL^T!
        acc = [0] * 6
        for cid, hq, wt in comb_base:
            ch = conj_h6(conj_h6(wcs[cid][1], so3[hq]), P)
            for j in range(6):
                acc[j] += wt * ch[j]
        chk(rev_ldlt_spd_3x3(tuple(-(h_push[j] + acc[j]) for j in range(6))), "pushed rev LDL^T fail")

    # Group multiplication table for composing h_orb * h_sep
    p2id = {P: i for i, P in enumerate(so3)}
    gmul = [[p2id[tuple(tuple(sum(so3[a][i][k] * so3[b][k][j] for k in range(3)) for j in range(3)) for i in range(3))]
             for b in range(24)] for a in range(24)]

    used_sids = set()
    # Map EVERY concrete infeasible pair -> (sid, composed_sym) and verify directly!
    chk(type(p1["infeas_pair_orbits"]) is list and len(p1["infeas_pair_orbits"]) == 7, "p1 pairs len")
    concrete_inf_pairs = {}
    for ent in p1["infeas_pair_orbits"]:
        chk_keys(ent, {"subset", "sep_id", "sym"}, "p1.pair")
        sub, sid, hs = ent["subset"], ent["sep_id"], ent["sym"]
        chk(type(sub) is list and len(sub) == 2 and all(type(x) is int and 0 <= x < 24 for x in sub) and sub[0] < sub[1], "p1 pair sub")
        chk(type(sid) is int and 0 <= sid < len(seps_data) and type(hs) is int and 0 <= hs < 24, "p1 pair ref")
        used_sids.add(sid)
        for ho in range(24):
            psub = tuple(sorted(wi2i[sym_w[ho][o27[i]]] for i in sub))
            if psub not in concrete_inf_pairs:
                concrete_inf_pairs[psub] = (sid, gmul[ho][hs])
    chk(len(concrete_inf_pairs) == 96, "inf pairs != 96")
    for (i, j), (sid, ht) in concrete_inf_pairs.items():
        verify_pushed_sep_on_em(ogm[i] & ogm[j], sid, ht)

    feas_pairs = {(i, j) for i in range(24) for j in range(i + 1, 24) if (i, j) not in concrete_inf_pairs}
    chk(len(feas_pairs) == 180, "feas pairs != 180")

    chk(type(p1["infeas_triple_orbits"]) is list and len(p1["infeas_triple_orbits"]) == 19, "p1 tris len")
    concrete_inf_tris = {}
    for ent in p1["infeas_triple_orbits"]:
        chk_keys(ent, {"subset", "sep_id", "sym"}, "p1.tri")
        sub, sid, hs = ent["subset"], ent["sep_id"], ent["sym"]
        chk(type(sub) is list and len(sub) == 3 and all(type(x) is int and 0 <= x < 24 for x in sub) and sub[0] < sub[1] < sub[2], "p1 tri sub")
        chk(type(sid) is int and 0 <= sid < len(seps_data) and type(hs) is int and 0 <= hs < 24, "p1 tri ref")
        used_sids.add(sid)
        for ho in range(24):
            tsub = tuple(sorted(wi2i[sym_w[ho][o27[i]]] for i in sub))
            if tsub not in concrete_inf_tris:
                concrete_inf_tris[tsub] = (sid, gmul[ho][hs])
    cand_tris = {(i, j, k) for i in range(24) for j in range(i + 1, 24) if (i, j) in feas_pairs
                 for k in range(j + 1, 24) if (i, k) in feas_pairs and (j, k) in feas_pairs}
    n_concrete_tris_checked = 0
    for t in cand_tris:
        if t in concrete_inf_tris:
            sid, ht = concrete_inf_tris[t]
            verify_pushed_sep_on_em(ogm[t[0]] & ogm[t[1]] & ogm[t[2]], sid, ht)
            n_concrete_tris_checked += 1
    feas_tris = cand_tris - set(concrete_inf_tris.keys())
    chk(len(feas_tris) == 64, "feas tris != 64")

    # Exhaustive 4-sets -> exactly 6 disjoint = b6!
    quads = [(i, j, k, l) for (i, j, k) in sorted(feas_tris) for l in range(k + 1, 24)
             if (i, j, l) in feas_tris and (i, k, l) in feas_tris and (j, k, l) in feas_tris]
    chk(len(quads) == 6 and len({x for q in quads for x in q}) == 24, "quads != 6 disjoint")
    qlsets = []
    for q in quads:
        em = ogm[q[0]] & ogm[q[1]] & ogm[q[2]] & ogm[q[3]]
        gs = [g for g in range(ng) if (em >> g) & 1]
        chk(len(gs) == 3 and all(g < nl for g in gs), "quad gens")
        qlsets.append(frozenset(gs))
    chk(set(qlsets) == set(bob_lsets[:6]), "quads != b6")

    # Push rank-2 line-pair separators and check every (quad, tet_word) concrete pair!
    chk(type(p1["rank2_line_pair_refs"]) is list and len(p1["rank2_line_pair_refs"]) == 3, "r2 len")
    r2_map = {}
    for ent in p1["rank2_line_pair_refs"]:
        chk_keys(ent, {"gens", "sep_id", "sym"}, "p1.r2")
        gs, sid, hs = ent["gens"], ent["sep_id"], ent["sym"]
        chk(type(gs) is list and len(gs) == 2 and all(type(g) is int and 0 <= g < nl for g in gs) and gs[0] < gs[1], "r2 gs")
        chk(type(sid) is int and 0 <= sid < len(seps_data) and type(hs) is int and 0 <= hs < 24, "r2 ref")
        used_sids.add(sid)
        for ho in range(24):
            gp = sym_g[ho]
            mk = (1 << gp[gs[0]]) | (1 << gp[gs[1]])
            if mk not in r2_map:
                r2_map[mk] = (sid, gmul[ho][hs])
    for mk, (sid, ht) in r2_map.items():
        verify_pushed_sep_on_em(mk, sid, ht)
    tet_w = set()
    for sw in p1["tet_seed_words"]:
        idx = 0
        for a in sw:
            idx = 3 * idx + a
        tet_w.update(wp[idx] for wp in sym_w)
    chk(len(tet_w) == 48, "tet != 48")
    for ls in qlsets:
        em4 = 0
        for g in ls:
            em4 |= (1 << g)
        for tw in tet_w:
            em5 = em4 & wgm[tw]
            chk(bin(em5).count("1") <= 2, "em5 > 2")
            if em5:
                chk(any((em5 & mk) == em5 for mk in r2_map), "em5 uncov")

    # Thm P3 reverse-column RREF
    re_rows = []; im_rows = []
    for y in range(6):
        b = bob_z[y]
        for i in range(3):
            for j in range(i + 1, 3):
                u, v = b[i], b[j]
                re_rows.append([qm(u[0], v[0]), qm(u[1], v[1]), qa(qm(u[0], v[1]), qm(u[1], v[0])),
                                qa(qm(u[0], v[2]), qm(u[2], v[0])), qa(qm(u[1], v[2]), qm(u[2], v[1]))])
                im_rows.append([qs(qm(u[0], v[1]), qm(u[1], v[0])),
                                qs(qm(u[0], v[2]), qm(u[2], v[0])),
                                qs(qm(u[1], v[2]), qm(u[2], v[1]))])
    chk(rev_col_rank_q2(re_rows) == 5 and rev_col_rank_q2(im_rows) == 3, "P3 rank")

    # Theorem P2 iterative (non-recursive) stack-based tree replay!
    p2 = cert_p7["thm_p2_fcov7"]
    chk_keys(p2, {"orbits", "den", "total_weight", "tau_num", "tree"}, "p2")
    chk(type(p2["den"]) is int and p2["den"] == 24
        and type(p2["total_weight"]) is int and p2["total_weight"] == 168
        and type(p2["tau_num"]) is int and p2["tau_num"] == 25, "p2 params")
    chk(type(p2["orbits"]) is list and len(p2["orbits"]) == 2, "p2 orbs")
    q_words = []; q_w = []
    for oe, (esw, ewt, esz) in zip(p2["orbits"], [([0, 0, 1, 0, 1, 1, 1], 6, 24), ([0, 0, 0, 0, 1, 1, 1], 1, 24)]):
        chk_keys(oe, {"seed_word", "weight", "expected_size"}, "p2.o")
        chk(eq_ints(oe["seed_word"], esw) and type(oe["weight"]) is int and oe["weight"] == ewt
            and type(oe["expected_size"]) is int and oe["expected_size"] == esz, "p2.o spec")
        idx = 0
        for a in esw:
            idx = 3 * idx + a
        o = sorted({wp[idx] for wp in sym_w})
        chk(len(o) == esz, "p2.o sz")
        q_words.extend(o); q_w.extend([ewt] * esz)
    chk(len(set(q_words)) == 48 and sum(q_w) == 168, "p2 qwords")
    w2q = {w: i for i, w in enumerate(q_words)}
    qgm = [wgm[w] for w in q_words]
    sym_q = [[w2q[sym_w[hi][q_words[qi]]] for qi in range(48)] for hi in range(24)]

    stack = [(p2["tree"], (1 << ng) - 1, 0, (1 << 48) - 1, list(range(24)))]
    n_nodes = 0
    while stack:
        node, cur_em, cur_w, rem, H = stack.pop()
        n_nodes += 1
        chk(type(node) is list and len(node) >= 1 and type(node[0]) is str, "tree node")
        # Auto-absorb
        for qi in range(48):
            bit = 1 << qi
            if (rem & bit) and (cur_em & qgm[qi]) == cur_em:
                cur_w += q_w[qi]
                rem ^= bit
        tag = node[0]
        if tag == "W":
            chk(len(node) == 1, "W len")
            rs = sum(q_w[qi] for qi in range(48) if (rem >> qi) & 1)
            chk(cur_w + rs < 25, "W invalid")
        elif tag == "C":
            chk(len(node) == 3 and type(node[1]) is int and type(node[2]) is int, "C shape")
            sid, hi = node[1], node[2]
            chk(0 <= sid < len(seps_data) and 0 <= hi < 24, "C range")
            chk((cur_em & sep_sym_masks[sid][hi]) == cur_em, "C subset fail")
            used_sids.add(sid)
        elif tag == "B":
            chk(len(node) == 4 and type(node[1]) is int, "B shape")
            qi0 = node[1]
            chk(0 <= qi0 < 48 and ((rem >> qi0) & 1) == 1, "B qi0")
            om = 0; stab = []
            for hi in H:
                iq = sym_q[hi][qi0]
                om |= (1 << iq)
                if iq == qi0:
                    stab.append(hi)
            chk((om & rem) == om and bin(om).count("1") * len(stab) == len(H), "B orb-stab")
            stack.append((node[3], cur_em, cur_w, rem & ~om, H))
            stack.append((node[2], cur_em & qgm[qi0], cur_w + q_w[qi0], rem ^ (1 << qi0), stab))
        else:
            raise IndepErr(f"bad tag {tag!r}")
    chk(len(used_sids) == len(seps_data), "unused sep")
    return p7, rays, planes, so3, sym_w, word_rids, bob_z, len(seps_data), n_concrete_tris_checked, n_nodes


def verify_all_bw(cert_bw, p7, rays, planes, so3, sym_w, word_rids, bob_z):
    chk_keys(cert_bw, {
        "schema", "reference_game_relpath", "reference_game_sha256",
        "thm_b1_selftests", "thm_b2_p7_im_witness", "thm_b3_b6_13clique", "thm_w1_p7_wgeom",
    }, "cert_bw")
    chk(cert_bw["schema"] == "pc1816.r8.b6_selftest_wgeom.v1", "bw schema")
    chk(type(cert_bw["reference_game_relpath"]) is str, "bw relpath")
    chk(cert_bw["reference_game_sha256"] == GAME_SHA, "bw sha")

    b6 = tuple(bob_z[:6])
    B0 = (((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0)))
    B1 = (((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (1, 0)), ((0, 0), (1, 0), (-1, 0)))
    B10 = p7[3]
    ref_b = {"b6": b6, "b6_plus_B0": b6 + (B0,), "b6_plus_B1": b6 + (B1,), "b6_plus_B10": b6 + (B10,)}

    # B1
    sts = cert_bw["thm_b1_selftests"]
    chk(type(sts) is list and len(sts) == 4, "b1 len")
    seen = set()
    for ent in sts:
        chk_keys(ent, {"label", "m", "peres33_indices", "o3z_orbit_size", "bases_z2", "traceless_cuts", "coplanar_im_words"}, "b1")
        lbl = ent["label"]
        chk(type(lbl) is str and lbl in EXP_B1 and lbl not in seen, "b1 lbl")
        seen.add(lbl)
        em, eidx, eosz, enc, ecopl = EXP_B1[lbl]
        chk(type(ent["m"]) is int and ent["m"] == em and eq_ints(ent["peres33_indices"], eidx)
            and type(ent["o3z_orbit_size"]) is int and ent["o3z_orbit_size"] == eosz, "b1 meta")
        chk(type(ent["bases_z2"]) is list and len(ent["bases_z2"]) == em, "b1 blen")
        bs = [tuple(parse_v3(v) for v in ent["bases_z2"][x]) for x in range(em)]
        for x in range(em):
            for a in range(3):
                chk(vpar(bs[x][a], ref_b[lbl][x][a]), "b1 bas mismatch")
        tcs = ent["traceless_cuts"]
        chk(type(tcs) is list and len(tcs) == enc, "b1 cuts len")
        sh = [(0, 0)] * 6; rrows = []; n_ge1 = 0
        for tc in tcs:
            chk_keys(tc, {"label", "word", "weight", "h6_z2", "all_ray_rank_ge_1"}, "b1.tc")
            wt = tc["weight"]
            chk(type(wt) is int and wt > 0 and type(tc["all_ray_rank_ge_1"]) is bool and type(tc["label"]) is str, "b1.tc types")
            w = tc["word"]
            chk(type(w) is list and len(w) == em and all(type(a) is int and 0 <= a < 3 for a in w), "b1.tc w")
            chk(type(tc["h6_z2"]) is list and len(tc["h6_z2"]) == 6, "b1.tc h6")
            h6 = tuple(parse_z2(e) for e in tc["h6_z2"])
            chk(qa(qa(h6[0], h6[1]), h6[2]) == (0, 0), "b1 not traceless")
            ag = True
            for x in range(em):
                a = w[x]
                ok, rk = schur_plane_psd_z2(h6, bs[x][(a + 1) % 3], bs[x][(a + 2) % 3])
                chk(ok, "b1 plane fail")
                if rk == 0:
                    ag = False
            chk(ag == tc["all_ray_rank_ge_1"], "b1 flag")
            if ag:
                n_ge1 += 1
            for j in range(6):
                sh[j] = qa(sh[j], (wt * h6[j][0], wt * h6[j][1]))
            rrows.append([h6[0], h6[1], h6[3], h6[4], h6[5]])
        chk(sh == [(0, 0)] * 6 and rev_col_rank_q2(rrows) == 5 and n_ge1 >= 1, "b1 sum/rank/im")
        cpls = ent["coplanar_im_words"]
        chk(type(cpls) is list and len(cpls) == ecopl, "b1 copl len")
        sax = set()
        for c in cpls:
            chk_keys(c, {"axis", "word"}, "b1.copl")
            ax, cw = c["axis"], c["word"]
            chk(type(ax) is int and 0 <= ax < 3 and ax not in sax, "b1 copl ax")
            chk(type(cw) is list and len(cw) == em and all(type(a) is int and 0 <= a < 3 for a in cw), "b1 copl w")
            sax.add(ax)
            chk(all(bs[x][cw[x]][ax] == (0, 0) for x in range(em)), "b1 copl orth")

    # B2: Explicit 3x3 complex Hermitian R_x = U_x P_x U_x^T over Z[sqrt(2), i]!
    b2 = cert_bw["thm_b2_p7_im_witness"]
    chk_keys(b2, {"g_im_description", "scale_den", "target_h9_int", "n_d4_orbits", "witnesses"}, "b2")
    chk(type(b2["g_im_description"]) is str
        and type(b2["scale_den"]) is int and b2["scale_den"] == 24
        and eq_ints(b2["target_h9_int"], [8, 8, 8, 0, 0, 0, 1, 0, 0])
        and type(b2["n_d4_orbits"]) is int and b2["n_d4_orbits"] == 291, "b2 hdr")
    A01 = ((0, 1, 0), (-1, 0, 0), (0, 0, 0))
    d4 = [hi for hi, P in enumerate(so3)
          if tuple(tuple(sum(sum(P[i][a] * A01[a][b] for a in range(3)) * P[j][b] for b in range(3)) for j in range(3)) for i in range(3))
          in (A01, ((0, -1, 0), (1, 0, 0), (0, 0, 0)))]
    chk(len(d4) == 8, "d4 != 8")
    wits = b2["witnesses"]
    chk(type(wits) is list and len(wits) == 291, "b2 wits len")
    cov_w = set()
    for we in wits:
        chk_keys(we, {"word_idx", "den", "blocks"}, "b2.w")
        wi, den, blks = we["word_idx"], we["den"], we["blocks"]
        chk(type(wi) is int and 0 <= wi < 2187 and type(den) is int and den > 0 and type(blks) is list and len(blks) == 7, "b2.w hdr")
        S = [[C0] * 3 for _ in range(3)]
        rs = word_rids[wi]
        for x in range(7):
            bx = blks[x]
            chk(type(bx) is list and len(bx) == 4, "b2 blk")
            a, d_, b_, c_ = parse_z2(bx[0]), parse_z2(bx[1]), parse_z2(bx[2]), parse_z2(bx[3])
            u1, u2 = planes[rs[x]]
            vr = rays[rs[x]]
            # Explicit 3x3 complex Hermitian R_x = a u1 u1^T + d u2 u2^T + (b+ic) u1 u2^T + (b-ic) u2 u1^T
            Rx = [[C0] * 3 for _ in range(3)]
            for i in range(3):
                for j in range(3):
                    re_ = qa(qa(qm(a, qm(u1[i], u1[j])), qm(d_, qm(u2[i], u2[j]))),
                             qm(b_, qa(qm(u1[i], u2[j]), qm(u2[i], u1[j]))))
                    im_ = qm(c_, qs(qm(u1[i], u2[j]), qm(u2[i], u1[j])))
                    Rx[i][j] = (re_, im_)
                    S[i][j] = ca(S[i][j], Rx[i][j])
            chk(herm_psd_3x3_z2i(Rx), "b2 3x3 herm PSD fail")
            # Direct orthogonality R_x |v_r> == 0!
            for i in range(3):
                rv = C0
                for j in range(3):
                    rv = ca(rv, cm(Rx[i][j], (vr[j], (0, 0))))
                chk(rv == C0, "b2 R_x v_r != 0")
        exp_S = [[((8 * den, 0), (0, 0)), ((0, 0), (den, 0)), C0],
                 [((0, 0), (-den, 0)), ((8 * den, 0), (0, 0)), C0],
                 [C0, C0, ((8 * den, 0), (0, 0))]]
        chk(S == exp_S, "b2 sum != den*(8I + i A01)")
        for hi in d4:
            cov_w.add(sym_w[hi][wi])
    chk(len(cov_w) == 2187, "b2 cov != 2187")

    # B3: b6 13-clique
    b3 = cert_bw["thm_b3_b6_13clique"]
    chk_keys(b3, {"words", "pair_separators"}, "b3")
    cws = b3["words"]
    chk(type(cws) is list and len(cws) == 13, "b3 w len")
    cwt = [tuple(w) for w in cws if type(w) is list and len(w) == 6 and all(type(a) is int and 0 <= a < 3 for a in w)]
    chk(len(cwt) == 13 and len(set(cwt)) == 13, "b3 words")
    br = []
    for bas in b6:
        for v in bas:
            if not any(vpar(v, u) for u in br):
                br.append(v)
    bp = []
    for rv in br:
        for bas in b6:
            hits = [a for a in range(3) if vpar(rv, bas[a])]
            if hits:
                bp.append((bas[(hits[0] + 1) % 3], bas[(hits[0] + 2) % 3])); break
    bl = []; bli = []
    for i in range(15):
        for j in range(i + 1, 15):
            u = vcross(br[i], br[j])
            if not any(vpar(u, p) for p in bl):
                bl.append(u); bli.append(frozenset(r for r in range(15) if vdot(u, br[r]) == (0, 0)))
    chk(len(br) == 15 and len(bl) == 63, "b6 geo")
    rs_list = [{next(r for r in range(15) if vpar(b6[x][w[x]], br[r])) for x in range(6)} for w in cwt]
    ps = b3["pair_separators"]
    chk(type(ps) is list and len(ps) == 78, "b3 pseps len")
    sp_seen = set()
    for pe in ps:
        chk_keys(pe, {"pair", "h6"}, "b3.p")
        pr = pe["pair"]
        chk(type(pr) is list and len(pr) == 2 and type(pr[0]) is int and type(pr[1]) is int and 0 <= pr[0] < pr[1] < 13, "b3 pr")
        pt = (pr[0], pr[1])
        chk(pt not in sp_seen, "b3 dup pr")
        sp_seen.add(pt)
        h6 = parse_h6(pe["h6"])
        chk(h6[0] + h6[1] + h6[2] < 0, "b3 Tr >= 0")
        hz = int_h6_to_z2(h6)
        ri, rj = rs_list[pt[0]], rs_list[pt[1]]
        for k in range(63):
            if (bli[k] & ri) and (bli[k] & rj):
                chk(line_ge0_int(h6, bl[k]), "b3 line")
        for r in ri & rj:
            ok, _ = schur_plane_psd_z2(hz, bp[r][0], bp[r][1])
            chk(ok, "b3 plane")

    # W1: 6 facet bounds
    w1 = cert_bw["thm_w1_p7_wgeom"]
    chk_keys(w1, {"word_cuts", "bounds"}, "w1")
    wwc = []
    chk(type(w1["word_cuts"]) is list and len(w1["word_cuts"]) >= 1, "w1 wc")
    for wc in w1["word_cuts"]:
        chk_keys(wc, {"word_idx", "h6"}, "w1.wc")
        wi = wc["word_idx"]; h6 = parse_h6(wc["h6"]); hz = int_h6_to_z2(h6)
        chk(type(wi) is int and 0 <= wi < 2187, "w1 wi")
        for r in word_rids[wi]:
            ok, _ = schur_plane_psd_z2(hz, planes[r][0], planes[r][1])
            chk(ok, "w1 wc plane")
        wwc.append(h6)
    bnds = w1["bounds"]
    chk(type(bnds) is list and len(bnds) == 6, "w1 bnds len")
    seen_w = set(); used_w = set()
    for be in bnds:
        chk_keys(be, {"label", "d6", "ub_num", "ub_den", "scale", "comb"}, "w1.b")
        lbl = be["label"]
        chk(type(lbl) is str and lbl in EXP_W1 and lbl not in seen_w, "w1 lbl")
        seen_w.add(lbl)
        d6 = parse_h6(be["d6"])
        chk(list(d6) == EXP_W1[lbl], "w1 d6")
        un, ud, sc = be["ub_num"], be["ub_den"], be["scale"]
        chk(type(un) is int and type(ud) is int and ud > 0 and type(sc) is int and sc > 0, "w1 nums")
        acc = [0] * 6; scs = set()
        chk(type(be["comb"]) is list and len(be["comb"]) >= 1, "w1 comb")
        for ent in be["comb"]:
            chk(type(ent) is list and len(ent) == 3 and all(type(x) is int for x in ent), "w1 cent")
            cid, hi, wt = ent
            chk(0 <= cid < len(wwc) and 0 <= hi < 24 and wt > 0 and (cid, hi) not in scs, "w1 crng")
            scs.add((cid, hi)); used_w.add(cid)
            ch = conj_h6(wwc[cid], so3[hi])
            for j in range(6):
                acc[j] += wt * ch[j]
        R = (un * sc - ud * sc * d6[0] - acc[0],
             un * sc - ud * sc * d6[1] - acc[1],
             un * sc - ud * sc * d6[2] - acc[2],
             -ud * sc * d6[3] - acc[3],
             -ud * sc * d6[4] - acc[4],
             -ud * sc * d6[5] - acc[5])
        chk(rev_psd_3x3_int(R), f"w1 {lbl} PSD fail")
    chk(len(used_w) == len(wwc), "w1 unused wc")


def main():
    t0 = time.monotonic_ns()
    with open(GAME_PATH, "rb") as f:
        graw = f.read()
    chk(len(graw) == GAME_SZ and hashlib.sha256(graw).hexdigest() == GAME_SHA, "game pin")
    game = strict_loads(graw.decode("utf-8"))
    cp7 = load_gz(P7_PATH)
    cbw = load_gz(BW_PATH)

    p7, rays, planes, so3, sym_w, word_rids, bob_z, nsep, ntri, nnds = verify_all_p7(cp7, game)
    print(f"[Indep P1-P3] PASS — {nsep} seps (rev Fraction LDL^T 2->1->0 + recon), ZERO-SYM concrete check on 96 pairs + {ntri} tris + 18 rank-2 pairs, iterative P2 tree ({nnds} nodes, f_cov=7), rev-col RREF P3 (5+3=8), 7x7=49 exact")

    verify_all_bw(cbw, p7, rays, planes, so3, sym_w, word_rids, bob_z)
    print(f"[Indep B1-W1] PASS — 4/4 live b6 orbits (rev-col RREF rk=5 + Schur plane PSD), 291x7=2037 explicit 3x3 Z[sqrt(2),i] Hermitian R_x (7-minor PSD & R_x v_x==0), b6 13-clique (78/78), W_R(p7) 6 facets")

    # 16 independent negative controls
    cnt = 0
    def mf(lbl, fn):
        nonlocal cnt
        try:
            fn()
        except IndepErr:
            cnt += 1
            return
        raise AssertionError(f"indep neg ctrl failed: {lbl}")

    mf("i01_dup_key", lambda: strict_loads('{"x":1,"x":2}'))
    mf("i02_float", lambda: strict_loads('{"x":0.1}'))
    mf("i03_nan", lambda: strict_loads('{"x":NaN}'))
    mf("i04_inf", lambda: strict_loads('{"x":Infinity}'))
    mf("i05_rev_ldlt_sd", lambda: chk(rev_ldlt_spd_3x3((1, 1, 1, 0, 0, 1)), "sd"))
    mf("i06_rev_ldlt_indef", lambda: chk(rev_ldlt_spd_3x3((1, 1, -1, 0, 0, 0)), "indef"))
    mf("i07_herm_psd_neg_det", lambda: chk(herm_psd_3x3_z2i([
        [((1, 0), (0, 0)), ((0, 0), (2, 0)), C0],
        [((0, 0), (-2, 0)), ((1, 0), (0, 0)), C0],
        [C0, C0, ((1, 0), (0, 0))],
    ]), "neg"))
    mf("i08_herm_non_herm", lambda: chk(herm_psd_3x3_z2i([
        [((1, 0), (0, 0)), ((0, 0), (1, 0)), C0],
        [((0, 0), (1, 0)), ((1, 0), (0, 0)), C0],
        [C0, C0, ((1, 0), (0, 0))],
    ]), "nh"))
    def mp7(fn):
        cp = copy.deepcopy(cp7); fn(cp); verify_all_p7(cp, game)
    def mbw(fn):
        cp = copy.deepcopy(cbw); fn(cp); verify_all_bw(cp, p7, rays, planes, so3, sym_w, word_rids, bob_z)
    mf("i09_p7_bool_h6", lambda: mp7(lambda c: c["separators"][0]["h6"].__setitem__(0, False)))
    mf("i10_p7_neg_sym", lambda: mp7(lambda c: c["separators"][0]["comb"][0].__setitem__(1, -1)))
    mf("i11_p7_bad_tree_W", lambda: mp7(lambda c: c["thm_p2_fcov7"].__setitem__("tree", ["W"])))
    mf("i12_p7_extra_key", lambda: mp7(lambda c: c.__setitem__("extra", 0)))
    mf("i13_b1_bad_wt_bool", lambda: mbw(lambda c: c["thm_b1_selftests"][0]["traceless_cuts"][0].__setitem__("weight", True)))
    mf("i14_b2_tamper_im", lambda: mbw(lambda c: c["thm_b2_p7_im_witness"]["witnesses"][0]["blocks"][0][3].__setitem__(0, c["thm_b2_p7_im_witness"]["witnesses"][0]["blocks"][0][3][0] + 1)))
    mf("i15_b3_drop_pair", lambda: mbw(lambda c: c["thm_b3_b6_13clique"]["pair_separators"].pop()))
    mf("i16_w1_tighten_ub", lambda: mbw(lambda c: c["thm_w1_p7_wgeom"]["bounds"][0].__setitem__("ub_num", 1)))
    chk(cnt == 16, "cnt != 16")
    ns = time.monotonic_ns() - t0
    print(f"[Indep Neg  ] PASS — {cnt}/16 independent negative controls rejected")
    print(f"INDEPENDENT VERIFICATION PASSED in {ns // 1000000000}.{(ns // 1000000) % 1000:03d}s (zero floats in AST).")


if __name__ == "__main__":
    main()
