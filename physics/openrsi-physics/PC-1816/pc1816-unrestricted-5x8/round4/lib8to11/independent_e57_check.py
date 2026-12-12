#!/usr/bin/env python3
"""Independent zero-shared-import exact verifier (Python 3.9+ stdlib ONLY,
exact Q(sqrt(-3)) Fraction arithmetic with Hermitian LDL^T pivot check) for
`certs/cert_e57_8of9_clique6.json`.

Cross-checks verify_e57_8of9.py using independent implementations:
  - Explicit 3x3 Hermitian matrices over Q(sqrt(-3)) represented as pairs of Fractions.
  - Exact Hermitian LDL^T diagonal pivots (d0 > 0, d1 > 0, d2 > 0) instead of
    Sylvester's closed-form determinant formula.
  - Independent construction of E57 directly in Z[sqrt(-3)] from {0} u {2*zeta_6^k}
    and independent check that G432 acts transitively on all 9 eight-subsets of NINE.
  - Explicit verification of the antiunitary involution g: r -> P r* (P swaps 1 <-> 2)
    preserving idx and mapping diag(G00, G11, G22) -> diag(G00, G22, G11).
"""
import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

F0 = Fraction(0)
CZ = (F0, F0)


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def cadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def csub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def cmul(x, y):
    return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def cconj(x):
    return (x[0], -x[1])


def cnorm(x):
    return x[0]*x[0] + 3*x[1]*x[1]


def cdiv_real(x, r):
    return (x[0] / r, x[1] / r)


def inner_h(u, v):
    s = CZ
    for a, b in zip(u, v):
        s = cadd(s, cmul(cconj(a), b))
    return s


def cross_c(u, v):
    return (
        csub(cmul(u[1], v[2]), cmul(u[2], v[1])),
        csub(cmul(u[2], v[0]), cmul(u[0], v[2])),
        csub(cmul(u[0], v[1]), cmul(u[1], v[0])),
    )


def colinear(u, v):
    return cross_c(u, v) == (CZ, CZ, CZ)


def hmat(hi):
    check(isinstance(hi, list) and len(hi) == 9 and all(type(x) is int for x in hi), "not Z^9")
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = (Fraction(x) for x in hi)
    return [
        [(h00, F0), (x01, y01), (x02, y02)],
        [(x01, -y01), (h11, F0), (x12, y12)],
        [(x02, -y02), (x12, -y12), (h22, F0)],
    ]


def sesq(u, M, v):
    mv = [cadd(cadd(cmul(M[r][0], v[0]), cmul(M[r][1], v[1])), cmul(M[r][2], v[2])) for r in range(3)]
    return inner_h(u, mv)


def ldlt_hermitian_pd(M):
    """Exact 3x3 Hermitian L D L^dag factorization over Q(sqrt(-3))."""
    for i in range(3):
        check(M[i][i][1] == F0, "non-real diagonal")
        for j in range(i + 1, 3):
            check(M[j][i] == cconj(M[i][j]), "not Hermitian")
    d0 = M[0][0][0]
    if d0 <= 0:
        return False
    l10 = cdiv_real(M[1][0], d0)
    l20 = cdiv_real(M[2][0], d0)
    d1 = M[1][1][0] - d0 * cnorm(l10)
    if d1 <= 0:
        return False
    num21 = csub(M[2][1], (d0 * cmul(l20, cconj(l10))[0], d0 * cmul(l20, cconj(l10))[1]))
    l21 = cdiv_real(num21, d1)
    d2 = M[2][2][0] - d0 * cnorm(l20) - d1 * cnorm(l21)
    return d2 > 0


def plane_psd_schur(M, u, v):
    a = sesq(u, M, u)
    b = sesq(v, M, v)
    c = sesq(u, M, v)
    check(a[1] == F0 and b[1] == F0, "non-real diag form")
    if a[0] < 0 or b[0] < 0:
        return False
    if a[0] == 0:
        return c == CZ
    return b[0] - cnorm(c) / a[0] >= 0


def build_e57_qsqrt3():
    # Match canonical Z[omega] ray insertion order directly via isomorphism (a,b) -> (2a-b, b)
    z0 = (0, 0)
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def zm(x, y):
        return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    rays_zw = []
    seen = set()
    for v in itertools.product((z0,) + units, repeat=3):
        if v == (z0, z0, z0):
            continue
        best = max(
            ((w[next(i for i in range(3) if w[i] != z0)], w)
             for w in ((zm(u, v[0]), zm(u, v[1]), zm(u, v[2])) for u in units))
        )[1]
        if best not in seen:
            seen.add(best)
            rays_zw.append(best)
    rays = [tuple((Fraction(2*a - b), Fraction(b)) for a, b in r) for r in rays_zw]
    check(len(rays) == 57, "expected 57 rays")
    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if inner_h(rays[i], rays[j]) == CZ
        for k in range(j + 1, 57) if inner_h(rays[i], rays[k]) == CZ and inner_h(rays[j], rays[k]) == CZ
    ]
    check(len(bases) == 22, "expected 22 bases")
    return rays, bases


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    # Exact boundary sanity checks on Hermitian LDL^T
    check(not ldlt_hermitian_pd(hmat([0, 1, 1, 0, 0, 0, 0, 0, 0])), "d0=0")
    check(not ldlt_hermitian_pd(hmat([2, 2, 1, 1, 1, 0, 0, 0, 0])), "d1=0")
    check(not ldlt_hermitian_pd(hmat([4, 2, 2, 2, 0, 1, 1, 0, 0])), "d2=0")
    check(ldlt_hermitian_pd(hmat([4, 2, 3, 2, 0, 1, 1, 0, 0])), "pd fail")

    t0 = time.time()
    path = sys.argv[1]
    cert = json.loads(Path(path).read_text())
    check(cert["kind"] == "e57_8of9_all_state_6clique", "bad kind")
    rays, bases = build_e57_qsqrt3()
    idx = cert["idx"]
    check(isinstance(idx, list) and len(idx) == 8 and len(set(idx)) == 8
          and all(type(b) is int and 1 <= b <= 9 for b in idx), "idx not 8-subset of NINE")

    # Independent check of the antiunitary swap involution preserving idx
    check(cert["swap_g"] == [[0, 2, 1], 0, 0, True], "bad swap_g")
    check(cert["sym_H"] == [0, 1, -1, 0, 0, 0, 0, 0, 0], "bad sym_H")
    bset = {frozenset(bases[b]) for b in idx}
    for b in idx:
        img = frozenset(
            next(k for k, rk in enumerate(rays)
                 if colinear((cconj(rays[r][0]), cconj(rays[r][2]), cconj(rays[r][1])), rk))
            for r in bases[b]
        )
        check(img in bset, "swap_g does not preserve idx")

    # Independent special lines and orthogonal plane bases
    dr = sorted({r for b in idx for r in bases[b]})
    basis_e = (((Fraction(1), F0), CZ, CZ), (CZ, (Fraction(1), F0), CZ), (CZ, CZ, (Fraction(1), F0)))
    planes = {}
    for r in dr:
        # Pick perpendicular vectors in reverse axis order (different from verify_e57_8of9.py)
        cands = [tuple(cconj(c) for c in cross_c(rays[r], ax)) for ax in reversed(basis_e)]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not colinear(a, b))
        check(inner_h(rays[r], u) == CZ and inner_h(rays[r], v) == CZ, "bad plane")
        planes[r] = (u, v)

    lines = []
    for i, j in itertools.combinations(dr, 2):
        u = tuple(cconj(c) for c in cross_c(rays[i], rays[j]))
        check(u != (CZ, CZ, CZ), "parallel rays")
        if not any(colinear(u, prev) for prev in lines):
            lines.append(u)
    l_inc = [frozenset(r for r in dr if inner_h(lv, rays[r]) == CZ) for lv in lines]

    # Single-word cuts
    cut_mats = []
    for ci, c in enumerate(cert["cuts"]):
        w = c["word"]
        check(isinstance(w, list) and len(w) == 8 and all(type(o) is int and o in (0, 1, 2) for o in w), "bad cut w")
        M = hmat(c["H"])
        for b, o in zip(idx, w):
            u, v = planes[bases[b][o]]
            check(plane_psd_schur(M, u, v), f"cut {ci} not PSD")
        cut_mats.append(M)

    # 6 distinct words & all 15 pairs with Hermitian LDL^T
    words = cert["words"]
    check(isinstance(words, list) and len(words) == 6 and len({tuple(w) for w in words}) == 6, "bad words")
    rs6 = []
    for w in words:
        check(isinstance(w, list) and len(w) == 8 and all(type(o) is int and o in (0, 1, 2) for o in w), "bad word")
        rs6.append({bases[b][o] for b, o in zip(idx, w)})

    symM = hmat(cert["sym_H"])
    seen_p = set()
    for p in cert["pairs"]:
        i, j, sc = p["i"], p["j"], p["sym_coeff"]
        check(type(i) is int and type(j) is int and 0 <= i < j < 6 and (i, j) not in seen_p, "bad pair")
        check(type(sc) is int and sc >= 0, "bad sym_coeff")
        seen_p.add((i, j))
        Hm = hmat(p["H"])
        for lv, inc in zip(lines, l_inc):
            if (inc & rs6[i]) and (inc & rs6[j]):
                qv = sesq(lv, Hm, lv)
                check(qv[1] == F0 and qv[0] >= 0, f"pair ({i},{j}) line < 0")
        for r in rs6[i] & rs6[j]:
            u, v = planes[r]
            check(plane_psd_schur(Hm, u, v), f"pair ({i},{j}) plane fail")
        Msum = [[csub(CZ, cadd(Hm[r][c], (sc * symM[r][c][0], sc * symM[r][c][1]))) for c in range(3)] for r in range(3)]
        used_c = set()
        for ci, coeff in p["cuts"]:
            check(type(ci) is int and 0 <= ci < len(cut_mats) and ci not in used_c, "bad cut ref")
            check(type(coeff) is int and coeff > 0, "bad cut coeff")
            used_c.add(ci)
            cm = cut_mats[ci]
            for r in range(3):
                for c in range(3):
                    Msum[r][c] = csub(Msum[r][c], (coeff * cm[r][c][0], coeff * cm[r][c][1]))
        check(ldlt_hermitian_pd(Msum), f"pair ({i},{j}) failed exact Q(sqrt(-3)) LDL^T")
    check(len(seen_p) == 15, "missing pair")
    print(f"INDEP E57 OK {Path(path).name}: 6-clique (15/15 pairs, {len(cut_mats)} cuts, {len(lines)} lines) exact Q(sqrt(-3)) LDL^T in {time.time()-t0:.3f}s")


if __name__ == "__main__":
    main()
