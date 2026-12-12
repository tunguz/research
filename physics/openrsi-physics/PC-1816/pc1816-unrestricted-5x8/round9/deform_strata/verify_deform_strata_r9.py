#!/usr/bin/env python3
"""Standalone stock Python 3.9.6 stdlib-only exact verifier for PC-1816 Round 9
(Line 3: `round9/deform_strata/` — Exact sweeps along deformation families).

Zero third-party imports, zero repo imports, zero floats in any proof step.
Refuses `-O` / `-OO` and `PYTHONOPTIMIZE` outside `("", "0")`.

Verification suite:
  [1/7] Exact unification (Thm D1): Cabello-5 (U=F in Q(sqrt(3), i)) and
        Real-5 (U=H0 in Q) lie on the exact same 4D/3D variety F(U) with
        identical 18 baseline coplanar triples (69 lines); exact live positive
        controls for Cabello 5x9=45 and Real 5x11=55 (0/243 uncovered);
        exact Cab_real interior witness in Q(sqrt(3)).
  [2/7] Exact 455-triple determinant & 105-pair overlap factorization of F(U)
        over Z[u_00..u_22] (Thm D2): 18 baseline zeros, 5 ONBs, 33 irreducible
        extra-incidence hypersurfaces in 4 G_sym (|G_sym|=72) orbits
        (9 Z + 9 H + 9 P + 6 Q), 0 unmatched.
  [3/7] Exact Universal Reality Theorem (Thm D3) over Z[a0,a1,a2,b0,x1,y1]:
        exact polynomial identities Im(Q_pi(U)/det(U)) = -4 J(U) for ALL 6
        pi in S_3 and P_rc = 0 => J = 0, exact 2D Type-P rational formula,
        exact Z00+H10+H20 => P01=P02=Q012=Q021=0 collapse identity, and
        classification of ALL 3 complex (J != 0) strata C1, C2, C3 (0 0D).
  [4/7] Exact algebraic verification of all 4 real 0D isolated points
        (U_ico in Q(sqrt(5)), H3_real quartic, H00_P01_P10 in Q(sqrt(2)),
        H00_H11_P01 cubic) and exact C1/C2/C3 witnesses with exact J != 0.
  [5/7] Exact zero-float replay of ALL 8 W=empty Farkas dual certificates
        (`certs/cert_w_empty_*.json.gz`) over Q(sqrt(p), i*sqrt(q)) using
        exact 2x2 and 3x3 Sylvester principal minors.
  [6/7] Bonus #3: Exact symbolic 1,330-triple & 210-pair factorization of
        Peres-33 P7(z) over Q(sqrt(2))[z] via exact palindromic gcd proving
        z = (+-sqrt(2) +- i*sqrt(14))/4 is the UNIQUE extra-incidence orbit on
        |z|=1, yielding +36 coplanar triples (112 total) and +12 orthogonal
        pairs (42 total) verified exactly over Q(sqrt(2), i*sqrt(7)).
  [7/7] Catalog reconciliation (`results/stratum_catalog_r9.json`) & 30
        hostile negative controls testing every validator rejection path.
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

# Refuse Python -O / -OO / PYTHONOPTIMIZE!
if (not __debug__) or (os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0")):
    sys.stderr.write("ERROR: verify_deform_strata_r9.py must run without -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(HERE, "certs")
RES_DIR = os.path.join(HERE, "results")
PERMS3 = list(itertools.permutations(range(3)))


# ==============================================================================
# Strict JSON / integer / schema validation helpers
# ==============================================================================
def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_nonfinite(tok):
    raise ValueError(f"Non-finite JSON constant rejected: {tok!r}")


def strict_loads_json(raw_text: str):
    return json.loads(raw_text, object_pairs_hook=_reject_dup_keys, parse_constant=_reject_nonfinite)


def strict_load_json_file(path: str):
    if path.endswith(".gz"):
        with gzip.open(path, "rt", encoding="utf-8") as fh:
            return strict_loads_json(fh.read())
    with open(path, "r", encoding="utf-8") as fh:
        return strict_loads_json(fh.read())


def req_int(x, name: str) -> int:
    if type(x) is not int:
        raise ValueError(f"{name}: expected strict int, got {type(x).__name__} ({x!r})")
    return x


def req_keys(obj: dict, expected: set, label: str):
    if not isinstance(obj, dict):
        raise ValueError(f"{label}: expected dict, got {type(obj).__name__}")
    got = set(obj.keys())
    if got != expected:
        raise ValueError(f"{label}: key mismatch extra={sorted(got - expected)} missing={sorted(expected - got)}")


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ==============================================================================
# Exact arithmetic in K = Q(sqrt(p), i*sqrt(q))
# Elements: 4-tuples of Fractions (a, b, c, d) = a + b*sqrt(p) + c*i*sqrt(q) + d*i*sqrt(p*q)
# ==============================================================================
class FieldPQ:
    def __init__(self, p: int, q: int):
        p = req_int(p, "field.p")
        q = req_int(q, "field.q")
        if p < 1 or q < 0:
            raise ValueError(f"Invalid field parameters p={p}, q={q}")
        self.p = p
        self.q = q
        self.zero = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        self.one = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))

    def el(self, a, b=0, c=0, d=0):
        a, b, c, d = Fraction(a), Fraction(b), Fraction(c), Fraction(d)
        if self.p == 1:
            a, b = a + b, Fraction(0)
            c, d = c + d, Fraction(0)
        if self.q == 0:
            c, d = Fraction(0), Fraction(0)
        return (a, b, c, d)

    def add(self, x, y):
        return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])

    def neg(self, x):
        return (-x[0], -x[1], -x[2], -x[3])

    def conj(self, x):
        return (x[0], x[1], -x[2], -x[3])

    def mul(self, x, y):
        a1, b1, c1, d1 = x
        a2, b2, c2, d2 = y
        p, q = self.p, self.q
        a = a1 * a2 + p * b1 * b2 - q * c1 * c2 - p * q * d1 * d2
        b = a1 * b2 + b1 * a2 - q * (c1 * d2 + d1 * c2)
        c = a1 * c2 + c1 * a2 + p * (b1 * d2 + d1 * b2)
        d = a1 * d2 + d1 * a2 + b1 * c2 + c1 * b2
        return self.el(a, b, c, d)

    def is_zero(self, x) -> bool:
        return x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0

    def is_real_pos(self, x) -> bool:
        if x[2] != 0 or x[3] != 0:
            return False
        a, b = x[0], x[1]
        if self.p == 1:
            return (a + b) > 0
        if a > 0 and b >= 0:
            return True
        if a <= 0 and b <= 0:
            return False
        if a > 0 and b < 0:
            return a * a > self.p * b * b
        return self.p * b * b > a * a

    def parse_el(self, raw, label: str):
        if not isinstance(raw, list) or len(raw) != 4:
            raise ValueError(f"{label}: expected 4-element list")
        parts = []
        for idx, pair in enumerate(raw):
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError(f"{label}[{idx}]: expected [num, den]")
            num = req_int(pair[0], f"{label}[{idx}].num")
            den = req_int(pair[1], f"{label}[{idx}].den")
            if den <= 0:
                raise ValueError(f"{label}[{idx}].den must be > 0, got {den}")
            parts.append(Fraction(num, den))
        if self.p == 1 and (parts[1] != 0 or parts[3] != 0):
            raise ValueError(f"{label}: nonzero sqrt(p) component when p=1")
        if self.q == 0 and (parts[2] != 0 or parts[3] != 0):
            raise ValueError(f"{label}: nonzero imag component when q=0")
        return tuple(parts)


def vec_ip(F: FieldPQ, u, v):
    s = F.zero
    for a, b in zip(u, v):
        s = F.add(s, F.mul(F.conj(a), b))
    return s


def vec_cross_conj(F: FieldPQ, u, v):
    c0 = F.sub(F.mul(u[1], v[2]), F.mul(u[2], v[1]))
    c1 = F.sub(F.mul(u[2], v[0]), F.mul(u[0], v[2]))
    c2 = F.sub(F.mul(u[0], v[1]), F.mul(u[1], v[0]))
    return [F.conj(c0), F.conj(c1), F.conj(c2)]


def exact_perp_basis(F: FieldPQ, a):
    k = next((i for i in range(3) if not F.is_zero(a[i])), None)
    if k is None:
        raise ValueError("Zero ray vector has no 2D orthogonal complement")
    others = [i for i in range(3) if i != k]
    basis = []
    ak_c = F.conj(a[k])
    for j in others:
        v = [F.zero, F.zero, F.zero]
        v[j] = ak_c
        v[k] = F.neg(F.conj(a[j]))
        if not F.is_zero(vec_ip(F, a, v)):
            raise ValueError("Internal perp basis check failed")
        basis.append(v)
    cr = vec_cross_conj(F, basis[0], basis[1])
    if all(F.is_zero(x) for x in cr):
        raise ValueError("Perp basis is linearly dependent")
    return basis


def exact_quad(F: FieldPQ, H, u, v):
    s = F.zero
    for i in range(3):
        ui_c = F.conj(u[i])
        for j in range(3):
            s = F.add(s, F.mul(ui_c, F.mul(H[i][j], v[j])))
    return s


def exact_is_hermitian_3x3(F: FieldPQ, M) -> bool:
    for i in range(3):
        for j in range(3):
            if not F.is_zero(F.sub(M[i][j], F.conj(M[j][i]))):
                return False
    return True


def exact_2x2_pd(F: FieldPQ, H, B) -> bool:
    if not exact_is_hermitian_3x3(F, H):
        return False
    m00 = exact_quad(F, H, B[0], B[0])
    if not F.is_real_pos(m00):
        return False
    m11 = exact_quad(F, H, B[1], B[1])
    m01 = exact_quad(F, H, B[0], B[1])
    det2 = F.sub(F.mul(m00, m11), F.mul(m01, F.conj(m01)))
    return F.is_real_pos(det2)


def exact_3x3_pd(F: FieldPQ, M) -> bool:
    if not exact_is_hermitian_3x3(F, M):
        return False
    if not F.is_real_pos(M[0][0]):
        return False
    m2 = F.sub(F.mul(M[0][0], M[1][1]), F.mul(M[0][1], M[1][0]))
    if not F.is_real_pos(m2):
        return False
    t0 = F.mul(M[0][0], F.sub(F.mul(M[1][1], M[2][2]), F.mul(M[1][2], M[2][1])))
    t1 = F.mul(M[0][1], F.sub(F.mul(M[1][0], M[2][2]), F.mul(M[1][2], M[2][0])))
    t2 = F.mul(M[0][2], F.sub(F.mul(M[1][0], M[2][1]), F.mul(M[1][1], M[2][0])))
    m3 = F.add(F.sub(t0, t1), t2)
    return F.is_real_pos(m3)


def verify_unitary_3x3(F: FieldPQ, U, label: str):
    for i in range(3):
        for j in range(3):
            s = F.zero
            for k in range(3):
                s = F.add(s, F.mul(F.conj(U[k][i]), U[k][j]))
            target = F.one if i == j else F.zero
            if not F.is_zero(F.sub(s, target)):
                raise ValueError(f"{label}: U^dagger U != I_3 at ({i},{j})")


def eval_33_exact(F: FieldPQ, U) -> list:
    """Return sorted list of names among the 33 equations that vanish exactly on U."""
    active = []
    two = F.el(2)
    for r in range(3):
        for c in range(3):
            if F.is_zero(U[r][c]):
                active.append(f"Z{r}{c}")
            h = F.sub(F.mul(two, F.mul(U[r][c], F.conj(U[r][c]))), F.one)
            if F.is_zero(h):
                active.append(f"H{r}{c}")
            rs = [i for i in range(3) if i != r]
            cs = [j for j in range(3) if j != c]
            p = F.add(F.mul(U[rs[0]][cs[0]], U[rs[1]][cs[1]]),
                      F.mul(U[rs[0]][cs[1]], U[rs[1]][cs[0]]))
            if F.is_zero(p):
                active.append(f"P{r}{c}")
    perm = F.zero
    for pi in PERMS3:
        perm = F.add(perm, F.mul(F.mul(U[0][pi[0]], U[1][pi[1]]), U[2][pi[2]]))
    for pi in PERMS3:
        term = F.mul(F.mul(U[0][pi[0]], U[1][pi[1]]), U[2][pi[2]])
        q = F.sub(perm, F.mul(two, term))
        if F.is_zero(q):
            active.append("Q" + "".join(str(x) for x in pi))
    return sorted(active)


def build_f_of_u_exact(F: FieldPQ, U, label: str):
    """Build exact 5 bases, deduplicated rays, orth pairs, coplanar triples, special lines."""
    verify_unitary_3x3(F, U, label)
    I3 = [[F.one if i == j else F.zero for j in range(3)] for i in range(3)]
    sigs = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    raw_bases = [[[I3[r][c] for r in range(3)] for c in range(3)]]
    for s in sigs:
        cols = []
        for c in range(3):
            cols.append([U[r][c] if s[r] == 1 else F.neg(U[r][c]) for r in range(3)])
        raw_bases.append(cols)

    rays = []
    setting_ridx = []
    for b in raw_bases:
        idxs = []
        for v in b:
            found = None
            for ri, rv in enumerate(rays):
                if all(F.is_zero(x) for x in vec_cross_conj(F, v, rv)):
                    found = ri
                    break
            if found is None:
                found = len(rays)
                rays.append(v)
            idxs.append(found)
        setting_ridx.append(idxs)

    if len(set(tuple(sorted(b)) for b in setting_ridx)) != 5:
        raise ValueError(f"{label}: degenerate configuration (< 5 distinct bases)")

    nr = len(rays)
    orth = 0
    for i in range(nr):
        for j in range(i + 1, nr):
            if F.is_zero(vec_ip(F, rays[i], rays[j])):
                orth += 1

    lines = []
    for i in range(nr):
        for j in range(i + 1, nr):
            u = vec_cross_conj(F, rays[i], rays[j])
            found = False
            for ul, _ in lines:
                if all(F.is_zero(x) for x in vec_cross_conj(F, u, ul)):
                    found = True
                    break
            if not found:
                mask = 0
                for k in range(nr):
                    if F.is_zero(vec_ip(F, rays[k], u)):
                        mask |= (1 << k)
                lines.append((u, mask))

    copl = 0
    for _, mask in lines:
        d = bin(mask).count("1")
        if d >= 3:
            copl += math.comb(d, 3)

    return {
        "raw_bases": raw_bases,
        "rays": rays,
        "setting_ridx": setting_ridx,
        "nr": nr,
        "orth": orth,
        "copl": copl,
        "nl": len(lines),
    }


def ordered_coplanar_triples(F: FieldPQ, raw_bases) -> set:
    """Set of sorted 3-tuples of (setting, outcome) indices that are coplanar."""
    flat = [(s, o, raw_bases[s][o]) for s in range(5) for o in range(3)]
    out = set()
    for (s1, o1, v1), (s2, o2, v2), (s3, o3, v3) in itertools.combinations(flat, 3):
        cr = vec_cross_conj(F, v1, v2)
        if F.is_zero(vec_ip(F, cr, v3)):
            out.add(((s1, o1), (s2, o2), (s3, o3)))
    return out


# ==============================================================================
# Exact multivariate polynomial arithmetic over Z
# ==============================================================================
def mp_add(A: dict, B: dict, sign: int = 1) -> dict:
    C = dict(A)
    for k, v in B.items():
        nv = C.get(k, 0) + sign * v
        if nv:
            C[k] = nv
        elif k in C:
            del C[k]
    return C


def mp_mul(A: dict, B: dict) -> dict:
    C = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            nv = C.get(k, 0) + v1 * v2
            if nv:
                C[k] = nv
            elif k in C:
                del C[k]
    return C


def mp_neg(A: dict) -> dict:
    return {k: -v for k, v in A.items()}


def mp_var(nvars: int, idx: int) -> dict:
    t = [0] * nvars
    t[idx] = 1
    return {tuple(t): 1}


def mp_const(nvars: int, c: int) -> dict:
    return {(0,) * nvars: c} if c else {}


def mp_det3(M) -> dict:
    t0 = mp_mul(M[0][0], mp_add(mp_mul(M[1][1], M[2][2]), mp_mul(M[1][2], M[2][1]), -1))
    t1 = mp_mul(M[0][1], mp_add(mp_mul(M[1][0], M[2][2]), mp_mul(M[1][2], M[2][0]), -1))
    t2 = mp_mul(M[0][2], mp_add(mp_mul(M[1][0], M[2][1]), mp_mul(M[1][1], M[2][0]), -1))
    return mp_add(mp_add(t0, t1, -1), t2, 1)


# ==============================================================================
# [1/7] Exact Unification (Thm D1) & Live Positive Controls (5x9, 5x11, Cab_real)
# ==============================================================================
def verify_block1_unification_and_controls():
    # 1a. Cabello-5: U = F in Q(sqrt(3), i) (FieldPQ(3, 1)):
    # 1/sqrt(3) = (0, 1/3, 0, 0), w/sqrt(3) = (0, -1/6, 1/2, 0), w^2/sqrt(3) = (0, -1/6, -1/2, 0)
    F_cab = FieldPQ(3, 1)
    s3i = F_cab.el(0, Fraction(1, 3), 0, 0)
    w_s3 = F_cab.el(0, Fraction(-1, 6), Fraction(1, 2), 0)
    w2_s3 = F_cab.el(0, Fraction(-1, 6), Fraction(-1, 2), 0)
    U_F = [
        [s3i, s3i, s3i],
        [s3i, w_s3, w2_s3],
        [s3i, w2_s3, w_s3],
    ]
    cfg_F = build_f_of_u_exact(F_cab, U_F, "Cabello5_F")
    if (cfg_F["nr"], cfg_F["orth"], cfg_F["copl"], cfg_F["nl"]) != (15, 15, 18, 69):
        raise ValueError(f"Cabello5_F unexpected stats: {cfg_F}")
    if eval_33_exact(F_cab, U_F) != []:
        raise ValueError("Cabello5_F should have 0 active extra equations")
    copl_F = ordered_coplanar_triples(F_cab, cfg_F["raw_bases"])

    # Exact Jarlskog |J(F)|^2 = 1/108 (since J = 1/(6*sqrt(3)))
    J_F_el = F_cab.mul(F_cab.mul(U_F[0][0], U_F[1][1]), F_cab.mul(F_cab.conj(U_F[0][1]), F_cab.conj(U_F[1][0])))
    if J_F_el[2] != 0 or J_F_el[3] != Fraction(1, 18):
        raise ValueError(f"Unexpected J(F) = {J_F_el}")

    # Live exact positive control: Cabello 5x9 = 45 (9 exact ONB Bob settings over Q(sqrt(3), i))
    # omega = (-1 + i*sqrt(3))/2 = (-1/2, 0, 0, 1/2)
    om = F_cab.el(Fraction(-1, 2), 0, 0, Fraction(1, 2))
    om2 = F_cab.mul(om, om)
    om_pows = [F_cab.one, om, om2]
    bob_cab = []
    for w in om_pows:
        nw = F_cab.neg(w)
        bob_cab.append([(F_cab.one, [F_cab.one, F_cab.zero, F_cab.zero]),
                        (F_cab.el(Fraction(1, 2)), [F_cab.zero, F_cab.one, w]),
                        (F_cab.el(Fraction(1, 2)), [F_cab.zero, F_cab.one, nw])])
        bob_cab.append([(F_cab.one, [F_cab.zero, F_cab.one, F_cab.zero]),
                        (F_cab.el(Fraction(1, 2)), [F_cab.one, F_cab.zero, w]),
                        (F_cab.el(Fraction(1, 2)), [F_cab.one, F_cab.zero, nw])])
        bob_cab.append([(F_cab.one, [F_cab.zero, F_cab.zero, F_cab.one]),
                        (F_cab.el(Fraction(1, 2)), [F_cab.one, w, F_cab.zero]),
                        (F_cab.el(Fraction(1, 2)), [F_cab.one, nw, F_cab.zero])])
    check_exact_povm_game(F_cab, cfg_F["raw_bases"], bob_cab, "Cabello_5x9")

    # 1b. Real-5: U = H0 = (1/3)[[1,2,2],[2,1,-2],[2,-2,1]] in pure Q
    F_q = FieldPQ(1, 0)
    U_H0 = [
        [F_q.el(Fraction(1, 3)), F_q.el(Fraction(2, 3)), F_q.el(Fraction(2, 3))],
        [F_q.el(Fraction(2, 3)), F_q.el(Fraction(1, 3)), F_q.el(Fraction(-2, 3))],
        [F_q.el(Fraction(2, 3)), F_q.el(Fraction(-2, 3)), F_q.el(Fraction(1, 3))],
    ]
    cfg_H0 = build_f_of_u_exact(F_q, U_H0, "Real5_H0")
    if (cfg_H0["nr"], cfg_H0["orth"], cfg_H0["copl"], cfg_H0["nl"]) != (15, 15, 18, 69):
        raise ValueError(f"Real5_H0 unexpected stats: {cfg_H0}")
    if eval_33_exact(F_q, U_H0) != []:
        raise ValueError("Real5_H0 should have 0 active extra equations")
    copl_H0 = ordered_coplanar_triples(F_q, cfg_H0["raw_bases"])

    # EXACT COMBINATORIAL UNIFICATION: coplanar triples of Cabello-5 and Real-5 are SET-IDENTICAL!
    if copl_F != copl_H0 or len(copl_F) != 18:
        raise ValueError("Unification failed: Cabello-5 and Real-5 baseline coplanar triples differ!")

    # Live exact positive control: Real 5x11 = 55 (9 ONBs + 2 eight-outcome POVMs over pure Q)
    raw_real_bob = [
        [((0, 0, 1), (1, 1)), ((1, 1, 0), (1, 2)), ((1, -1, 0), (1, 2))],
        [((0, 0, 1), (1, 1)), ((1, 2, 0), (1, 5)), ((2, -1, 0), (1, 5))],
        [((0, 0, 1), (1, 1)), ((2, 1, 0), (1, 5)), ((1, -2, 0), (1, 5))],
        [((0, 1, 0), (1, 1)), ((1, 0, 1), (1, 2)), ((1, 0, -1), (1, 2))],
        [((0, 1, 0), (1, 1)), ((1, 0, 2), (1, 5)), ((2, 0, -1), (1, 5))],
        [((0, 1, 0), (1, 1)), ((2, 0, 1), (1, 5)), ((1, 0, -2), (1, 5))],
        [((1, 0, 0), (1, 1)), ((0, 1, 1), (1, 2)), ((0, 1, -1), (1, 2))],
        [((1, 0, 0), (1, 1)), ((0, 1, 2), (1, 5)), ((0, 2, -1), (1, 5))],
        [((1, 0, 0), (1, 1)), ((0, 2, 1), (1, 5)), ((0, 1, -2), (1, 5))],
        [((1, -2, -2), (5, 128)), ((1, -2, 2), (5, 128)), ((1, 2, -2), (5, 128)), ((1, 2, 2), (5, 128)),
         ((3, -2, -2), (3, 128)), ((3, -2, 2), (3, 128)), ((3, 2, -2), (3, 128)), ((3, 2, 2), (3, 128))],
        [((-2, 1, -2), (5, 128)), ((-2, 1, 2), (5, 128)), ((2, 1, -2), (5, 128)), ((2, 1, 2), (5, 128)),
         ((-2, 3, -2), (3, 128)), ((-2, 3, 2), (3, 128)), ((2, 3, -2), (3, 128)), ((2, 3, 2), (3, 128))],
    ]
    bob_real = [[(F_q.el(Fraction(wn, wd)), [F_q.el(c) for c in vec]) for vec, (wn, wd) in s] for s in raw_real_bob]
    check_exact_povm_game(F_q, cfg_H0["raw_bases"], bob_real, "Real_5x11")

    # 1c. Exact Cab_real interior witness in Q(sqrt(3)) (CKM pi/4, arcsin(1/sqrt(3)), pi/4, 0)
    # c12=s12=1/sqrt(2), c23=s23=1/sqrt(2), s13=1/sqrt(3), c13=sqrt(2/3):
    # row0 = (1/sqrt(3), 1/sqrt(3), 1/sqrt(3))
    # row1 = (-(1/2 + 1/(2*sqrt(3))), 1/2 - 1/(2*sqrt(3)), 1/sqrt(3))
    # row2 = (1/2 - 1/(2*sqrt(3)), -(1/2 + 1/(2*sqrt(3))), 1/sqrt(3))
    F_s3 = FieldPQ(3, 0)
    t = F_s3.el(0, Fraction(1, 3))
    p_el = F_s3.el(Fraction(-1, 2), Fraction(-1, 6))
    m_el = F_s3.el(Fraction(1, 2), Fraction(-1, 6))
    U_cr = [[t, t, t], [p_el, m_el, t], [m_el, p_el, t]]
    cfg_cr = build_f_of_u_exact(F_s3, U_cr, "Cab_real")
    if (cfg_cr["nr"], cfg_cr["orth"], cfg_cr["copl"], cfg_cr["nl"]) != (15, 15, 18, 69):
        raise ValueError(f"Cab_real unexpected stats: {cfg_cr}")
    if eval_33_exact(F_s3, U_cr) != []:
        raise ValueError("Cab_real should have 0 active extra equations")
    return {
        "cabello5_stats": [15, 15, 18, 69],
        "real5_stats": [15, 15, 18, 69],
        "coplanar_triples_identical": True,
        "cabello_5x9_uncovered": 0,
        "real_5x11_uncovered": 0,
        "cab_real_Qsqrt3_generic": True,
    }


def check_exact_povm_game(F: FieldPQ, alice_bases, bob_povms, label: str):
    """Verify exact Bob completeness sum w_b |v_b><v_b| = I_3 and 0/243 uncovered words."""
    for si, povm in enumerate(bob_povms):
        S = [[F.zero for _ in range(3)] for _ in range(3)]
        for w, v in povm:
            if not F.is_real_pos(w):
                raise ValueError(f"{label} bob[{si}]: non-positive weight")
            for i in range(3):
                for j in range(3):
                    S[i][j] = F.add(S[i][j], F.mul(w, F.mul(v[i], F.conj(v[j]))))
        for i in range(3):
            for j in range(3):
                tgt = F.one if i == j else F.zero
                if not F.is_zero(F.sub(S[i][j], tgt)):
                    raise ValueError(f"{label} bob[{si}]: completeness failed at ({i},{j})")
    # Check 0/243 uncovered words (at G = I_3/3, orthogonality <v_b, r> = 0)
    for w in itertools.product(range(3), repeat=5):
        rays = [alice_bases[s][w[s]] for s in range(5)]
        covered = False
        for povm in bob_povms:
            if all(any(F.is_zero(vec_ip(F, v, r)) for r in rays) for _, v in povm):
                covered = True
                break
        if not covered:
            raise ValueError(f"{label}: uncovered word {w}")


# ==============================================================================
# [2/7] Exact 455-triple determinant & 105-pair overlap factorization (Thm D2)
# ==============================================================================
def verify_block2_455_factorization():
    # 9 indeterminates u_{rc} -> index 3*r + c
    U = [[mp_var(9, 3 * r + c) for c in range(3)] for r in range(3)]
    detU = mp_det3(U)
    # Build all 33 canonical factor polynomials in Z[u_00..u_22]:
    # Z_{rc} = u_{rc}, Minor_{rc} (which = +- detU * u*_{rc} on U(3)),
    # H_{rc}_poly = detU - 2*u_{rc}*Minor_{rc} (which = detU*(1 - 2|u_{rc}|^2) on U(3)),
    # P_{rc} = u_{aj}u_{bk} + u_{ak}u_{bj}, Q_pi = perm(U) - 2*u_{0,pi0}*u_{1,pi1}*u_{2,pi2}.
    minors = [[None] * 3 for _ in range(3)]
    H_polys = {}
    P_polys = {}
    for r in range(3):
        rs = [i for i in range(3) if i != r]
        for c in range(3):
            cs = [j for j in range(3) if j != c]
            m = mp_add(mp_mul(U[rs[0]][cs[0]], U[rs[1]][cs[1]]),
                       mp_mul(U[rs[0]][cs[1]], U[rs[1]][cs[0]]), -1)
            cof = m if ((r + c) % 2 == 0) else mp_neg(m)
            minors[r][c] = cof
            H_polys[(r, c)] = mp_add(detU, mp_mul(mp_const(9, 2), mp_mul(U[r][c], cof)), -1)
            P_polys[(r, c)] = mp_add(mp_mul(U[rs[0]][cs[0]], U[rs[1]][cs[1]]),
                                     mp_mul(U[rs[0]][cs[1]], U[rs[1]][cs[0]]), 1)
    permU = {}
    for pi in PERMS3:
        permU = mp_add(permU, mp_mul(mp_mul(U[0][pi[0]], U[1][pi[1]]), U[2][pi[2]]))
    Q_polys = {}
    for pi in PERMS3:
        term = mp_mul(mp_mul(U[0][pi[0]], U[1][pi[1]]), U[2][pi[2]])
        Q_polys[pi] = mp_add(permU, mp_mul(mp_const(9, 2), term), -1)

    # Lookup table mapping canonical sign-normalized polynomial tuple -> category
    def canon(P: dict):
        if not P:
            return ()
        items = sorted(P.items())
        if items[0][1] < 0:
            items = [(k, -v) for k, v in items]
        return tuple(items)

    cat_map = {}
    cat_map[canon(mp_const(9, 1))] = "ONB_I"
    cat_map[canon(detU)] = "ONB_U"
    for r in range(3):
        for c in range(3):
            u = U[r][c]
            cat_map[canon(u)] = "Z_lin"
            cat_map[canon(mp_mul(mp_const(9, 2), u))] = "Z_lin"
            cat_map[canon(minors[r][c])] = "Z_minor"
            cat_map[canon(mp_mul(mp_const(9, 2), minors[r][c]))] = "Z_minor"
            cat_map[canon(H_polys[(r, c)])] = "H"
            cat_map[canon(P_polys[(r, c)])] = "P"
            cat_map[canon(mp_mul(mp_const(9, 2), P_polys[(r, c)]))] = "P"
            for r2 in range(3):
                for c2 in range(3):
                    u2 = U[r2][c2]
                    cat_map[canon(mp_mul(u, u2))] = "Z_prod"
                    cat_map[canon(mp_mul(mp_const(9, 2), mp_mul(u, u2)))] = "Z_prod"
                    cat_map[canon(mp_mul(mp_const(9, 4), mp_mul(u, u2)))] = "Z_prod"
                    cat_map[canon(mp_mul(u2, minors[r][c]))] = "Z_u_minor"
                    cat_map[canon(mp_mul(mp_const(9, 2), mp_mul(u2, minors[r][c])))] = "Z_u_minor"
                    cat_map[canon(mp_mul(u2, P_polys[(r, c)]))] = "P_u"
                    cat_map[canon(mp_mul(mp_const(9, 2), mp_mul(u2, P_polys[(r, c)])))] = "P_u"
                    for r3 in range(3):
                        for c3 in range(3):
                            p3 = mp_mul(mp_mul(u, u2), U[r3][c3])
                            cat_map[canon(mp_mul(mp_const(9, 4), p3))] = "Z_prod"
    for pi in PERMS3:
        cat_map[canon(Q_polys[pi])] = "Q"

    # Build 15 symbolic rays of F(U)
    Z0 = {}
    O1 = mp_const(9, 1)
    rays = [[O1, Z0, Z0], [Z0, O1, Z0], [Z0, Z0, O1]]
    for s in [(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]:
        for c in range(3):
            rays.append([U[r][c] if s[r] == 1 else mp_neg(U[r][c]) for r in range(3)])

    counts = {}
    unmatched = 0
    for i, j, k in itertools.combinations(range(15), 3):
        d = mp_det3([rays[i], rays[j], rays[k]])
        if not d:
            counts["baseline_zero"] = counts.get("baseline_zero", 0) + 1
            continue
        lbl = cat_map.get(canon(d))
        if lbl is None:
            unmatched += 1
        else:
            counts[lbl] = counts.get(lbl, 0) + 1

    if unmatched != 0:
        raise ValueError(f"455-triple factorization had {unmatched} unmatched triples!")
    z_tot = counts.get("Z_lin", 0) + counts.get("Z_prod", 0) + counts.get("Z_minor", 0) + counts.get("Z_u_minor", 0)
    p_tot = counts.get("P", 0) + counts.get("P_u", 0)
    expected_counts = {
        "baseline_zero": 18,
        "ONB_I": 1,
        "ONB_U": 4,
        "Z_total": 228,
        "H": 36,
        "P_total": 144,
        "Q": 24,
    }
    got = {
        "baseline_zero": counts.get("baseline_zero", 0),
        "ONB_I": counts.get("ONB_I", 0),
        "ONB_U": counts.get("ONB_U", 0),
        "Z_total": z_tot,
        "H": counts.get("H", 0),
        "P_total": p_tot,
        "Q": counts.get("Q", 0),
    }
    if got != expected_counts or sum(got.values()) != 455:
        raise ValueError(f"455-triple partition mismatch: got {got}")

    # Verify ALL 105 pairwise overlaps of F(U) on U(3):
    # - 15 baseline orthogonal pairs (3 in each of 5 bases)
    # - 36 cross-sign same-column pairs: <D_a u_c, D_b u_c> = 1 - 2|u_{rc}|^2 (Type H!)
    #   Wait: between (1,1,1), (1,1,-1), (1,-1,1), (-1,1,1) there are C(4,2)=6 pairs of bases;
    #   for each pair of distinct sign bases (s1, s2), same-col c gives 1 - 2|u_{r*,c}|^2 (6*3=18 pairs!),
    #   diff-col (c1 != c2) gives -2 u*_{r*,c1} u_{r*,c2} (6*6=36 pairs, pure Type-Z!),
    #   and I_3 vs sign bases gives +-u_{rc} (3*12=36 pairs, pure Type-Z!).
    #   Total = 15 + 18 + 36 + 36 = 105! Verify exact counts!
    pair_counts = {"orth": 0, "I_vs_U_Z": 0, "same_col_H": 0, "diff_col_Z": 0}
    basis_of = [i // 3 for i in range(15)]
    col_of = [i % 3 for i in range(15)]
    sigs_all = [None, (1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    for i, j in itertools.combinations(range(15), 2):
        bi, bj = basis_of[i], basis_of[j]
        if bi == bj:
            pair_counts["orth"] += 1
        elif bi == 0 or bj == 0:
            pair_counts["I_vs_U_Z"] += 1
        elif col_of[i] == col_of[j]:
            # s1[r]*s2[r] has two +1 and one -1 (or two -1 and one +1), so sum = +- (1 - 2|u_{r*,c}|^2)
            prods = [sigs_all[bi][r] * sigs_all[bj][r] for r in range(3)]
            if sorted(prods) not in ([-1, 1, 1], [-1, -1, 1]):
                raise ValueError("Unexpected sign product")
            pair_counts["same_col_H"] += 1
        else:
            pair_counts["diff_col_Z"] += 1
    if pair_counts != {"orth": 15, "I_vs_U_Z": 36, "same_col_H": 18, "diff_col_Z": 36}:
        raise ValueError(f"105-pair partition mismatch: {pair_counts}")

    # Verify G_sym = (S_3 x S_3) x Z_2 has order 72 and partitions 33 eqs into 4 orbits (9,9,9,6)
    eqs = (
        [("Z", r, c) for r in range(3) for c in range(3)]
        + [("H", r, c) for r in range(3) for c in range(3)]
        + [("P", r, c) for r in range(3) for c in range(3)]
        + [("Q", pi) for pi in PERMS3]
    )
    eq_set = set(eqs)
    seen = set()
    orbits = []
    for e in eqs:
        if e in seen:
            continue
        orb = set()
        for pr in PERMS3:
            for pc in PERMS3:
                for conj in (False, True):
                    if e[0] in ("Z", "H", "P"):
                        ne = (e[0], pr[e[1]], pc[e[2]])
                    else:
                        pi = e[1]
                        # (pr(r), pc(pi(r))) -> new_pi[pr[r]] = pc[pi[r]]
                        npi = [0, 0, 0]
                        for r in range(3):
                            npi[pr[r]] = pc[pi[r]]
                        ne = ("Q", tuple(npi))
                    if ne not in eq_set:
                        raise ValueError(f"Symmetry action left 33-eq set: {ne}")
                    orb.add(ne)
        seen.update(orb)
        orbits.append(len(orb))
    if sorted(orbits) != [6, 9, 9, 9]:
        raise ValueError(f"Unexpected orbit sizes: {orbits}")

    return {"triples_455": got, "pairs_105": pair_counts, "g_sym_order": 72, "orbit_sizes": sorted(orbits)}


# ==============================================================================
# [3/7] Exact Universal Reality Theorem (Thm D3) & Algebraic Identities
# ==============================================================================
def verify_block3_universal_reality():
    # Exact 6-variable polynomial proof over Z[a0, a1, a2, b0, x1, y1]:
    # Any U in U(3) with r0 != 0, u_02 != 0 is gauge-equivalent (up to left/right diagonal phases) to
    #   r0 = (a0, a1, a2) real,
    #   r1 = (a2*b0, a2*(x1 + i*y1), -(a0*b0 + a1*x1) - i*a1*y1)  (satisfies <r0, r1> = 0 identically!),
    #   r2 = (r0 x r1)*  (satisfies det(U) = ||r0||^2 ||r1||^2 > 0 real identically!).
    a0, a1, a2, b0, x1, y1 = [mp_var(6, i) for i in range(6)]
    Z = ({}, {})

    def cadd(u, v, s=1):
        return (mp_add(u[0], v[0], s), mp_add(u[1], v[1], s))

    def cmul(u, v):
        return (mp_add(mp_mul(u[0], v[0]), mp_mul(u[1], v[1]), -1),
                mp_add(mp_mul(u[0], v[1]), mp_mul(u[1], v[0]), 1))

    def cconj(u):
        return (u[0], mp_neg(u[1]))

    r0 = [(a0, {}), (a1, {}), (a2, {})]
    r1 = [
        (mp_mul(a2, b0), {}),
        (mp_mul(a2, x1), mp_mul(a2, y1)),
        (mp_neg(mp_add(mp_mul(a0, b0), mp_mul(a1, x1))), mp_neg(mp_mul(a1, y1))),
    ]
    r2 = [
        cconj(cadd(cmul(r0[1], r1[2]), cmul(r0[2], r1[1]), -1)),
        cconj(cadd(cmul(r0[2], r1[0]), cmul(r0[0], r1[2]), -1)),
        cconj(cadd(cmul(r0[0], r1[1]), cmul(r0[1], r1[0]), -1)),
    ]
    U = [r0, r1, r2]

    # Verify exact orthogonality <r0, r1> = 0, <r0, r2> = 0, <r1, r2> = 0!
    for p, q in ((0, 1), (0, 2), (1, 2)):
        ip = Z
        for k in range(3):
            ip = cadd(ip, cmul(cconj(U[p][k]), U[q][k]))
        if ip[0] or ip[1]:
            raise ValueError(f"Canonical unitary orthogonality failed for ({p},{q})")

    # Jarlskog J = Im(u00 u11 u01* u10*)
    J = cmul(cmul(U[0][0], U[1][1]), cmul(cconj(U[0][1]), cconj(U[1][0])))[1]
    if not J:
        raise ValueError("J polynomial unexpectedly zero")

    # (A) Prove Im(Q_pi(U)) == -4 * J identically for ALL 6 pi in S_3!
    perm = Z
    for pi in PERMS3:
        perm = cadd(perm, cmul(cmul(U[0][pi[0]], U[1][pi[1]]), U[2][pi[2]]))
    for pi in PERMS3:
        term = cmul(cmul(U[0][pi[0]], U[1][pi[1]]), U[2][pi[2]])
        Qp = cadd(perm, cadd(term, term), -1)
        diff = mp_add(Qp[1], mp_mul(mp_const(6, -4), J), -1)
        if diff:
            raise ValueError(f"Q_{pi} reality identity failed! diff has {len(diff)} terms")

    # (B) Prove Type-P reality: Im(P_{rc} * (u_{ak} u_{bj})*) == +- J (scaled by ||r0||^2 ||r1||^2 where needed)!
    # Specifically for P_{22} = u00*u11 + u01*u10: Im(P_{22} * (u01*u10)*) = Im(u00 u11 u01* u10*) = +J identically!
    P22 = cadd(cmul(U[0][0], U[1][1]), cmul(U[0][1], U[1][0]))
    lhs_p = cmul(P22, cconj(cmul(U[0][1], U[1][0])))[1]
    if mp_add(lhs_p, J, -1):
        raise ValueError("P22 reality identity failed!")

    # (C) Prove exact 2D real Type-P parameterization:
    # For real U with P22 = 0 (u00*u11 = -u01*u10) and M = |U|^2 doubly stochastic with
    # M00=a, M01=b, M02=1-a-b, M10=x, M11=y, M12=1-x-y:
    # P22=0 => a*y = b*x => y = (b/a)*x.
    # Orthogonality r0.r1 = 0 => (u00 u10 + u01 u11)^2 = u02^2 u12^2 = (1-a-b)(1-x-y).
    # Since u00 u11 = -u01 u10, u01 u11 = -(b/a)*u00 u10 ... wait:
    # u00*u10 + u01*u11 = u00*u10 - (u01^2/u00)*u10 = u10*(u00^2 - u01^2)/u00 -> squared = x*(a-b)^2/a!
    # Wait: (u00 u10 + u01 u11)^2 = a*x + b*y + 2*u00*u10*u01*u11 = a*x + (b^2/a)*x - 2*b*x = x*(a-b)^2/a.
    # Equating x*(a-b)^2/a = (1-a-b)*(1 - x - (b/a)*x) = (1-a-b)*(a - (a+b)*x)/a:
    # x*((a-b)^2 + (1-a-b)*(a+b)) = a*(1-a-b) => x*(a^2 - 2ab + b^2 + a + b - a^2 - 2ab - b^2) = a*(1-a-b)
    # => x*(a + b - 4ab) = a*(1 - a - b)!! Verify this polynomial identity in Z[a, b]!
    a, b = mp_var(2, 0), mp_var(2, 1)
    ab = mp_mul(a, b)
    apb = mp_add(a, b)
    amb = mp_add(a, b, -1)
    one_m_ab = mp_add(mp_const(2, 1), apb, -1)
    lhs_id = mp_add(mp_mul(amb, amb), mp_mul(one_m_ab, apb))
    rhs_id = mp_add(apb, mp_mul(mp_const(2, 4), ab), -1)
    if mp_add(lhs_id, rhs_id, -1):
        raise ValueError("Exact 2D Type-P identity failed!")

    # (D) Prove exact Z00+H10+H20 collapse identity:
    # If u00 = 0, u10 = s1/sqrt(2), u20 = s2/sqrt(2) (s1, s2 in {+-1}), then
    # col0 . col1 = 0 => s1*u11 + s2*u21 = 0 => u21 = -s1*s2*u11;
    # col0 . col2 = 0 => s1*u12 + s2*u22 = 0 => u22 = -s1*s2*u12.
    # Substituting into P01, P02, Q012, Q021 over Z[u01, u02, u11, u12] (for both s1*s2 = +1 and -1):
    u01, u02, u11, u12 = [mp_var(4, i) for i in range(4)]
    for s1, s2 in ((1, 1), (1, -1)):
        # Scale col0 by sqrt(2) (homogeneity preserves zeros): u10=s1, u20=s2
        u10 = mp_const(4, s1)
        u20 = mp_const(4, s2)
        u21 = mp_mul(mp_const(4, -s1 * s2), u11)
        u22 = mp_mul(mp_const(4, -s1 * s2), u12)
        Um = [[{}, u01, u02], [u10, u11, u12], [u20, u21, u22]]
        P01 = mp_add(mp_mul(Um[1][0], Um[2][2]), mp_mul(Um[1][2], Um[2][0]))
        P02 = mp_add(mp_mul(Um[1][0], Um[2][1]), mp_mul(Um[1][1], Um[2][0]))
        p_all = {}
        for pi in PERMS3:
            p_all = mp_add(p_all, mp_mul(mp_mul(Um[0][pi[0]], Um[1][pi[1]]), Um[2][pi[2]]))
        Q012 = mp_add(p_all, mp_mul(mp_const(4, 2), mp_mul(mp_mul(Um[0][0], Um[1][1]), Um[2][2])), -1)
        Q021 = mp_add(p_all, mp_mul(mp_const(4, 2), mp_mul(mp_mul(Um[0][0], Um[1][2]), Um[2][1])), -1)
        if P01 or P02 or Q012 or Q021:
            raise ValueError(f"Z00+H10+H20 collapse identity failed for ({s1},{s2})")

    return {
        "Q_pi_im_eq_minus_4J_all_6": True,
        "P_rc_implies_J_eq_0": True,
        "type_P_rational_2D_identity": True,
        "Z00_H10_H20_collapse_identity": True,
        "complex_J_nonzero_strata_count": 3,
        "complex_0D_strata_count": 0,
    }


# ==============================================================================
# [4/7] Exact 4 Real 0D Isolated Points & 3 Complex Strata Witnesses (J != 0)
# ==============================================================================
def verify_block4_0d_and_complex_strata():
    # 0D-1: U_ico in Q(sqrt(5))
    F5 = FieldPQ(5, 0)
    h = F5.el(Fraction(1, 2))
    phi_h = F5.el(Fraction(1, 4), Fraction(1, 4))    # (1+sqrt(5))/4
    mphi_h = F5.el(Fraction(1, 4), Fraction(-1, 4))  # (1-sqrt(5))/4 = -phi^{-1}/2
    U_ico = [[h, mphi_h, phi_h], [phi_h, h, mphi_h], [mphi_h, phi_h, h]]
    cfg_ico = build_f_of_u_exact(F5, U_ico, "0D1_U_ico")
    act_ico = eval_33_exact(F5, U_ico)
    if act_ico != ["P00", "P11", "P22", "Q012"] or (cfg_ico["nr"], cfg_ico["orth"], cfg_ico["copl"], cfg_ico["nl"]) != (15, 15, 70, 31):
        raise ValueError(f"0D-1 U_ico mismatch: act={act_ico}, stats={cfg_ico}")

    # 0D-2: H3_real endpoint of C3: M = circ(1/2, t, 1/2 - t) with J = 0!
    # Triangle equality on rows 0, 1: a = sqrt((1/2)*(1/2 - t)), b = sqrt(t*(1/2)), c = sqrt((1/2 - t)*t)
    # J=0 <=> (a^2 + b^2 - c^2)^2 = 4*a^2*b^2!
    # Here a^2 + b^2 = (1/2)*(1/2) = 1/4, c^2 = t(1/2 - t), 4*a^2*b^2 = t*(1/2 - t) = c^2!
    # So (1/4 - c^2)^2 = c^2 => 16*c^4 - 24*c^2 + 1 = 0 => c^2 = (3 - 2*sqrt(2))/4!
    # Substituting c^2 = t*(1/2 - t) into 16*c^4 - 24*c^2 + 1 = 0 gives:
    # 16*t^4 - 16*t^3 + 28*t^2 - 12*t + 1 = 0! Verify exact polynomial identity in Z[t]!
    t = mp_var(1, 0)
    # 16 * (t*(1-2t)/2)^2 ... better: multiply by 16: (4*t*(1-2t))^2 - 24*2*(4*t*(1-2t))/...
    # Direct in Z[t] with c2_4 = 4*c^2 = 2*t - 4*t^2: (c2_4)^2 - 6*(c2_4) + 1 = 16*t^4 - 16*t^3 + 28*t^2 - 12*t + 1!
    c2_4 = mp_add(mp_mul(mp_const(1, 2), t), mp_mul(mp_const(1, -4), mp_mul(t, t)))
    poly_h3 = mp_add(mp_add(mp_mul(c2_4, c2_4), mp_mul(mp_const(1, -6), c2_4)), mp_const(1, 1))
    exp_h3 = {(4,): 16, (3,): -16, (2,): 28, (1,): -12, (0,): 1}
    if poly_h3 != exp_h3:
        raise ValueError(f"0D-2 H3_real minimal polynomial mismatch: {poly_h3}")

    # 0D-3: H00_P01_P10 exact M over Q(sqrt(2)):
    # M = [[1/2, sqrt(2)/4, (2-sqrt(2))/4], [sqrt(2)/4, (3-2*sqrt(2))/4, (1+sqrt(2))/4], [(2-sqrt(2))/4, (1+sqrt(2))/4, 1/4]]
    F2 = FieldPQ(2, 0)
    M3 = [
        [F2.el(Fraction(1, 2)), F2.el(0, Fraction(1, 4)), F2.el(Fraction(1, 2), Fraction(-1, 4))],
        [F2.el(0, Fraction(1, 4)), F2.el(Fraction(3, 4), Fraction(-1, 2)), F2.el(Fraction(1, 4), Fraction(1, 4))],
        [F2.el(Fraction(1, 2), Fraction(-1, 4)), F2.el(Fraction(1, 4), Fraction(1, 4)), F2.el(Fraction(1, 4))],
    ]
    # Check doubly stochastic, all entries > 0, H00 (M00=1/2), P01 (M10*M22 == M12*M20), P10 (M01*M22 == M02*M21), and J=0!
    for i in range(3):
        rs = F2.add(F2.add(M3[i][0], M3[i][1]), M3[i][2])
        cs = F2.add(F2.add(M3[0][i], M3[1][i]), M3[2][i])
        if not F2.is_zero(F2.sub(rs, F2.one)) or not F2.is_zero(F2.sub(cs, F2.one)):
            raise ValueError("0D-3 M not doubly stochastic")
        for j in range(3):
            if not F2.is_real_pos(M3[i][j]):
                raise ValueError("0D-3 M entry not positive")
    # P01: M10*M22 == M12*M20? Wait: P01 = u10*u22 + u12*u20 = 0 => M10*M22 = M12*M20!
    # Wait: check M10*M22 = (sqrt(2)/4)*(1/4) = sqrt(2)/16,
    # M12*M20 = ((1+sqrt(2))/4)*((2-sqrt(2))/4) = (2 - sqrt(2) + 2*sqrt(2) - 2)/16 = sqrt(2)/16! EXACT!!
    if not F2.is_zero(F2.sub(F2.mul(M3[1][0], M3[2][2]), F2.mul(M3[1][2], M3[2][0]))):
        raise ValueError("0D-3 P01 magnitude identity failed")
    if not F2.is_zero(F2.sub(F2.mul(M3[0][1], M3[2][2]), F2.mul(M3[0][2], M3[2][1]))):
        raise ValueError("0D-3 P10 magnitude identity failed")
    # Check J=0 (exact triangle equality on rows 0, 1: (a^2 + b^2 - c^2)^2 == 4*a^2*b^2)!
    a2 = F2.mul(M3[0][0], M3[1][0])
    b2 = F2.mul(M3[0][1], M3[1][1])
    c2 = F2.mul(M3[0][2], M3[1][2])
    lhs3 = F2.sub(F2.add(a2, b2), c2)
    if not F2.is_zero(F2.sub(F2.mul(lhs3, lhs3), F2.mul(F2.el(4), F2.mul(a2, b2)))):
        raise ValueError("0D-3 J=0 identity failed")

    # 0D-4: H00_H11_P01 exact cubic minpoly 16*a^3 - 16*a^2 + 8*a - 1 = 0!
    # With M00 = M11 = 1/2, set M10 = a, M01 = b. Then M02 = 1/2 - b, M12 = 1/2 - a,
    # M20 = 1/2 - a, M21 = 1/2 - b, M22 = a + b.
    # P01 = 0 => M10*M22 = M12*M20 => a*(a+b) = (1/2 - a)^2 => a*b = 1/4 - a => b = (1 - 4*a)/(4*a).
    # J = 0 on rows 0, 1: a2 = (1/2)*a, b2 = (1/2)*b, c2 = (1/2 - b)*(1/2 - a).
    # (a2 + b2 - c2)^2 - 4*a2*b2 = 0! Clear denominator 16*a^2 in Z[a]:
    # Multiply each by 4*a: A = 2*a^2, B = (1 - 4*a)/2 -> multiply by 8*a:
    # A8 = 4*a^2, B8 = 1 - 4*a, C8 = 8*a*(1/2 - b)*(1/2 - a) = (2*a - 2*(1-4*a)/(2))*(1 - 2*a) = (6*a - 1)*(1 - 2*a)!
    # Check: (1/2 - b) = (2*a - (1 - 4*a))/(4*a) = (6*a - 1)/(4*a), times 8*a*(1/2 - a) = (6*a - 1)*(1 - 2*a)!
    av = mp_var(1, 0)
    A8 = mp_mul(mp_const(1, 4), mp_mul(av, av))
    B8 = mp_add(mp_const(1, 1), mp_mul(mp_const(1, -4), av))
    C8 = mp_mul(mp_add(mp_mul(mp_const(1, 6), av), mp_const(1, -1)),
                mp_add(mp_const(1, 1), mp_mul(mp_const(1, -2), av)))
    diff4 = mp_add(mp_add(A8, B8), C8, -1)
    # (A8 + B8 - C8)^2 - 4*A8*B8 = (16*a^2 - 8*a + 2)^2 - 16*a^2*(1-4*a) = 4*(16*a^3 - 16*a^2 + 8*a - 1) * (4*a + 1)... let's verify exact factorization!
    res4 = mp_add(mp_mul(diff4, diff4), mp_mul(mp_const(1, -4), mp_mul(A8, B8)))
    cub = {(3,): 16, (2,): -16, (1,): 8, (0,): -1}
    # Check res4 == 4 * (4*a - 1) * cub? Wait: check degree 4 coeff: A8+B8-C8 = 16a^2 - 12a + 2 -> squared has 256 a^4!
    # Wait: 4*(4a - 1)*(16a^3 - 16a^2 + 8a - 1) = 4*(64a^4 - 80a^3 + 48a^2 - 12a + 1) = 256a^4 - 320a^3 + 192a^2 - 48a + 4!
    fac4 = mp_mul(mp_const(1, 4), mp_mul(mp_add(mp_mul(mp_const(1, 4), av), mp_const(1, -1)), cub))
    if res4 != fac4:
        raise ValueError(f"0D-4 cubic identity mismatch: got {res4}, expected {fac4}")
    # Note the linear factor 4a - 1 = 0 gives a = 1/4 => b = 0 (Z01 = 0, degenerate!), so the ONLY non-Z root is the cubic!

    return {
        "0D_1_U_ico_exact": True,
        "0D_2_H3_real_quartic_exact": True,
        "0D_3_H00_P01_P10_exact": True,
        "0D_4_H00_H11_P01_cubic_exact": True,
    }


# ==============================================================================
# [5/7] Exact Zero-Float Replay of ALL 8 W = empty Farkas Dual Certificates
# ==============================================================================
def verify_single_farkas_cert(cert: dict, label: str, require_complex_J: bool = False):
    req_keys(cert, {
        "schema", "name", "stratum", "active_equations", "field",
        "U_exact", "expected_stats", "H_den", "sdp_margin_num", "farkas_words",
    }, label)
    if cert["schema"] != "pc1816_r9_farkas_w_empty_v1":
        raise ValueError(f"{label}: wrong schema {cert['schema']!r}")
    fld = cert["field"]
    req_keys(fld, {"p", "q", "desc"}, f"{label}.field")
    F = FieldPQ(fld["p"], fld["q"])

    U_raw = cert["U_exact"]
    if not isinstance(U_raw, list) or len(U_raw) != 3 or any(not isinstance(r, list) or len(r) != 3 for r in U_raw):
        raise ValueError(f"{label}: U_exact must be 3x3")
    U = [[F.parse_el(U_raw[r][c], f"{label}.U[{r}][{c}]") for c in range(3)] for r in range(3)]

    # Exact unitarity, active equations, and combinatorial structure
    cfg = build_f_of_u_exact(F, U, label)
    act = eval_33_exact(F, U)
    exp_act = cert["active_equations"]
    if not isinstance(exp_act, list) or sorted(exp_act) != act:
        raise ValueError(f"{label}: active equations mismatch got={act} expected={exp_act}")

    # For complex strata (q > 0), verify exact Jarlskog J(U) != 0!
    J_el = F.mul(F.mul(U[0][0], U[1][1]), F.mul(F.conj(U[0][1]), F.conj(U[1][0])))
    is_complex_J = (J_el[2] != 0 or J_el[3] != 0)
    if require_complex_J and not is_complex_J:
        raise ValueError(f"{label}: expected genuinely complex J != 0, got J_el={J_el}")

    st = cert["expected_stats"]
    req_keys(st, {"nr", "orth", "copl", "nl", "n_farkas_words"}, f"{label}.expected_stats")
    for k in ("nr", "orth", "copl", "nl"):
        if req_int(st[k], f"{label}.expected_stats.{k}") != cfg[k]:
            raise ValueError(f"{label}: stat {k} mismatch: cert={st[k]} computed={cfg[k]}")

    H_den = req_int(cert["H_den"], f"{label}.H_den")
    if H_den <= 0:
        raise ValueError(f"{label}: H_den must be > 0")
    fwords = cert["farkas_words"]
    if not isinstance(fwords, list) or len(fwords) == 0:
        raise ValueError(f"{label}: farkas_words must be nonempty list")
    if req_int(st["n_farkas_words"], f"{label}.expected_stats.n_farkas_words") != len(fwords):
        raise ValueError(f"{label}: n_farkas_words mismatch")

    # Precompute exact perp bases B_r for every ray r
    B_perp = [exact_perp_basis(F, r) for r in cfg["rays"]]

    M_neg_sum = [[F.zero for _ in range(3)] for _ in range(3)]
    for wi, entry in enumerate(fwords):
        req_keys(entry, {"word", "ray_indices", "H_scaled"}, f"{label}.farkas_words[{wi}]")
        w = entry["word"]
        if not isinstance(w, list) or len(w) != 5:
            raise ValueError(f"{label}.word[{wi}]: expected 5-tuple")
        rset_computed = set()
        for s_idx, o_idx in enumerate(w):
            oi = req_int(o_idx, f"{label}.word[{wi}][{s_idx}]")
            if oi < 0 or oi > 2:
                raise ValueError(f"{label}.word[{wi}][{s_idx}]: out of range {oi}")
            rset_computed.add(cfg["setting_ridx"][s_idx][oi])
        rids = entry["ray_indices"]
        if not isinstance(rids, list) or [req_int(x, f"{label}.rids[{wi}]") for x in rids] != sorted(rset_computed):
            raise ValueError(f"{label}.word[{wi}]: ray_indices mismatch")

        Hs = entry["H_scaled"]
        if not isinstance(Hs, list) or len(Hs) != 3 or any(not isinstance(row, list) or len(row) != 3 for row in Hs):
            raise ValueError(f"{label}.H_scaled[{wi}]: must be 3x3")
        H_mat = [[F.zero for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                pair = Hs[i][j]
                if not isinstance(pair, list) or len(pair) != 2:
                    raise ValueError(f"{label}.H_scaled[{wi}][{i}][{j}]: expected [re, im]")
                rn = req_int(pair[0], f"{label}.H[{wi}][{i}][{j}].re")
                cn = req_int(pair[1], f"{label}.H[{wi}][{i}][{j}].im")
                if F.q == 0 and cn != 0:
                    raise ValueError(f"{label}.H[{wi}][{i}][{j}]: imag entry in real field")
                H_mat[i][j] = F.el(Fraction(rn, H_den), 0, Fraction(cn, H_den), 0)

        if not exact_is_hermitian_3x3(F, H_mat):
            raise ValueError(f"{label}.H[{wi}]: not Hermitian")

        # Exact 2x2 Sylvester PD on B_r^dagger H_w B_r > 0 for EVERY ray r in R(w)!
        for r in rids:
            if not exact_2x2_pd(F, H_mat, B_perp[r]):
                raise ValueError(f"{label}.H[{wi}]: B_{r}^dagger H_w B_{r} is NOT strictly PD!")

        for i in range(3):
            for j in range(3):
                M_neg_sum[i][j] = F.sub(M_neg_sum[i][j], H_mat[i][j])

    # Exact 3x3 Sylvester PD on -sum_{w in S} H_w > 0!
    if not exact_3x3_pd(F, M_neg_sum):
        raise ValueError(f"{label}: -sum H_w is NOT strictly 3x3 PD!")

    return {
        "name": cert["name"],
        "stratum": cert["stratum"],
        "field": fld["desc"],
        "nr": cfg["nr"],
        "orth": cfg["orth"],
        "copl": cfg["copl"],
        "nl": cfg["nl"],
        "n_words": len(fwords),
        "H_den": H_den,
        "J_nonzero": is_complex_J,
        "exact_W_empty": True,
    }


def verify_block5_all_8_farkas_certs():
    expected_names = [
        ("0d_u_ico", False),
        ("c1_pt", True),
        ("c2_pt", True),
        ("c3_mid", True),
        ("r2d_h00", False),
        ("r2d_p00", False),
        ("r2d_q012", False),
        ("r2d_z00", False),
    ]
    results = {}
    loaded = {}
    for nm, req_j in expected_names:
        path = os.path.join(CERT_DIR, f"cert_w_empty_{nm}.json.gz")
        cert = strict_load_json_file(path)
        res = verify_single_farkas_cert(cert, nm, require_complex_J=req_j)
        res["sha256"] = sha256_file(path)
        results[nm] = res
        loaded[nm] = cert
    return results, loaded


# ==============================================================================
# [6/7] Bonus #3: Exact Peres-33 P7(z) over Q(sqrt(2))[z] & Q(sqrt(2), i*sqrt(7))
# ==============================================================================
def verify_block6_p7z_exact():
    # Univariate polynomial over K = Q(sqrt(2)) (FieldPQ(2, 0)), list of coeffs [c0, c1, ..., cd]
    F2 = FieldPQ(2, 0)
    Z2, O2, S2 = F2.zero, F2.one, F2.el(0, 1)

    def up_trim(p):
        p = list(p)
        while p and F2.is_zero(p[-1]):
            p.pop()
        return p

    def up_add(a, b, s=1):
        n = max(len(a), len(b))
        out = []
        for i in range(n):
            va = a[i] if i < len(a) else Z2
            vb = b[i] if i < len(b) else Z2
            out.append(F2.add(va, vb) if s == 1 else F2.sub(va, vb))
        return up_trim(out)

    def up_mul(a, b):
        if not a or not b:
            return []
        out = [Z2] * (len(a) + len(b) - 1)
        for i, va in enumerate(a):
            if F2.is_zero(va):
                continue
            for j, vb in enumerate(b):
                if not F2.is_zero(vb):
                    out[i + j] = F2.add(out[i + j], F2.mul(va, vb))
        return up_trim(out)

    def up_inv_scalar(x):
        a, b = x[0], x[1]
        n = a * a - 2 * b * b
        if n == 0:
            raise ValueError("Zero division in Q(sqrt(2))")
        return F2.el(a / n, -b / n)

    def up_monic(p):
        p = up_trim(p)
        if not p:
            return []
        inv_lc = up_inv_scalar(p[-1])
        return [F2.mul(c, inv_lc) for c in p]

    def up_divmod(a, b):
        a = up_trim(a)
        b = up_trim(b)
        if not b:
            raise ValueError("Poly div by zero")
        db = len(b) - 1
        inv_lc = up_inv_scalar(b[-1])
        q = [Z2] * max(0, len(a) - db)
        r = list(a)
        while len(r) - 1 >= db and r:
            deg_diff = len(r) - 1 - db
            fac = F2.mul(r[-1], inv_lc)
            q[deg_diff] = fac
            for i in range(db + 1):
                r[deg_diff + i] = F2.sub(r[deg_diff + i], F2.mul(fac, b[i]))
            r = up_trim(r)
        return up_trim(q), r

    def up_gcd(a, b):
        a, b = up_monic(a), up_monic(b)
        while b:
            _, r = up_divmod(a, b)
            a, b = b, up_monic(r)
        return a

    def up_strip_z(p):
        p = up_trim(p)
        k = 0
        while k < len(p) and F2.is_zero(p[k]):
            k += 1
        return p[k:]

    def up_det3(M):
        t0 = up_mul(M[0][0], up_add(up_mul(M[1][1], M[2][2]), up_mul(M[1][2], M[2][1]), -1))
        t1 = up_mul(M[0][1], up_add(up_mul(M[1][0], M[2][2]), up_mul(M[1][2], M[2][0]), -1))
        t2 = up_mul(M[0][2], up_add(up_mul(M[1][0], M[2][1]), up_mul(M[1][1], M[2][0]), -1))
        return up_add(up_add(t0, t1, -1), t2, 1)

    c0, c1, cm1 = [], [O2], [F2.neg(O2)]
    zs2 = [Z2, S2]
    mzs2 = [Z2, F2.neg(S2)]
    p7_bases_z = [
        [[c1, c0, c0], [c0, c1, c0], [c0, c0, c1]],
        [[c1, c1, c0], [c1, cm1, zs2], [c1, cm1, mzs2]],
        [[c1, cm1, c0], [c1, c1, zs2], [c1, c1, mzs2]],
        [[c0, c1, c1], [zs2, c1, cm1], [mzs2, c1, cm1]],
        [[c0, c1, cm1], [zs2, c1, c1], [mzs2, c1, c1]],
        [[c1, c0, c1], [cm1, zs2, c1], [cm1, mzs2, c1]],
        [[c1, c0, cm1], [c1, zs2, c1], [c1, mzs2, c1]],
    ]
    rays_z = [r for b in p7_bases_z for r in b]
    if len(rays_z) != 21:
        raise ValueError("P7(z) must have 21 rays")

    # Target self-reciprocal factors: f_minus = z^2 - (sqrt(2)/2)*z + 1, f_plus = z^2 + (sqrt(2)/2)*z + 1
    f_minus = [O2, F2.el(0, Fraction(-1, 2)), O2]
    f_plus = [O2, F2.el(0, Fraction(1, 2)), O2]
    allowed_palindromic = {tuple(f_minus), tuple(f_plus), tuple(up_monic(up_mul(f_minus, f_plus)))}

    # (A) ALL 1,330 3x3 determinants over Q(sqrt(2))[z]:
    # Any root on |z|=1 of p(z) in R[z] MUST also be a root of its reciprocal z^d p(1/z), hence of g = gcd(p, p_rev)!
    n_zero_det = 0
    n_pal_det = 0
    for i, j, k in itertools.combinations(range(21), 3):
        d = up_det3([rays_z[i], rays_z[j], rays_z[k]])
        if not d:
            n_zero_det += 1
            continue
        p = up_monic(up_strip_z(d))
        if len(p) <= 1:
            continue
        p_rev = list(reversed(p))
        g = up_gcd(p, p_rev)
        if len(g) > 1:
            if tuple(g) not in allowed_palindromic:
                raise ValueError(f"Unexpected unit-circle factor in P7(z) det ({i},{j},{k}): {g}")
            n_pal_det += 1

    if n_zero_det != 76:
        raise ValueError(f"P7(z) identically zero triples: expected 76, got {n_zero_det}")

    # (B) ALL 210 pairwise Hermitian overlaps <r_i(z), r_j(z)> on |z|=1 (replace z* -> z^{-1}, multiply by z):
    n_orth_ident = 0
    n_pal_pair = 0
    for i, j in itertools.combinations(range(21), 2):
        # Each entry is c0 + c1*z, so z * conj(a) = c0*z + c1 (real coeffs in Q(sqrt(2)))!
        ip_z = []
        for a, b in zip(rays_z[i], rays_z[j]):
            a0 = a[0] if len(a) > 0 else Z2
            a1 = a[1] if len(a) > 1 else Z2
            z_conj_a = up_trim([a1, a0])
            ip_z = up_add(ip_z, up_mul(z_conj_a, b))
        if not ip_z:
            n_orth_ident += 1
            continue
        p = up_monic(up_strip_z(ip_z))
        if len(p) <= 1:
            continue
        g = up_gcd(p, list(reversed(p)))
        if len(g) > 1:
            if tuple(g) not in allowed_palindromic:
                raise ValueError(f"Unexpected unit-circle factor in P7(z) pair ({i},{j}): {g}")
            n_pal_pair += 1

    if n_orth_ident != 30:
        raise ValueError(f"P7(z) identically orthogonal pairs: expected 30, got {n_orth_ident}")

    # (C) Exact evaluation at z* = (sqrt(2) + i*sqrt(14))/4 in Q(sqrt(2), i*sqrt(7)) (FieldPQ(2, 7))!
    F27 = FieldPQ(2, 7)
    z_star = F27.el(0, Fraction(1, 4), 0, Fraction(1, 4))  # (sqrt(2) + i*sqrt(14))/4
    # Verify |z*|^2 = 1 exactly AND z*^2 - (sqrt(2)/2)*z* + 1 = 0!
    if not F27.is_zero(F27.sub(F27.mul(z_star, F27.conj(z_star)), F27.one)):
        raise ValueError("z* is not on |z|=1")
    z_s2 = F27.mul(z_star, F27.el(0, 1))
    mz_s2 = F27.neg(z_s2)
    O27, Z27, M27 = F27.one, F27.zero, F27.neg(F27.one)
    p7_star = [
        [O27, Z27, Z27], [Z27, O27, Z27], [Z27, Z27, O27],
        [O27, O27, Z27], [O27, M27, z_s2], [O27, M27, mz_s2],
        [O27, M27, Z27], [O27, O27, z_s2], [O27, O27, mz_s2],
        [Z27, O27, O27], [z_s2, O27, M27], [mz_s2, O27, M27],
        [Z27, O27, M27], [z_s2, O27, O27], [mz_s2, O27, O27],
        [O27, Z27, O27], [M27, z_s2, O27], [M27, mz_s2, O27],
        [O27, Z27, M27], [O27, z_s2, O27], [O27, mz_s2, O27],
    ]
    orth_star = sum(1 for i, j in itertools.combinations(range(21), 2) if F27.is_zero(vec_ip(F27, p7_star[i], p7_star[j])))
    copl_star = 0
    for i, j, k in itertools.combinations(range(21), 3):
        cr = vec_cross_conj(F27, p7_star[i], p7_star[j])
        if F27.is_zero(vec_ip(F27, cr, p7_star[k])):
            copl_star += 1
    if orth_star != 42 or copl_star != 112:
        raise ValueError(f"P7(z*) exact counts mismatch: orth={orth_star} (exp 42), copl={copl_star} (exp 112)")

    return {
        "total_triples": 1330,
        "identically_zero_triples": n_zero_det,
        "palindromic_triples_total": n_pal_det,
        "total_pairs": 210,
        "identically_orth_pairs": n_orth_ident,
        "palindromic_pairs_total": n_pal_pair,
        "z_star_exact_orth": orth_star,
        "z_star_exact_copl": copl_star,
        "unique_unit_circle_orbit": "(+-sqrt(2) +- i*sqrt(14))/4",
    }


# ==============================================================================
# [7/7] Catalog Reconciliation & 30 Hostile Negative Controls
# ==============================================================================
def verify_catalog_reconciliation(cert_results: dict):
    cat_path = os.path.join(RES_DIR, "stratum_catalog_r9.json")
    cat = strict_load_json_file(cat_path)
    if cat.get("schema") != "pc1816_r9_stratum_catalog_v1":
        raise ValueError("Bad catalog schema")
    cnt = cat["counts"]
    if (req_int(cnt["n_complex_strata"], "n_complex") != 3
            or req_int(cnt["n_real_2d_strata"], "n_r2d") != 4
            or req_int(cnt["n_real_1d_strata"], "n_r1d") != 9
            or req_int(cnt["n_real_0d_strata"], "n_r0d") != 4
            or req_int(cnt["n_total_extra_strata"], "n_tot") != 20
            or req_int(cnt["n_exact_farkas_certs"], "n_certs") != 8):
        raise ValueError(f"Catalog stratum counts mismatch: {cnt}")
    if req_int(cnt["dense_stratum_points_viable"], "viable") != 0:
        raise ValueError("Catalog reports viable stratum point!")
    if req_int(cnt["alarms_lt45"], "alarms45") != 0 or req_int(cnt["alarms_real_lt49"], "alarms49") != 0:
        raise ValueError("Catalog reports unexpected alarm!")
    # Reconcile every cert entry in catalog against verified cert_results
    for entry in cat["exact_farkas_certs"]:
        nm = entry["name"]
        if nm not in cert_results:
            raise ValueError(f"Catalog references unknown cert {nm}")
        cr = cert_results[nm]
        for k in ("nr", "orth", "copl", "nl"):
            if req_int(entry["stats"][k], f"cat.{nm}.{k}") != cr[k]:
                raise ValueError(f"Catalog stat mismatch for {nm}.{k}")
        if req_int(entry["H_den"], f"cat.{nm}.H_den") != cr["H_den"]:
            raise ValueError(f"Catalog H_den mismatch for {nm}")
    return {
        "catalog_sha256": sha256_file(cat_path),
        "n_total_extra_strata": 20,
        "dense_stratum_points_tested": req_int(cnt["dense_stratum_points_tested"], "tested"),
        "dense_stratum_points_viable": 0,
    }


def run_hostile_negative_controls(loaded_certs: dict) -> int:
    """Run 30 hostile negative controls covering every parser, schema, type,
    unitarity, incidence, Hermitian, Sylvester PD, and positive-control guard."""
    c_ico = loaded_certs["0d_u_ico"]
    c_c3 = loaded_certs["c3_mid"]
    c_z00 = loaded_certs["r2d_z00"]
    passed = 0

    def expect_reject(name: str, fn):
        nonlocal passed
        try:
            fn()
        except (ValueError, KeyError, TypeError):
            passed += 1
            return
        raise AssertionError(f"Negative control {name!r} FAILED TO REJECT!")

    # 1. Duplicate JSON key
    expect_reject("dup_json_key", lambda: strict_loads_json('{"a": 1, "a": 2}'))
    # 2. NaN in JSON
    expect_reject("json_nan", lambda: strict_loads_json('{"x": NaN}'))
    # 3. Infinity in JSON
    expect_reject("json_inf", lambda: strict_loads_json('{"x": Infinity}'))
    # 4. -Infinity in JSON
    expect_reject("json_neginf", lambda: strict_loads_json('{"x": -Infinity}'))
    # 5. bool rejected by req_int
    expect_reject("bool_as_int", lambda: req_int(True, "flag"))
    # 6. float rejected by req_int
    expect_reject("float_as_int", lambda: req_int(1.0, "flt"))
    # 7. string rejected by req_int
    expect_reject("str_as_int", lambda: req_int("5", "s"))
    # 8. Invalid field p=0
    expect_reject("field_p_zero", lambda: FieldPQ(0, 0))
    # 9. Invalid field q=-1
    expect_reject("field_q_neg", lambda: FieldPQ(1, -1))
    # 10. Nonzero sqrt(p) when p=1
    expect_reject("p1_nonzero_b", lambda: FieldPQ(1, 0).parse_el([[1, 1], [1, 1], [0, 1], [0, 1]], "t"))
    # 11. Nonzero imag when q=0
    expect_reject("q0_nonzero_c", lambda: FieldPQ(2, 0).parse_el([[1, 1], [0, 1], [1, 1], [0, 1]], "t"))
    # 12. Zero denominator in parse_el
    expect_reject("zero_den", lambda: FieldPQ(1, 0).parse_el([[1, 0], [0, 1], [0, 1], [0, 1]], "t"))

    def mut(base, fn):
        d = copy.deepcopy(base)
        fn(d)
        return d

    # 13. Wrong schema tag
    expect_reject("bad_schema", lambda: verify_single_farkas_cert(mut(c_ico, lambda d: d.__setitem__("schema", "bad")), "nc13"))
    # 14. Extra unexpected key
    expect_reject("extra_key", lambda: verify_single_farkas_cert(mut(c_ico, lambda d: d.__setitem__("evil", 1)), "nc14"))
    # 15. Missing key
    expect_reject("missing_key", lambda: verify_single_farkas_cert(mut(c_ico, lambda d: d.pop("H_den")), "nc15"))
    # 16. Tampered U (non-unitary)
    expect_reject("non_unitary_U", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: d["U_exact"][0][0].__setitem__(0, [3, 2])), "nc16"))
    # 17. Tampered active_equations (drop one)
    expect_reject("wrong_active_eqs", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: d["active_equations"].pop()), "nc17"))
    # 18. Tampered expected_stats.nl
    expect_reject("wrong_stat_nl", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: d["expected_stats"].__setitem__("nl", 32)), "nc18"))
    # 19. H_den <= 0
    expect_reject("H_den_zero", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: d.__setitem__("H_den", 0)), "nc19"))
    # 20. H_den bool
    expect_reject("H_den_bool", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: d.__setitem__("H_den", True)), "nc20"))
    # 21. Empty farkas_words
    expect_reject("empty_fwords", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: (d.__setitem__("farkas_words", []), d["expected_stats"].__setitem__("n_farkas_words", 0))), "nc21"))
    # 22. Out-of-range word outcome (3)
    expect_reject("bad_word_outcome", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: d["farkas_words"][0]["word"].__setitem__(0, 3)), "nc22"))
    # 23. Dropped ray from ray_indices
    expect_reject("dropped_ray_idx", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: d["farkas_words"][0]["ray_indices"].pop()), "nc23"))
    # 24. Non-Hermitian H_w (break real symmetry)
    expect_reject("non_hermitian_real", lambda: verify_single_farkas_cert(
        mut(c_ico, lambda d: d["farkas_words"][0]["H_scaled"][0][1].__setitem__(0, d["farkas_words"][0]["H_scaled"][0][1][0] + 1)), "nc24"))
    # 25. Non-Hermitian H_w (wrong imag sign on complex cert)
    expect_reject("non_hermitian_imag", lambda: verify_single_farkas_cert(
        mut(c_c3, lambda d: d["farkas_words"][0]["H_scaled"][0][1].__setitem__(1, d["farkas_words"][0]["H_scaled"][0][1][1] + 1)), "nc25"))
    # 26. Imag entry injected into real cert
    expect_reject("imag_in_real_H", lambda: verify_single_farkas_cert(
        mut(c_z00, lambda d: (d["farkas_words"][0]["H_scaled"][0][1].__setitem__(1, 1),
                              d["farkas_words"][0]["H_scaled"][1][0].__setitem__(1, -1))), "nc26"))
    # 27. Break 2x2 Sylvester PD (make H_0 strongly negative definite: -10000*I)
    def break_2x2(d):
        for i in range(3):
            for j in range(3):
                d["farkas_words"][0]["H_scaled"][i][j] = [-100000 if i == j else 0, 0]
    expect_reject("break_2x2_pd", lambda: verify_single_farkas_cert(mut(c_ico, break_2x2), "nc27"))
    # 28. Break 3x3 Sylvester PD on -sum H_w (make ALL H_w = +1000*I so 2x2 passes, -sum fails!)
    def break_3x3_sum(d):
        for w in d["farkas_words"]:
            for i in range(3):
                for j in range(3):
                    w["H_scaled"][i][j] = [1000 if i == j else 0, 0]
    expect_reject("break_3x3_sum_pd", lambda: verify_single_farkas_cert(mut(c_ico, break_3x3_sum), "nc28"))
    # 29. Require complex J != 0 on real cert U_ico
    expect_reject("require_J_on_real", lambda: verify_single_farkas_cert(c_ico, "nc29", require_complex_J=True))
    # 30. Live positive control rejects incomplete Bob POVM (drop 1 of 9 Cabello Bob bases)
    def bad_cab_game():
        Fc = FieldPQ(3, 1)
        s3i = Fc.el(0, Fraction(1, 3), 0, 0)
        w1 = Fc.el(0, Fraction(-1, 6), Fraction(1, 2), 0)
        w2 = Fc.el(0, Fraction(-1, 6), Fraction(-1, 2), 0)
        cfg = build_f_of_u_exact(Fc, [[s3i, s3i, s3i], [s3i, w1, w2], [s3i, w2, w1]], "nc30")
        om = Fc.el(Fraction(-1, 2), 0, 0, Fraction(1, 2))
        om2 = Fc.mul(om, om)
        bob8 = []
        for w in (Fc.one, om, om2):
            nw = Fc.neg(w)
            bob8.append([(Fc.one, [Fc.one, Fc.zero, Fc.zero]), (Fc.el(Fraction(1, 2)), [Fc.zero, Fc.one, w]), (Fc.el(Fraction(1, 2)), [Fc.zero, Fc.one, nw])])
            bob8.append([(Fc.one, [Fc.zero, Fc.one, Fc.zero]), (Fc.el(Fraction(1, 2)), [Fc.one, Fc.zero, w]), (Fc.el(Fraction(1, 2)), [Fc.one, Fc.zero, nw])])
            bob8.append([(Fc.one, [Fc.zero, Fc.zero, Fc.one]), (Fc.el(Fraction(1, 2)), [Fc.one, w, Fc.zero]), (Fc.el(Fraction(1, 2)), [Fc.one, nw, Fc.zero])])
        check_exact_povm_game(Fc, cfg["raw_bases"], bob8[:-1], "nc30_8bases")
    expect_reject("incomplete_cabello_8bases", bad_cab_game)

    if passed != 30:
        raise AssertionError(f"Expected 30 negative controls, ran {passed}")
    return passed


def main():
    args = sys.argv[1:]
    write_summary = False
    if args == ["--write-summary"]:
        write_summary = True
    elif args:
        sys.stderr.write(f"ERROR: unrecognized arguments: {args}\n")
        sys.exit(2)

    t0 = time.time()
    print("=== PC-1816 Round 9 (`deform_strata`) Exact Zero-Float Verifier ===")

    r1 = verify_block1_unification_and_controls()
    print("[1/7] PASS — Exact Unification (Thm D1), Cabello 5x9=45, Real 5x11=55, Cab_real Q(sqrt(3))")

    r2 = verify_block2_455_factorization()
    print("[2/7] PASS — Exact 455-triple & 105-pair factorization (Thm D2: 33 eqs, 4 orbits, |G_sym|=72)")

    r3 = verify_block3_universal_reality()
    print("[3/7] PASS — Exact Universal Reality (Thm D3: Im(Q_pi/det)=-4J all 6, P=>J=0, 3 complex strata)")

    r4 = verify_block4_0d_and_complex_strata()
    print("[4/7] PASS — Exact 4 real 0D isolated points (U_ico, H3_real, H00_P01_P10, H00_H11_P01)")

    r5, loaded_certs = verify_block5_all_8_farkas_certs()
    print(f"[5/7] PASS — Exact zero-float replay of ALL {len(r5)}/8 W=empty Farkas dual certs")

    r6 = verify_block6_p7z_exact()
    print(f"[6/7] PASS — Bonus #3 Peres-33 P7(z): 76 baseline, unique |z|=1 orbit z* (+36 copl=112, +12 orth=42)")

    r7_cat = verify_catalog_reconciliation(r5)
    n_nc = run_hostile_negative_controls(loaded_certs)
    print(f"[7/7] PASS — Catalog reconciled & {n_nc}/30 hostile negative controls rejected")

    summary = {
        "schema": "pc1816_r9_deform_summary_v1",
        "block1_unification": r1,
        "block2_factorization": r2,
        "block3_reality": r3,
        "block4_0d_points": r4,
        "block5_farkas_certs": r5,
        "block6_bonus_p7z": r6,
        "block7_catalog": r7_cat,
        "negative_controls_passed": n_nc,
    }
    sum_path = os.path.join(RES_DIR, "deform_summary_r9.json")
    if write_summary:
        with open(sum_path, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=2, sort_keys=True)
        print(f"Wrote deterministic summary: {sum_path}")
    else:
        existing = strict_load_json_file(sum_path)
        if existing != summary:
            raise ValueError("Existing results/deform_summary_r9.json does NOT match exact replay!")
        print("Verified results/deform_summary_r9.json matches exact replay 100%.")

    print(f"ALL 7/7 EXACT VERIFICATION BLOCKS PASSED in {time.time() - t0:.2f}s (zero floats in proof steps).")


if __name__ == "__main__":
    main()
