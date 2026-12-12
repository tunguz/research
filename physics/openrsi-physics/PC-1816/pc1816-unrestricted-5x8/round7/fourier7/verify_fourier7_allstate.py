#!/usr/bin/env python3
"""Standalone exact standard-library verifier (Primary, Z[sqrt(-3)] Sylvester minors)
for the Round 7 all-state Fourier-7 optimal opposing setting theorem:

  Configuration F7 (mubF6_s6:000|001|002|003|004|005, round2 §1 / RESULTS.md L62):
    B_0 = I_3,  B_{1+b} = diag(1, 1, zeta^b) F   (b = 0..5),
    zeta = exp(i*pi/3) = (1 + sqrt(-3))/2,  omega = zeta^2 = (-1 + sqrt(-3))/2,
    F_{jk} = omega^{jk} / sqrt(3).  (7 ONBs = 21 distinct rays, 3^7 = 2,187 words.)

  Theorem (Two-Sided Exact All-State Optimum = 7):
    1. Exact Lower Bound (ALL shared two-qutrit states rho >= 0, Tr rho = 1 -- pure
       or mixed, arbitrary ancilla dimension, INCLUDING rank-deficient marginals
       G = Tr_B(rho) -- and ALL arbitrary finite complex Bob POVMs {F_{y,b}}):
         Every single Bob POVM y produces steered operators R_{y,b} = Tr_B(rho (I x F_{y,b})) >= 0
         with sum_b R_{y,b} = G. Spectral-decomposing each nonzero R_{y,b} = sum_r lam_r |u_r><u_r|
         (lam_r > 0, ||u_r|| = 1): any word w excluded by setting y has <psi_{x,w_x}|u_r> = 0 for
         some x (including zero-probability words, since <psi|G|psi>=0 => <psi|R_{y,b}|psi>=0!).
         Every nonzero u in C^3 orthogonal to >= 1 ray of F7 lies either in a unique special line
         (dim span Z(u) = 2; all 90 distinct cross products of the C(21,2)=210 ray pairs) or in a
         whole plane psi^perp (dim span Z(u) = 1; 21 rays). Thus G in cone(E(S)) where E(S) is the
         subset of the 111 generators hitting every word in S.
         Similarly, any viable state rho satisfies G in K(w) = sum_{x=0}^6 PSD(psi_{x,w_x}^perp)
         for ALL 2,187 words w (including rank-deficient G and zero-probability words, since
         <psi|G|psi> = 0 => G in PSD(psi^perp) subset K(w)!).
         Each exact dual separator (H, {(w_i, C_i, wt_i)}) certifies H in cone(F)^*,
         C_i in K(w_i)^*, wt_i > 0, and -(H + sum wt_i C_i) > 0 (STRICT 3x3 Hermitian PD over
         Z[sqrt(-3)] via exact integer Sylvester minors), ruling out EVERY nonzero G >= 0 in
         cone(F) intersect W (including rank-1 and rank-2 marginals!).
         Replaying the explicit G_72-orbital proof tree proves every single Bob POVM excludes
         weight <= max_single_bob_num out of weight_total = 14,616 = 7 * 2,088.
         In particular:
           - 6 * max_single_bob_num < 14,616  =>  min >= 7 (no 7x6 game at ANY state!),
           - when max_single_bob_num == 2,088 =>  exact fractional cover f_cov(G) >= 7 at ALL G in W!
    2. Exact Upper-Bound Witness at G = I_3/3 (maximally entangled |Phi_3>):
         Seven explicit exact Z[sqrt(-3)] Bob POVMs (one 4-outcome trine+e_2 POVM covering
         1,080 words + six 3-outcome special-line ONBs covering 722 words each) satisfy exact
         completeness sum_b F_{y,b} = I_3 and cover ALL 2,187 / 2,187 words (0 uncovered),
         simultaneously proving I_3/3 in W(F7) and exact optimum min = f_cov = 7!
    3. Exact Geometry Checks (F2-2 facet cuts + rank-<=2 diagonal states excluded).

Pure stock Python 3.9+ (stdlib only, zero shared/repo imports), ZERO floating-point arithmetic
in any proof step, rejects `-O` and `PYTHONOPTIMIZE`, rejects duplicate JSON keys / floats /
NaN / Infinity, strict `type(x) is int`, includes 30 hostile negative controls.
"""
import copy
import gzip
import itertools
import json
import math
import os
import sys
import time

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise RuntimeError("verify_fourier7_allstate.py must NOT be run with -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT = os.path.join(HERE, "certs", "cert_fourier7_allstate.json.gz")

ZERO = (0, 0)
TWO = (2, 0)
# 2 * exp(i * pi * k / 3) in Z[sqrt(-3)], represented as (a, b) <-> a + b * sqrt(-3)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))

EXPECTED_CONFIG = "mubF6_s6:000|001|002|003|004|005"
EXPECTED_SEEDS = (
    ((0, 0, 0, 0, 0, 1, 1), 93),
    ((0, 0, 0, 0, 1, 1, 1), 124),
    ((0, 0, 0, 0, 1, 1, 2), 29),
    ((0, 0, 0, 1, 0, 1, 1), 38),
)


class CertError(ValueError):
    """Raised on any certificate schema, type, arithmetic, or proof-logic failure."""


def req(cond, msg):
    if not cond:
        raise CertError(msg)


def is_exact_int(x):
    return type(x) is int


def strict_json_loads(text):
    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise CertError(f"duplicate JSON key: {k!r}")
            d[k] = v
        return d

    def no_float(s):
        raise CertError(f"floating-point literal forbidden in exact cert: {s!r}")

    def no_const(s):
        raise CertError(f"JSON constant forbidden in exact cert: {s!r}")

    return json.loads(
        text,
        object_pairs_hook=no_dups,
        parse_float=no_float,
        parse_constant=no_const,
    )


# ---------------------------------------------------------------------------
# Exact Z[sqrt(-3)] ring arithmetic: (a, b) <-> a + b * sqrt(-3)
# ---------------------------------------------------------------------------

def z_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def z_neg(x):
    return (-x[0], -x[1])


def z_cj(x):
    return (x[0], -x[1])


def z_mul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def z_norm2(x):
    return x[0] * x[0] + 3 * x[1] * x[1]


def v_dot(u, v):
    return z_add(
        z_add(z_mul(z_cj(u[0]), v[0]), z_mul(z_cj(u[1]), v[1])),
        z_mul(z_cj(u[2]), v[2]),
    )


def v_cross_conj(u, v):
    return (
        z_cj(z_sub(z_mul(u[1], v[2]), z_mul(u[2], v[1]))),
        z_cj(z_sub(z_mul(u[2], v[0]), z_mul(u[0], v[2]))),
        z_cj(z_sub(z_mul(u[0], v[1]), z_mul(u[1], v[0]))),
    )


def v_same(u, v):
    return (
        z_mul(u[0], v[1]) == z_mul(u[1], v[0])
        and z_mul(u[0], v[2]) == z_mul(u[2], v[0])
        and z_mul(u[1], v[2]) == z_mul(u[2], v[1])
    )


def v_reduce(v):
    while True:
        g = 0
        for a, b in v:
            g = math.gcd(g, math.gcd(abs(a), abs(b)))
        if g > 1:
            v = tuple((a // g, b // g) for a, b in v)
            continue
        if all(a % 3 == 0 for a, _ in v):
            v = tuple((b, -a // 3) for a, b in v)
            continue
        break
    for a, b in v:
        if a != 0 or b != 0:
            if a < 0 or (a == 0 and b < 0):
                v = tuple((-x, -y) for x, y in v)
            break
    return v


# ---------------------------------------------------------------------------
# Fast exact integer linear forms for h9 = [h00,h11,h22, r01,i01, r02,i02, r12,i12]
# representing H = [[h00, r01+i01*s3, r02+i02*s3], [..., h11, r12+i12*s3], [..., h22]]
# ---------------------------------------------------------------------------

def quad_form9(u):
    """Exact 9-int q such that u^* H u == sum_k q[k] * h9[k] for all h9 in Z^9."""
    u0, u1, u2 = u
    p01 = z_mul(z_cj(u0), u1)
    p02 = z_mul(z_cj(u0), u2)
    p12 = z_mul(z_cj(u1), u2)
    # 2 * Re((p_r + p_i*s3) * (h_r + h_i*s3)) = 2*p_r*h_r - 6*p_i*h_i
    return (
        z_norm2(u0), z_norm2(u1), z_norm2(u2),
        2 * p01[0], -6 * p01[1],
        2 * p02[0], -6 * p02[1],
        2 * p12[0], -6 * p12[1],
    )


def sesq_forms9(u, v):
    """Exact (qr, qi) 9-int tuples such that u^* H v == (qr.h9) + (qi.h9)*sqrt(-3)."""
    qr = [0] * 9
    qi = [0] * 9
    for k in range(3):
        p = z_mul(z_cj(u[k]), v[k])
        qr[k] = p[0]
        qi[k] = p[1]
    for idx, (i, j) in ((3, (0, 1)), (5, (0, 2)), (7, (1, 2))):
        # u_i^* (r + i*s3) v_j + u_j^* (r - i*s3) v_i
        p = z_mul(z_cj(u[i]), v[j])
        q = z_mul(z_cj(u[j]), v[i])
        # coeff of r: p + q
        qr[idx] = p[0] + q[0]
        qi[idx] = p[1] + q[1]
        # coeff of i: (p - q) * sqrt(-3) = (-3*(p_i - q_i), p_r - q_r)
        qr[idx + 1] = -3 * (p[1] - q[1])
        qi[idx + 1] = p[0] - q[0]
    return tuple(qr), tuple(qi)


def dot9(q, h):
    return (
        q[0]*h[0] + q[1]*h[1] + q[2]*h[2]
        + q[3]*h[3] + q[4]*h[4] + q[5]*h[5]
        + q[6]*h[6] + q[7]*h[7] + q[8]*h[8]
    )


def plane_is_psd(pf, h):
    """Exact 2x2 Hermitian PSD check on plane basis (u1, u2):
    a >= 0, d >= 0, and a*d - (br^2 + 3*bi^2) >= 0 (pure exact Python ints)."""
    q1, q2, qr, qi = pf
    a = dot9(q1, h)
    if a < 0:
        return False
    d = dot9(q2, h)
    if d < 0:
        return False
    br = dot9(qr, h)
    bi = dot9(qi, h)
    return a * d >= br * br + 3 * bi * bi


def is_strict_pd_3x3(h):
    """Exact Sylvester criterion for 3x3 Hermitian M > 0 over Z[sqrt(-3)]."""
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = h
    if h0 <= 0:
        return False
    n01 = x01 * x01 + 3 * y01 * y01
    if h0 * h1 - n01 <= 0:
        return False
    n02 = x02 * x02 + 3 * y02 * y02
    n12 = x12 * x12 + 3 * y12 * y12
    # Re((x01 + y01*s3) * (x12 + y12*s3) * (x02 - y02*s3))
    pr = x01 * x12 - 3 * y01 * y12
    pi = x01 * y12 + y01 * x12
    cross_re = pr * x02 + 3 * pi * y02
    det = h0 * (h1 * h2 - n12) - h1 * n02 - h2 * n01 + 2 * cross_re
    return det > 0


def check_h9(h, ctx):
    req(isinstance(h, list) and len(h) == 9 and all(is_exact_int(x) for x in h),
        f"{ctx}: invalid Z[sqrt(-3)] h9 vector")


# ---------------------------------------------------------------------------
# Exact geometry builder (from formula alone, zero external imports)
# ---------------------------------------------------------------------------

def build_geometry():
    # Confirm zeta = (1 + sqrt(-3))/2 is primitive 6th root of unity in (1/2)Z[sqrt(-3)]
    cur = TWO
    for k in range(6):
        req(cur == TWO_ZETA[k], f"TWO_ZETA[{k}] mismatch")
        nxt = z_mul(cur, (1, 1))
        req(nxt[0] % 2 == 0 and nxt[1] % 2 == 0, "divisibility by 2")
        cur = (nxt[0] // 2, nxt[1] // 2)
    req(cur == TWO, "zeta^6 != 1")
    req(TWO_ZETA[3] == (-2, 0) and TWO_ZETA[2] != TWO, "zeta not primitive 6th root")

    # 7 ONBs of F7: B_0 = I_3, B_{1+b} = diag(1, 1, zeta^b) F  (scaled by 2 in Z[sqrt(-3)])
    bases = [[(TWO, ZERO, ZERO), (ZERO, TWO, ZERO), (ZERO, ZERO, TWO)]]
    for b in range(6):
        bases.append([
            (TWO, TWO_ZETA[(2 * k) % 6], TWO_ZETA[(b + 4 * k) % 6])
            for k in range(3)
        ])

    # Verify exact orthonormality (uniform norm^2 within each basis) and 21 distinct rays
    for x, B in enumerate(bases):
        exp_n2 = 4 if x == 0 else 12
        for i in range(3):
            req(v_dot(B[i], B[i]) == (exp_n2, 0), f"basis {x} ray {i} norm^2")
            for j in range(i + 1, 3):
                req(v_dot(B[i], B[j]) == ZERO, f"basis {x} not orthogonal")

    rays = [bases[x][a] for x in range(7) for a in range(3)]
    for i in range(21):
        for j in range(i + 1, 21):
            req(not v_same(rays[i], rays[j]), f"duplicate ray ({i},{j})")

    # Verify all 21 rays lie in the 57-ray Eisenstein library (entries in {0} U {2*zeta^k})
    e57_vals = {ZERO} | set(TWO_ZETA)
    for r in rays:
        req(all(c in e57_vals for c in r), "ray outside E57 alphabet")

    # Exact plane bases: for orthonormal basis B_x, B_x[a]^perp = span(B_x[a+1], B_x[a+2])
    p_bases = [(bases[x][(a + 1) % 3], bases[x][(a + 2) % 3]) for x in range(7) for a in range(3)]
    for ri, (u1, u2) in enumerate(p_bases):
        req(v_dot(rays[ri], u1) == ZERO and v_dot(rays[ri], u2) == ZERO, "plane orthogonality")
        req(v_dot(u1, u2) == ZERO and not v_same(u1, u2), "plane basis independence")

    # All C(21,2) = 210 cross products -> 90 special lines (canonical first-occurrence order)
    lines = []
    for i in range(21):
        for j in range(i + 1, 21):
            c = v_reduce(v_cross_conj(rays[i], rays[j]))
            req(c != (ZERO, ZERO, ZERO), "zero cross product for distinct rays")
            req(v_dot(rays[i], c) == ZERO and v_dot(rays[j], c) == ZERO, "cross ortho")
            if not any(v_same(c, d) for d in lines):
                lines.append(c)
    req(len(lines) == 90, f"expected 90 special lines, got {len(lines)}")

    # Exact incidence histogram and double-count identity sum C(inc(l), 2) == C(21, 2) = 210
    # (proves EVERY 2-ray orthogonal complement is uniquely represented among the 90 lines!)
    inc_hist = {}
    pair_sum = 0
    line_inc = []
    for l in lines:
        inc = [ri for ri in range(21) if v_dot(rays[ri], l) == ZERO]
        k = len(inc)
        req(k >= 2, "special line incidence < 2")
        inc_hist[k] = inc_hist.get(k, 0) + 1
        pair_sum += k * (k - 1) // 2
        line_inc.append(inc)
    req(pair_sum == 210 and sorted(inc_hist.items()) == [(2, 75), (4, 12), (7, 3)],
        f"unexpected line incidence histogram: {sorted(inc_hist.items())}")

    # Words and bitmasks (2187 = 3^7)
    words = list(itertools.product(range(3), repeat=7))
    widx = {w: i for i, w in enumerate(words)}
    req(len(words) == 2187, "word count")
    ray_word = [0] * 21
    for wi, w in enumerate(words):
        bit = 1 << wi
        for x, o in enumerate(w):
            ray_word[3 * x + o] |= bit

    gen_masks = []
    for inc in line_inc:
        m = 0
        for ri in inc:
            m |= ray_word[ri]
        gen_masks.append(m)
    for ri in range(21):
        gen_masks.append(ray_word[ri])
    req(len(gen_masks) == 111, "generator count")

    # Exact monomial + conjugation symmetry group G_72 (canonical enumeration order)
    def find_ray(v):
        for i, r in enumerate(rays):
            if v_same(v, r):
                return i
        return None

    def find_line(v):
        for i, l in enumerate(lines):
            if v_same(v, l):
                return i
        return None

    grp_gp = []
    grp_img = []
    n_uni = 0
    n_anti = 0
    seen = set()
    for perm in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                diag = (TWO, TWO_ZETA[a], TWO_ZETA[b])
                for cj in (False, True):
                    def ap(v):
                        vc = tuple(z_cj(x) for x in v) if cj else v
                        vd = tuple(z_mul(diag[i], vc[i]) for i in range(3))
                        return (vd[perm[0]], vd[perm[1]], vd[perm[2]])
                    img = []
                    ok = True
                    for r in rays:
                        idx = find_ray(ap(r))
                        if idx is None:
                            ok = False
                            break
                        img.append(idx)
                    if not ok:
                        continue
                    bm = {}
                    for s, t in enumerate(img):
                        if bm.setdefault(s // 3, t // 3) != t // 3:
                            ok = False
                            break
                    if not ok or len(set(bm.values())) != 7:
                        continue
                    key = tuple(img)
                    if key in seen:
                        continue
                    seen.add(key)
                    if cj:
                        n_anti += 1
                    else:
                        n_uni += 1
                    gp = tuple(
                        [find_line(ap(l)) for l in lines] + [90 + img[p] for p in range(21)]
                    )
                    req(None not in gp and len(set(gp)) == 111, "bad generator perm")
                    grp_img.append(key)
                    grp_gp.append(gp)

    req(len(grp_gp) == 72 and n_uni == 36 and n_anti == 36,
        f"expected |G|=72 (36U+36A), got {len(grp_gp)} ({n_uni}U+{n_anti}A)")

    # Verify group closure (explicit multiplication table on 72x72) & identity & inverses
    gp_set = set(grp_gp)
    ident = tuple(range(111))
    req(ident in gp_set, "identity missing from G_72")
    for g1 in grp_gp:
        inv = [0] * 111
        for i, v in enumerate(g1):
            inv[v] = i
        req(tuple(inv) in gp_set, "inverse missing from G_72")
        for g2 in grp_gp:
            req(tuple(g1[g2[i]] for i in range(111)) in gp_set, "G_72 not closed")

    # Verify exact equivariance of line/plane incidences under all 72 symmetries
    for img, gp in zip(grp_img, grp_gp):
        for li in range(90):
            mapped_inc = sorted(img[r] for r in line_inc[li])
            req(mapped_inc == line_inc[gp[li]], "line incidence not equivariant")

    # Precompute fast 9-int quadratic / plane forms + self-test against direct formula
    line_qf = tuple(quad_form9(l) for l in lines)
    plane_pf = tuple((quad_form9(u1), quad_form9(u2)) + sesq_forms9(u1, u2) for u1, u2 in p_bases)
    # Self-test dot9(line_qf) and sesq_forms9 on a nontrivial test Hermitian matrix
    th = [11, 7, 13, 2, -3, -5, 1, 4, -2]
    tH = (
        ((11, 0), (2, -3), (-5, 1)),
        ((2, 3), (7, 0), (4, -2)),
        ((-5, -1), (4, 2), (13, 0)),
    )
    def direct_sesq(u, v):
        out = ZERO
        for i in range(3):
            row = ZERO
            for j in range(3):
                row = z_add(row, z_mul(tH[i][j], v[j]))
            out = z_add(out, z_mul(z_cj(u[i]), row))
        return out
    for li in (0, 17, 53, 89):
        ds = direct_sesq(lines[li], lines[li])
        req(ds == (dot9(line_qf[li], th), 0), "line_qf self-test failed")
    for pi in (0, 4, 13, 20):
        u1, u2 = p_bases[pi]
        q1, q2, qr, qi = plane_pf[pi]
        req(direct_sesq(u1, u1) == (dot9(q1, th), 0), "plane q1 self-test")
        req(direct_sesq(u2, u2) == (dot9(q2, th), 0), "plane q2 self-test")
        req(direct_sesq(u1, u2) == (dot9(qr, th), dot9(qi, th)), "plane sesq self-test")

    # Exact 4-orbit integer weights (mu_int / 2088, total = 14616 = 7 * 2088)
    mu_int = [0] * 2187
    seen_sup = set()
    for sw, wt in EXPECTED_SEEDS:
        orb = set()
        for img in grp_img:
            w2 = [0] * 7
            for x, o in enumerate(sw):
                t = img[3 * x + o]
                w2[t // 3] = t % 3
            orb.add(widx[tuple(w2)])
        req(not (seen_sup & orb), "overlapping weight orbits")
        seen_sup |= orb
        for wi in orb:
            mu_int[wi] = wt
    req(len(seen_sup) == 216 and sum(mu_int) == 14616, "bad weight orbit total")

    # Explicit invariance of mu_int under ALL 72 group elements
    Q = tuple(sorted(seen_sup))
    muQ = tuple(mu_int[wi] for wi in Q)
    qpos = {wi: qi for qi, wi in enumerate(Q)}
    for img in grp_img:
        for wi in Q:
            w = words[wi]
            w2 = [0] * 7
            for x, o in enumerate(w):
                t = img[3 * x + o]
                w2[t // 3] = t % 3
            wi2 = widx[tuple(w2)]
            req(wi2 in qpos and mu_int[wi2] == mu_int[wi], "mu not G_72-invariant")

    # Generator incidence bitmasks restricted to the 216-word support Q
    hitQ = []
    for g in range(111):
        gm = gen_masks[g]
        hq = 0
        for qi, wi in enumerate(Q):
            if (gm >> wi) & 1:
                hq |= 1 << qi
        hitQ.append(hq)

    return {
        "bases": bases,
        "rays": rays,
        "p_bases": p_bases,
        "lines": lines,
        "words": words,
        "widx": widx,
        "gen_masks": tuple(gen_masks),
        "grp_img": tuple(grp_img),
        "grp_gp": tuple(grp_gp),
        "line_qf": line_qf,
        "plane_pf": plane_pf,
        "mu_int": tuple(mu_int),
        "Q": Q,
        "muQ": muQ,
        "hitQ": tuple(hitQ),
    }


def perm_mask(m, gp):
    out = 0
    x = m
    while x:
        low = x & -x
        out |= 1 << gp[low.bit_length() - 1]
        x ^= low
    return out


# ---------------------------------------------------------------------------
# Exact 7-setting upper-bound witness at G = I_3/3 (simultaneously proves I_3/3 in W!)
# ---------------------------------------------------------------------------

def build_witness_7():
    """Return 7 exact Z[sqrt(-3)] rank-1 Bob POVMs as (denom, [(wt, vec), ...])
    where sum wt * |vec><vec| == denom * I_3."""
    povms = []
    # Setting 0: 4-outcome trine + e_2 POVM (1,080 words)
    #   e_2 = (0,0,2) [norm^2=4], wt=3 -> 12*|e_2><e_2|
    #   t_k = (2, -2*w^k, 0) [norm^2=8], wt=1 -> sum_{k=0}^2 |t_k><t_k| = diag(12, 12, 0)
    #   Total = 12 * I_3!
    trine = [(3, (ZERO, ZERO, TWO))]
    for k in range(3):
        trine.append((1, (TWO, z_neg(TWO_ZETA[(2 * k) % 6]), ZERO)))
    povms.append((12, trine))
    # Settings 1..3: 3 orthonormal bases containing e_0 (722 words each)
    #   e_0 = (2,0,0) [wt=2], (0, 2, +-2*zeta^c) [wt=1 each] -> sum = 8 * I_3!
    for c in range(3):
        zc = TWO_ZETA[c]
        povms.append((8, [
            (2, (TWO, ZERO, ZERO)),
            (1, (ZERO, TWO, zc)),
            (1, (ZERO, TWO, z_neg(zc))),
        ]))
    # Settings 4..6: 3 orthonormal bases containing e_1 (722 words each)
    for c in range(3):
        zc = TWO_ZETA[c]
        povms.append((8, [
            (2, (ZERO, TWO, ZERO)),
            (1, (TWO, ZERO, zc)),
            (1, (TWO, ZERO, z_neg(zc))),
        ]))
    return povms


def verify_witness_7(geom, povms):
    bases = geom["bases"]
    words = geom["words"]
    mu_int = geom["mu_int"]
    req(len(povms) == 7, f"expected 7 witness POVMs, got {len(povms)}")
    covered_all = 0
    sup_mult = {wi: 0 for wi in geom["Q"]}
    sizes = []
    weights = []
    for yi, (den, effs) in enumerate(povms):
        req(is_exact_int(den) and den > 0 and len(effs) >= 2, f"POVM {yi} bad header")
        # Exact completeness sum_b wt_b * |v_b><v_b| == den * I_3 over Z[sqrt(-3)]
        smat = [[ZERO] * 3 for _ in range(3)]
        vecs = []
        for wt, v in effs:
            req(is_exact_int(wt) and wt > 0 and len(v) == 3 and v != (ZERO, ZERO, ZERO),
                f"POVM {yi} bad effect")
            vecs.append(v)
            for r in range(3):
                for c in range(3):
                    term = z_mul(v[r], z_cj(v[c]))
                    smat[r][c] = z_add(smat[r][c], (wt * term[0], wt * term[1]))
        exp = [[(den, 0) if r == c else ZERO for c in range(3)] for r in range(3)]
        req(smat == exp, f"POVM {yi} fails exact completeness")
        # For the 6 projective settings (len==3), also assert mutual orthogonality
        if len(vecs) == 3:
            for i in range(3):
                for j in range(i + 1, 3):
                    req(v_dot(vecs[i], vecs[j]) == ZERO, f"POVM {yi} basis not orthogonal")
        # Exact excluded word set (every effect v_b orthogonal to at least one ray of word w).
        # At |Phi_3> = (1/sqrt(3)) sum |j,j>, putting F_{y,b} = (wt_b/den)*|v_b^*><v_b^*| = ((wt_b/den)|v_b><v_b|)^T
        # gives Tr(|Phi_3><Phi_3| (|a><a| x F_{y,b})) = (wt_b/(3*den)) |<a|v_b>|^2, zero iff <a|v_b> == 0.
        cov_y = 0
        cnt_y = 0
        wt_y = 0
        for wi, w in enumerate(words):
            ok = True
            for v in vecs:
                if not any(v_dot(bases[x][w[x]], v) == ZERO for x in range(7)):
                    ok = False
                    break
            if ok:
                cov_y |= 1 << wi
                cnt_y += 1
                wt_y += mu_int[wi]
                if wi in sup_mult:
                    sup_mult[wi] += 1
        covered_all |= cov_y
        sizes.append(cnt_y)
        weights.append(wt_y)
    req(covered_all == (1 << 2187) - 1,
        f"witness leaves {2187 - bin(covered_all).count('1')} / 2187 words uncovered")
    # Complementary slackness: every one of the 216 support words is covered by EXACTLY 1 witness POVM!
    req(all(v == 1 for v in sup_mult.values()), "support words not partitioned disjointly")
    return sizes, weights


# ---------------------------------------------------------------------------
# Bonus exact F2-2 & H_top facet cuts + boundary / rank-<=2 state controls
# ---------------------------------------------------------------------------

def verify_f2_2_facets_and_rank_controls(geom, cert):
    """Verify:
      (a) 6 exact F2-2 traceless facet cuts (orbit of 2*[[-1, zeta, 0],[zeta*,0,0],[0,0,1]])
          => G_{22} - G_{00} >= |G_{01}|, G_{22} - G_{11} >= |G_{01}| => G_{22} >= 1/3 on W
          (0-indexed; equality only if G_{00} = G_{11} = G_{22} = 1/3 and G_{01} = 0).
      (b) 12 exact small-integer H_top facet cuts (orbit of [[4,0,0],[0,0,-2*sqrt(-3)],[0,2*sqrt(-3),-3]])
          => 4 G_{00} - 3 G_{22} >= 6 |G_{12}| and 4 G_{11} - 3 G_{22} >= 6 |G_{02}|
          => G_{22} <= 2/5 (equality forces G_{00}=G_{11}=3/10, G_{02}=G_{12}=0!),
             G_{00}, G_{11} in [1/4, 4/11], and lambda_min(G) >= 1/18 by Gershgorin!
      (c) All 4 exact diagonal boundary points (I_3/3, diag(3,3,4)/10, diag(4,3,4)/11,
          diag(3,4,4)/11) satisfy Tr(C_i G) >= 0 for ALL verified cert word_cuts;
          2 nearby exterior points and all 6 diagonal rank-<=2 states are strictly excluded.
    """
    plane_pf = geom["plane_pf"]
    facets_bot = [
        ((0, 1, 1, 1, 1, 1, 1), [-2, 0, 2, 1, 1, 0, 0, 0, 0]),
        ((0, 2, 2, 2, 2, 2, 2), [-2, 0, 2, 1, -1, 0, 0, 0, 0]),
        ((0, 0, 0, 0, 0, 0, 0), [-2, 0, 2, -2, 0, 0, 0, 0, 0]),
        ((1, 1, 1, 1, 1, 1, 1), [0, -2, 2, 1, 1, 0, 0, 0, 0]),
        ((1, 2, 2, 2, 2, 2, 2), [0, -2, 2, 1, -1, 0, 0, 0, 0]),
        ((1, 0, 0, 0, 0, 0, 0), [0, -2, 2, -2, 0, 0, 0, 0, 0]),
    ]
    for w, h9 in facets_bot:
        req(h9[0] + h9[1] + h9[2] == 0, "F2-2 facet must be traceless (tight at I_3/3)")
        for x in range(7):
            req(plane_is_psd(plane_pf[3 * x + w[x]], h9), f"F2-2 facet {w} failed plane {x}")

    facets_top = [
        ((2, 1, 0, 0, 2, 2, 1), [4, 0, -3, 0, 0, 0, 0, 0, 2]),
        ((2, 2, 2, 1, 1, 0, 0), [4, 0, -3, 0, 0, 0, 0, 0, -2]),
        ((2, 1, 1, 0, 0, 2, 2), [4, 0, -3, 0, 0, 0, 0, 3, 1]),
        ((2, 2, 1, 1, 0, 0, 2), [4, 0, -3, 0, 0, 0, 0, 3, -1]),
        ((2, 0, 0, 2, 2, 1, 1), [4, 0, -3, 0, 0, 0, 0, -3, 1]),
        ((2, 0, 2, 2, 1, 1, 0), [4, 0, -3, 0, 0, 0, 0, -3, -1]),
        ((2, 2, 0, 0, 1, 1, 2), [0, 4, -3, 0, 0, 0, 2, 0, 0]),
        ((2, 1, 1, 2, 2, 0, 0), [0, 4, -3, 0, 0, 0, -2, 0, 0]),
        ((2, 2, 2, 0, 0, 1, 1), [0, 4, -3, 0, 0, 3, 1, 0, 0]),
        ((2, 1, 2, 2, 0, 0, 1), [0, 4, -3, 0, 0, 3, -1, 0, 0]),
        ((2, 0, 0, 1, 1, 2, 2), [0, 4, -3, 0, 0, -3, 1, 0, 0]),
        ((2, 0, 1, 1, 2, 2, 0), [0, 4, -3, 0, 0, -3, -1, 0, 0]),
    ]
    for w, h9 in facets_top:
        req(3 * h9[0] + 3 * h9[1] + 4 * h9[2] == 0, "H_top facet must be tight at diag(3,3,4)/10")
        for x in range(7):
            req(plane_is_psd(plane_pf[3 * x + w[x]], h9), f"H_top facet {w} failed plane {x}")

    wcuts = cert["word_cuts"]
    for g0, g1, g2 in ((1, 1, 1), (3, 3, 4), (4, 3, 4), (3, 4, 4)):
        req(all(h[0]*g0 + h[1]*g1 + h[2]*g2 >= 0 for _, h in wcuts),
            f"known W boundary point {(g0,g1,g2)} violated a word_cut")
    for g0, g1, g2 in ((299, 299, 402), (34, 34, 32)):
        req(any(h[0]*g0 + h[1]*g1 + h[2]*g2 < 0 for _, h in wcuts),
            f"exterior point {(g0,g1,g2)} not excluded by word_cuts")
    diag_states = [
        (1, 0, 0), (0, 1, 0), (0, 0, 1),
        (1, 1, 0), (1, 0, 1), (0, 1, 1),
    ]
    for g0, g1, g2 in diag_states:
        req(any(h[0]*g0 + h[1]*g1 + h[2]*g2 < 0 for _, h in wcuts),
            f"diagonal rank<=2 state {(g0,g1,g2)} not separated by word_cuts")
    return len(facets_bot), len(facets_top), len(diag_states)


# ---------------------------------------------------------------------------
# Certificate verifier
# ---------------------------------------------------------------------------

def verify_cert(geom, cert):
    req(isinstance(cert, dict), "cert must be a JSON object")
    exp_keys = {
        "kind", "config_name", "mode", "weight_den", "weight_total",
        "tau_num", "max_single_bob_num", "k_excluded", "orbit_seeds",
        "word_cuts", "separators", "tree",
    }
    req(set(cert.keys()) == exp_keys, f"bad cert keys: {sorted(cert.keys())}")
    req(cert["kind"] == "fourier7_allstate_exact_zsqrt3", f"bad kind: {cert['kind']!r}")
    req(cert["config_name"] == EXPECTED_CONFIG, f"bad config_name: {cert['config_name']!r}")
    req(cert["mode"] in ("tau1", "status", "dist"), f"bad mode: {cert['mode']!r}")

    for k in ("weight_den", "weight_total", "tau_num", "max_single_bob_num", "k_excluded"):
        req(is_exact_int(cert[k]), f"{k} must be exact int")
    req(cert["weight_den"] == 2088, "weight_den must be 2088")
    req(cert["weight_total"] == 14616, "weight_total must be 14616")
    req(cert["k_excluded"] == 6, "k_excluded must be 6 (for 7x6 exclusion)")
    tau_num = cert["tau_num"]
    max_bob = cert["max_single_bob_num"]
    req(tau_num >= 1 and max_bob == tau_num - 1, "max_single_bob_num != tau_num - 1")
    req(cert["k_excluded"] * max_bob < cert["weight_total"],
        f"does not exclude K={cert['k_excluded']}: {cert['k_excluded']}*{max_bob} >= {cert['weight_total']}")

    # Verify orbit_seeds matches EXPECTED_SEEDS strictly
    os_raw = cert["orbit_seeds"]
    req(isinstance(os_raw, list) and len(os_raw) == 4, "bad orbit_seeds length")
    parsed_seeds = []
    for item in os_raw:
        req(isinstance(item, list) and len(item) == 2, "bad orbit_seed item")
        sw, wt = item
        req(isinstance(sw, list) and len(sw) == 7 and all(is_exact_int(v) and 0 <= v < 3 for v in sw),
            "bad orbit seed word")
        req(is_exact_int(wt) and wt > 0, "bad orbit seed weight")
        parsed_seeds.append((tuple(sw), wt))
    req(tuple(parsed_seeds) == EXPECTED_SEEDS, "orbit_seeds mismatch")

    # 1. Verify every single-word cut C_i in K(w_i)^*
    words = geom["words"]
    plane_pf = geom["plane_pf"]
    line_qf = geom["line_qf"]
    wcuts_raw = cert["word_cuts"]
    req(isinstance(wcuts_raw, list) and len(wcuts_raw) > 0, "word_cuts must be non-empty list")
    wcuts_h = []
    for cid, entry in enumerate(wcuts_raw):
        req(isinstance(entry, list) and len(entry) == 2, f"word_cut {cid} len != 2")
        wi, h9 = entry
        req(is_exact_int(wi) and 0 <= wi < 2187, f"word_cut {cid} bad word index {wi!r}")
        check_h9(h9, f"word_cut {cid}")
        w = words[wi]
        for x in range(7):
            req(plane_is_psd(plane_pf[3 * x + w[x]], h9),
                f"word_cut {cid} (word {wi}) not PSD on basis {x} plane")
        wcuts_h.append(h9)
    n_cuts = len(wcuts_h)

    # 2. Verify every cone separator: H in cone(F)^*, wt_i > 0, -(H + sum wt_i C_i) > 0
    seps_raw = cert["separators"]
    req(isinstance(seps_raw, list) and len(seps_raw) > 0, "separators must be non-empty list")
    sep_masks = []
    used_cuts = set()
    for sid, entry in enumerate(seps_raw):
        req(isinstance(entry, list) and len(entry) == 3, f"separator {sid} len != 3")
        glist, h_cone, comb = entry
        req(isinstance(glist, list) and len(glist) > 0, f"separator {sid} empty glist")
        prev_g = -1
        fmask = 0
        for g in glist:
            req(is_exact_int(g) and 0 <= g < 111 and g > prev_g,
                f"separator {sid} bad/unsorted generator {g!r}")
            prev_g = g
            fmask |= 1 << g
        check_h9(h_cone, f"separator {sid} h_cone")
        # H in cone(F)^*
        for g in glist:
            if g < 90:
                req(dot9(line_qf[g], h_cone) >= 0,
                    f"separator {sid} h_cone negative on line {g}")
            else:
                req(plane_is_psd(plane_pf[g - 90], h_cone),
                    f"separator {sid} h_cone not PSD on plane {g - 90}")
        # Conic combination of verified single-word cuts
        req(isinstance(comb, list) and len(comb) > 0, f"separator {sid} empty cut combination")
        tot = list(h_cone)
        prev_c = -1
        for pair in comb:
            req(isinstance(pair, list) and len(pair) == 2, f"separator {sid} bad comb pair")
            cid, wt = pair
            req(is_exact_int(cid) and 0 <= cid < n_cuts and cid > prev_c,
                f"separator {sid} bad/unsorted cut id {cid!r}")
            req(is_exact_int(wt) and wt > 0, f"separator {sid} non-positive cut weight {wt!r}")
            prev_c = cid
            used_cuts.add(cid)
            ch = wcuts_h[cid]
            for j in range(9):
                tot[j] += wt * ch[j]
        # STRICT 3x3 Hermitian positive definiteness of -(H + sum wt_i C_i) > 0
        # Rules out EVERY nonzero G >= 0 (pure, mixed, AND rank-1 / rank-2 marginals!).
        req(is_strict_pd_3x3([-x for x in tot]),
            f"separator {sid} fails strict 3x3 PD of -(H + sum wt_i C_i)")
        sep_masks.append(fmask)
    n_seps = len(sep_masks)

    # 3. Verify explicit G_72-orbital proof tree iteratively (zero recursion limit!)
    grp_gp = geom["grp_gp"]
    hitQ = geom["hitQ"]
    muQ = geom["muQ"]
    ALL_G = (1 << 111) - 1
    ALL_Q = (1 << 216) - 1

    def weight_q(qmask):
        s = 0
        x = qmask
        while x:
            low = x & -x
            s += muQ[low.bit_length() - 1]
            x ^= low
        return s

    perm_cache = {}
    def get_sym_sep(sid, sym):
        req(is_exact_int(sid) and 0 <= sid < n_seps, f"bad separator id {sid!r}")
        req(is_exact_int(sym) and 0 <= sym < 72, f"bad symmetry id {sym!r}")
        key = (sid, sym)
        res = perm_cache.get(key)
        if res is None:
            res = perm_mask(sep_masks[sid], grp_gp[sym])
            perm_cache[key] = res
        return res

    counts = {"W": 0, "C": 0, "F": 0, "B": 0}
    max_w_pruned = 0
    max_depth = 0
    used_seps = set()
    stack = [(cert["tree"], 0, 0, tuple(range(72)), ALL_Q, 0)]
    while stack:
        nd, K, X, H, TK, depth = stack.pop()
        if depth > max_depth:
            max_depth = depth
        req((K & X) == 0 and len(H) >= 1, "disjointness/subgroup invariant broken")
        req(isinstance(nd, list) and len(nd) >= 1 and type(nd[0]) is str, "malformed tree node")
        tag = nd[0]
        E = ALL_G & ~X
        if tag == "W":
            req(len(nd) == 1, "W-node must have length 1")
            wval = weight_q(TK)
            req(wval < tau_num, f"W-leaf invalid: weight {wval} >= tau_num {tau_num}")
            if wval > max_w_pruned:
                max_w_pruned = wval
            counts["W"] += 1
        elif tag == "C":
            req(len(nd) == 3, "C-node must have length 3")
            sid, sym = nd[1], nd[2]
            pm = get_sym_sep(sid, sym)
            req((E & ~pm) == 0, f"C-leaf invalid: E not subset of sym_{sym}(sep_{sid})")
            used_seps.add(sid)
            counts["C"] += 1
        elif tag == "F":
            req(len(nd) == 5, "F-node must have length 5")
            g, sid, sym, child = nd[1], nd[2], nd[3], nd[4]
            req(is_exact_int(g) and 0 <= g < 111, f"F-node bad generator {g!r}")
            req(((E & ~K) >> g) & 1, f"F-node generator {g} not in E \\ K")
            pm = get_sym_sep(sid, sym)
            req(((E & ~(1 << g)) & ~pm) == 0,
                f"F-node invalid: E \\ {{{g}}} not subset of sym_{sym}(sep_{sid})")
            used_seps.add(sid)
            # Since H stabilizes E, W, and cone(.), every g2 in orbit(g, H) is forced into E'!
            Kn = K
            TKn = TK
            for h in H:
                g2 = grp_gp[h][g]
                req((E >> g2) & 1, "H failed to preserve E")
                if not ((Kn >> g2) & 1):
                    Kn |= 1 << g2
                    TKn &= hitQ[g2]
            counts["F"] += 1
            stack.append((child, Kn, X, H, TKn, depth + 1))
        elif tag == "B":
            req(len(nd) == 4, "B-node must have length 4")
            g, left, right = nd[1], nd[2], nd[3]
            req(is_exact_int(g) and 0 <= g < 111, f"B-node bad generator {g!r}")
            req(((E & ~K) >> g) & 1, f"B-node generator {g} not in E \\ K")
            # Left child: g in E', stabilizer shrinks to Stab_H(g) (stabilizes K u {g} and X setwise)
            Hg = tuple(h for h in H if grp_gp[h][g] == g)
            req(len(Hg) >= 1 and len(H) % len(Hg) == 0, "orbit-stabilizer check failed")
            # Right child: orbit(g, H) disjoint from E', H still stabilizes X u orbit(g, H) setwise
            Xr = X
            orb_sz = 0
            for h in H:
                g2 = grp_gp[h][g]
                req(((E & ~K) >> g2) & 1, "H failed to preserve E \\ K")
                if not ((Xr >> g2) & 1):
                    Xr |= 1 << g2
                    orb_sz += 1
            req(orb_sz * len(Hg) == len(H), "exact orbit-stabilizer theorem check")
            counts["B"] += 1
            stack.append((right, K, Xr, H, TK, depth + 1))
            stack.append((left, K | (1 << g), X, Hg, TK & hitQ[g], depth + 1))
        else:
            raise CertError(f"unknown tree node tag: {tag!r}")

    return {
        "mode": cert["mode"],
        "tau_num": tau_num,
        "max_single_bob_num": max_bob,
        "weight_den": cert["weight_den"],
        "weight_total": cert["weight_total"],
        "n_word_cuts": n_cuts,
        "used_word_cuts": len(used_cuts),
        "n_separators": n_seps,
        "used_separators": len(used_seps),
        "counts": counts,
        "max_w_pruned": max_w_pruned,
        "max_depth": max_depth,
    }


# ---------------------------------------------------------------------------
# 30 Hostile negative controls (tamper / schema / type / logic / witness)
# ---------------------------------------------------------------------------

def run_negative_controls(geom, cert, povms):
    passed = 0

    def must_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except CertError:
            passed += 1
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {label}")

    # Compact 1-cut/1-sep mini-cert for fast schema/arithmetic checks
    # Pick a separator that uses a plane if available, and one using lines
    plane_sid = 0
    for i, (gl, _, _) in enumerate(cert["separators"]):
        if any(g >= 90 for g in gl):
            plane_sid = i
            break
    line_sid = 0
    for i, (gl, _, _) in enumerate(cert["separators"]):
        if any(g < 90 for g in gl):
            line_sid = i
            break

    def mini_with_sep(sid):
        gl, hc, cb = cert["separators"][sid]
        new_cuts = []
        new_cb = []
        for k, (cid, wt) in enumerate(cb):
            new_cuts.append(copy.deepcopy(cert["word_cuts"][cid]))
            new_cb.append([k, wt])
        return {
            "kind": cert["kind"],
            "config_name": cert["config_name"],
            "mode": cert["mode"],
            "weight_den": cert["weight_den"],
            "weight_total": cert["weight_total"],
            "tau_num": cert["tau_num"],
            "max_single_bob_num": cert["max_single_bob_num"],
            "k_excluded": cert["k_excluded"],
            "orbit_seeds": copy.deepcopy(cert["orbit_seeds"]),
            "word_cuts": new_cuts,
            "separators": [[list(gl), list(hc), new_cb]],
            "tree": ["W"],  # note: rejected on weight unless caught earlier!
        }

    # NC1: duplicate JSON key rejected
    must_fail("dup JSON key", lambda: strict_json_loads('{"a": 1, "a": 2}'))
    # NC2: floating-point literal in JSON rejected
    must_fail("float JSON literal", lambda: strict_json_loads('{"a": 1.0}'))
    # NC3: NaN / Infinity JSON constant rejected
    must_fail("NaN JSON literal", lambda: strict_json_loads('{"a": NaN}'))
    # NC4: wrong kind tag
    m = mini_with_sep(line_sid); m["kind"] = "wrong_kind"
    must_fail("wrong kind", lambda: verify_cert(geom, m))
    # NC5: wrong config_name
    m = mini_with_sep(line_sid); m["config_name"] = "mubF6_s6:000|001|002|003|004|006"
    must_fail("wrong config_name", lambda: verify_cert(geom, m))
    # NC6: extra top-level key
    m = mini_with_sep(line_sid); m["extra"] = 1
    must_fail("extra top key", lambda: verify_cert(geom, m))
    # NC7: missing top-level key
    m = mini_with_sep(line_sid); del m["mode"]
    must_fail("missing top key", lambda: verify_cert(geom, m))
    # NC8: k_excluded = 7 cannot be excluded (7 * 2088 >= 14616)
    m = mini_with_sep(line_sid); m["k_excluded"] = 7
    must_fail("k_excluded=7", lambda: verify_cert(geom, m))
    # NC9: inconsistent max_single_bob_num != tau_num - 1
    m = mini_with_sep(line_sid); m["max_single_bob_num"] -= 1
    must_fail("max_bob mismatch", lambda: verify_cert(geom, m))
    # NC10: tampered tau_num violating 6 * max_bob < 14616 (tau=2437 => 6*2436 = 14616)
    m = mini_with_sep(line_sid); m["tau_num"] = 2437; m["max_single_bob_num"] = 2436
    must_fail("tau=2437 breaks K=6", lambda: verify_cert(geom, m))
    # NC11: tampered orbit_seeds weight
    m = mini_with_sep(line_sid); m["orbit_seeds"][0][1] = 94
    must_fail("tampered orbit_seed", lambda: verify_cert(geom, m))
    # NC12: bool injection in word_cut h9
    m = mini_with_sep(line_sid); m["word_cuts"][0][1][0] = True
    must_fail("bool in word_cut h9", lambda: verify_cert(geom, m))
    # NC13: float injection in word_cut h9
    m = mini_with_sep(line_sid); m["word_cuts"][0][1][0] = float(m["word_cuts"][0][1][0])
    must_fail("float in word_cut h9", lambda: verify_cert(geom, m))
    # NC14: None injection in cut weight
    m = mini_with_sep(line_sid); m["separators"][0][2][0][1] = None
    must_fail("None cut weight", lambda: verify_cert(geom, m))
    # NC15: out-of-range word index 2187 in word_cut
    m = mini_with_sep(line_sid); m["word_cuts"][0][0] = 2187
    must_fail("word index 2187", lambda: verify_cert(geom, m))
    # NC16: tampered word_cut breaking PSD on its word's planes
    m = mini_with_sep(line_sid); m["word_cuts"][0][1][0] -= 10**12; m["word_cuts"][0][1][1] -= 10**12; m["word_cuts"][0][1][2] -= 10**12
    must_fail("non-PSD word_cut", lambda: verify_cert(geom, m))
    # NC17: unsorted/duplicate generator list in separator
    m = mini_with_sep(line_sid); m["separators"][0][0] = [m["separators"][0][0][0], m["separators"][0][0][0]]
    must_fail("duplicate generator in glist", lambda: verify_cert(geom, m))
    # NC18: tampered h_cone breaking line positivity
    m = mini_with_sep(line_sid); m["separators"][0][1][0] -= 10**15; m["separators"][0][1][1] -= 10**15; m["separators"][0][1][2] -= 10**15
    must_fail("h_cone negative on line", lambda: verify_cert(geom, m))
    # NC19: tampered h_cone breaking plane PSD
    m = mini_with_sep(plane_sid); m["separators"][0][1][0] -= 10**15; m["separators"][0][1][1] -= 10**15; m["separators"][0][1][2] -= 10**15
    must_fail("h_cone non-PSD on plane", lambda: verify_cert(geom, m))
    # NC20: zero cut weight wt = 0
    m = mini_with_sep(line_sid); m["separators"][0][2][0][1] = 0
    must_fail("zero cut weight", lambda: verify_cert(geom, m))
    # NC21: negative cut weight wt = -1
    m = mini_with_sep(line_sid); m["separators"][0][2][0][1] = -1
    must_fail("negative cut weight", lambda: verify_cert(geom, m))
    # NC22: tampered h_cone breaking strict -(H + sum wt*C) > 0
    m = mini_with_sep(line_sid); m["separators"][0][1][0] += 10**18; m["separators"][0][1][1] += 10**18; m["separators"][0][1][2] += 10**18
    must_fail("broken strict 3x3 PD", lambda: verify_cert(geom, m))
    # NC23: invalid root W-leaf (weight 14616 >= tau_num)
    m = mini_with_sep(line_sid); m["tree"] = ["W"]
    must_fail("invalid root W-leaf", lambda: verify_cert(geom, m))
    # NC24: invalid root C-leaf (full ALL_G not subset of any separator)
    m = mini_with_sep(line_sid); m["tree"] = ["C", 0, 0]
    must_fail("invalid root C-leaf", lambda: verify_cert(geom, m))
    # NC25: unknown tree tag "Q"
    m = mini_with_sep(line_sid); m["tree"] = ["Q"]
    must_fail("unknown tree tag", lambda: verify_cert(geom, m))
    # NC26: F-node invalid forcing on full root
    m = mini_with_sep(line_sid); m["tree"] = ["F", 0, 0, 0, ["W"]]
    must_fail("invalid root F-node", lambda: verify_cert(geom, m))
    # NC27: duplicate generator branching (g forced into K then branched again)
    m = mini_with_sep(line_sid); m["tree"] = ["B", 0, ["B", 0, ["W"], ["W"]], ["W"]]
    must_fail("re-branch on g in K", lambda: verify_cert(geom, m))
    # NC28: witness with 6 POVMs (dropping 1) fails to cover all 2,187 words
    must_fail("6-POVM witness fails", lambda: verify_witness_7(geom, povms[:6]))
    # NC29: witness completeness tamper (replacing effect weight 3 -> 2)
    p_bad = copy.deepcopy(povms)
    den0, e0 = p_bad[0]
    e0[0] = (2, e0[0][1])
    must_fail("tampered witness completeness", lambda: verify_witness_7(geom, p_bad))
    # NC30: rank-deficient zero-determinant 3x3 Hermitian matrix rejected by is_strict_pd_3x3
    must_fail("zero-det 3x3 PD rejected", lambda: req(is_strict_pd_3x3([1, 1, 0, 0, 0, 0, 0, 0, 0]), "rank 2"))

    return passed


def main():
    t0 = time.time()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT
    geom = build_geometry()
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = strict_json_loads(f.read())
    info = verify_cert(geom, cert)
    povms = build_witness_7()
    w_sizes, w_weights = verify_witness_7(geom, povms)
    n_bot, n_top, n_diag = verify_f2_2_facets_and_rank_controls(geom, cert)
    nc = run_negative_controls(geom, cert, povms)
    dt = time.time() - t0
    c = info["counts"]
    fcov_str = (
        "EXACT f_cov(G) >= 7 (14616/2088 = 7)"
        if info["max_single_bob_num"] == 2088
        else f"f_cov(G) >= {info['weight_total']}/{info['max_single_bob_num']}"
    )
    print(f"PASS: verify_fourier7_allstate.py ({dt:.2f}s) [Z[sqrt(-3)] exact Sylvester minors]")
    print(f"  [Config]  {EXPECTED_CONFIG}: 7 ONBs, 21 distinct E57 rays, 90 lines + 21 planes = 111 gens, |G|=72 (36U+36A)")
    print(f"  [Lower]   mode={info['mode']}, total={info['weight_total']}/{info['weight_den']}=7, tau={info['tau_num']}/{info['weight_den']}, max_1bob<={info['max_single_bob_num']}/{info['weight_den']} ({fcov_str}, 6*{info['max_single_bob_num']}={6*info['max_single_bob_num']}<{info['weight_total']})")
    print(f"  [Cert]    word_cuts={info['n_word_cuts']} (used={info['used_word_cuts']}), separators={info['n_separators']} (used={info['used_separators']})")
    print(f"  [Tree]    W={c['W']} C={c['C']} F={c['F']} B={c['B']} max_d={info['max_depth']} max_w_pruned={info['max_w_pruned']}/{info['weight_den']}")
    print(f"  [Upper]   7 exact Z[sqrt(-3)] POVMs at I_3/3 cover 2187/2187 (0 uncovered, 216 support mult == 1); sizes={w_sizes}, weights={w_weights}")
    print(f"  [Geom]    {n_bot}/6 F2-2 (G_33>=1/3) + {n_top}/12 H_top (G_33<=2/5, lam_min>=1/18) exact facets; 4/4 boundary pts OK; 2/2 ext + {n_diag}/6 rank<=2 excluded")
    print(f"  [NegCtrl] {nc}/30 hostile negative controls rejected as expected")


if __name__ == "__main__":
    main()
