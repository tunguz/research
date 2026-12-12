#!/usr/bin/env python3
"""Independent zero-shared-import exact verifier (Eisenstein ring Z[omega] / Q(omega)
with explicit Fraction LDL^dagger factorization -- forward AND reverse orderings!)
for the Round 7 all-state Fourier-7 optimal opposing setting certificate.

Completely independent from verify_fourier7_allstate.py:
  - Uses Eisenstein basis Z[omega] where omega = (-1 + i*sqrt(3))/2, omega^2 = -1 - omega,
    zeta = exp(i*pi/3) = 1 + omega = -omega^2, and exact ring embedding
      a + b * sqrt(-3)  |-->  (a + b) + (2*b) * omega   (since sqrt(-3) = 1 + 2*omega!).
  - Checks ALL 2x2 Hermitian plane restrictions AND ALL 3x3 strict PD matrices
    -(H + sum wt_i C_i) > 0 via explicit rational Q(omega) LDL^dagger factorization
    (BOTH forward (0,1,2) and reverse (2,1,0) pivot orderings on every 3x3 matrix!).
  - Rebuilds F7, 90 special lines (reducing out Eisenstein prime 1 - omega), 21 planes,
    72-element monomial+conjugation symmetry group, 4-orbit weights, explicit proof tree,
    and 7-setting exact Z[omega] cover at G = I_3/3 from scratch.

Pure stock Python 3.9+ (stdlib only), zero floating-point arithmetic in any proof step,
rejects `-O` and `PYTHONOPTIMIZE`.
"""
from fractions import Fraction
import gzip
import itertools
import json
import math
import os
import sys
import time

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise RuntimeError("independent_verify_fourier7_zw.py must NOT be run with -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT = os.path.join(HERE, "certs", "cert_fourier7_allstate.json.gz")


class AuditError(ValueError):
    pass


def chk(cond, msg):
    if not cond:
        raise AuditError(msg)


def strict_load(text):
    def hook(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise AuditError(f"dup key {k!r}")
            d[k] = v
        return d

    def bad(s):
        raise AuditError(f"forbidden float/const {s!r}")

    return json.loads(text, object_pairs_hook=hook, parse_float=bad, parse_constant=bad)


# ---------------------------------------------------------------------------
# Eisenstein ring Z[omega]: (a, b) <-> a + b * omega,  omega^2 + omega + 1 = 0
# ---------------------------------------------------------------------------

E0 = (0, 0)
E1 = (1, 0)
EW = (0, 1)
EW2 = (-1, -1)
EZ = (1, 1)  # zeta = 1 + omega = exp(i*pi/3)


def e_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def e_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def e_neg(x):
    return (-x[0], -x[1])


def e_cj(x):
    # conj(a + b*w) = a + b*(-1-w) = (a - b) - b*w
    return (x[0] - x[1], -x[1])


def e_mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def e_norm2(x):
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def e_is_real(x):
    return x[1] == 0


def s3_to_e(a, b):
    """Exact ring homomorphism Z[sqrt(-3)] -> Z[omega]: a + b*sqrt(-3) = (a+b) + 2b*omega."""
    return (a + b, 2 * b)


def ev_dot(u, v):
    return e_add(
        e_add(e_mul(e_cj(u[0]), v[0]), e_mul(e_cj(u[1]), v[1])),
        e_mul(e_cj(u[2]), v[2]),
    )


def ev_cross_cj(u, v):
    return (
        e_cj(e_sub(e_mul(u[1], v[2]), e_mul(u[2], v[1]))),
        e_cj(e_sub(e_mul(u[2], v[0]), e_mul(u[0], v[2]))),
        e_cj(e_sub(e_mul(u[0], v[1]), e_mul(u[1], v[0]))),
    )


def ev_same(u, v):
    return (
        e_mul(u[0], v[1]) == e_mul(u[1], v[0])
        and e_mul(u[0], v[2]) == e_mul(u[2], v[0])
        and e_mul(u[1], v[2]) == e_mul(u[2], v[1])
    )


def ev_reduce(v):
    while True:
        g = 0
        for a, b in v:
            g = math.gcd(g, math.gcd(abs(a), abs(b)))
        if g > 1:
            v = tuple((a // g, b // g) for a, b in v)
            continue
        # Divide by Eisenstein prime (1 - w): 1/(1-w) = (2 + w)/3
        q = [e_mul(x, (2, 1)) for x in v]
        if all(x[0] % 3 == 0 and x[1] % 3 == 0 for x in q):
            v = tuple((x[0] // 3, x[1] // 3) for x in q)
            continue
        break
    return v


# ---------------------------------------------------------------------------
# Explicit Q(omega) Fraction LDL^dagger checks for 2x2 PSD and 3x3 strict PD
# ---------------------------------------------------------------------------

def h9_to_emat(h9):
    chk(isinstance(h9, list) and len(h9) == 9 and all(type(x) is int for x in h9), "bad h9")
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = h9
    e01 = s3_to_e(x01, y01)
    e02 = s3_to_e(x02, y02)
    e12 = s3_to_e(x12, y12)
    return (
        ((h0, 0), e01, e02),
        (e_cj(e01), (h1, 0), e12),
        (e_cj(e02), e_cj(e12), (h2, 0)),
    )


def emat_sesq(M, u, v):
    s = E0
    for i in range(3):
        uc = e_cj(u[i])
        if uc == E0:
            continue
        r = E0
        for j in range(3):
            if v[j] != E0:
                r = e_add(r, e_mul(M[i][j], v[j]))
        s = e_add(s, e_mul(uc, r))
    return s


def ldl_2x2_psd_zw(M, u1, u2):
    """Explicit Q(omega) LDL^dagger PSD check on 2x2 Hermitian Gram block [[a, b], [b^*, d]]."""
    a_e = emat_sesq(M, u1, u1)
    d_e = emat_sesq(M, u2, u2)
    chk(e_is_real(a_e) and e_is_real(d_e), "non-real Hermitian diagonal")
    a = Fraction(a_e[0])
    d = Fraction(d_e[0])
    b = emat_sesq(M, u1, u2)
    bn2 = Fraction(e_norm2(b))
    if a < 0 or d < 0:
        return False
    if a == 0:
        return bn2 == 0
    # Pivot d0 = a > 0, L_{10} = b^* / a, Schur complement d1 = d - |b|^2 / a >= 0
    return d - bn2 / a >= 0


def ldl_3x3_strict_pd_qw(M, order):
    """Explicit Q(omega) Fraction LDL^dagger strict PD check in given pivot ordering."""
    P = [[(Fraction(M[r][c][0]), Fraction(M[r][c][1])) for c in order] for r in order]

    def q_cj(z): return (z[0] - z[1], -z[1])
    def q_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def q_mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    def q_n2(z): return z[0]*z[0] - z[0]*z[1] + z[1]*z[1]
    def q_div_r(z, r): return (z[0] / r, z[1] / r)

    D = [Fraction(0)] * 3
    L = [[(Fraction(1 if i == j else 0), Fraction(0)) for j in range(3)] for i in range(3)]
    for j in range(3):
        piv = P[j][j]
        chk(piv[1] == 0, "non-real pivot")
        dj = piv[0]
        for k in range(j):
            dj -= D[k] * q_n2(L[j][k])
        if dj <= 0:
            return False
        D[j] = dj
        for i in range(j + 1, 3):
            s = P[i][j]
            for k in range(j):
                tk = q_mul(L[i][k], q_cj(L[j][k]))
                s = q_sub(s, (D[k] * tk[0], D[k] * tk[1]))
            L[i][j] = q_div_r(s, dj)

    # Confirm exact reconstruction L * diag(D) * L^dagger == P on upper triangle!
    for i in range(3):
        for j in range(i, 3):
            acc = (Fraction(0), Fraction(0))
            for k in range(min(i, j) + 1):
                tk = q_mul(L[i][k], q_cj(L[j][k]))
                acc = (acc[0] + D[k] * tk[0], acc[1] + D[k] * tk[1])
            chk(acc == P[i][j], "LDL^dagger reconstruction mismatch")
    return True


def build_zw_geometry():
    # Verify ring homomorphism sanity: s3_to_e(0, 1)^2 == (-3, 0)
    s3 = s3_to_e(0, 1)
    chk(e_mul(s3, s3) == (-3, 0), "sqrt(-3)^2 != -3 in Z[w]")
    Z6 = [E1]
    for _ in range(5):
        Z6.append(e_mul(Z6[-1], EZ))
    chk(e_mul(Z6[5], EZ) == E1 and Z6[2] == EW and Z6[4] == EW2, "Z6 mismatch")

    bases = [[(E1, E0, E0), (E0, E1, E0), (E0, E0, E1)]]
    for b in range(6):
        bases.append([(E1, Z6[(2 * k) % 6], Z6[(b + 4 * k) % 6]) for k in range(3)])
    for x, B in enumerate(bases):
        for i in range(3):
            for j in range(i + 1, 3):
                chk(ev_dot(B[i], B[j]) == E0, f"basis {x} ortho")
    rays = [bases[x][a] for x in range(7) for a in range(3)]
    for i in range(21):
        for j in range(i + 1, 21):
            chk(not ev_same(rays[i], rays[j]), "duplicate ray")
    p_bases = [(bases[x][(a + 1) % 3], bases[x][(a + 2) % 3]) for x in range(7) for a in range(3)]

    lines = []
    for i in range(21):
        for j in range(i + 1, 21):
            c = ev_reduce(ev_cross_cj(rays[i], rays[j]))
            chk(ev_dot(rays[i], c) == E0 and ev_dot(rays[j], c) == E0, "line ortho")
            if not any(ev_same(c, d) for d in lines):
                lines.append(c)
    chk(len(lines) == 90, f"expected 90 lines, got {len(lines)}")
    chk(sum(k * (k - 1) // 2 for k in (sum(1 for r in rays if ev_dot(r, l) == E0) for l in lines)) == 210,
        "double count != 210")

    words = list(itertools.product(range(3), repeat=7))
    widx = {w: i for i, w in enumerate(words)}
    rw = [0] * 21
    for wi, w in enumerate(words):
        bit = 1 << wi
        for x, o in enumerate(w):
            rw[3 * x + o] |= bit
    gmasks = []
    for l in lines:
        m = 0
        for ri in range(21):
            if ev_dot(rays[ri], l) == E0:
                m |= rw[ri]
        gmasks.append(m)
    gmasks.extend(rw)

    def fr(v):
        for i, r in enumerate(rays):
            if ev_same(v, r):
                return i
        return None

    def fl(v):
        for i, l in enumerate(lines):
            if ev_same(v, l):
                return i
        return None

    grp_gp = []
    grp_img = []
    seen = set()
    for perm in itertools.permutations(range(3)):
        for a in range(6):
            for b in range(6):
                diag = (E1, Z6[a], Z6[b])
                for cj in (False, True):
                    def ap(v):
                        vc = tuple(e_cj(x) for x in v) if cj else v
                        vd = tuple(e_mul(diag[i], vc[i]) for i in range(3))
                        return (vd[perm[0]], vd[perm[1]], vd[perm[2]])
                    img = [fr(ap(r)) for r in rays]
                    if None in img:
                        continue
                    bm = {}
                    ok = True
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
                    gp = tuple([fl(ap(l)) for l in lines] + [90 + img[p] for p in range(21)])
                    chk(None not in gp and len(set(gp)) == 111, "bad gp")
                    grp_img.append(key)
                    grp_gp.append(gp)
    chk(len(grp_gp) == 72, f"|G|={len(grp_gp)} != 72")

    # 4-orbit integer weights in Q (sum = 7)
    seeds = (
        ((0, 0, 0, 0, 0, 1, 1), 93),
        ((0, 0, 0, 0, 1, 1, 1), 124),
        ((0, 0, 0, 0, 1, 1, 2), 29),
        ((0, 0, 0, 1, 0, 1, 1), 38),
    )
    mu = [0] * 2187
    sup = set()
    for sw, wt in seeds:
        orb = set()
        for img in grp_img:
            w2 = [0] * 7
            for x, o in enumerate(sw):
                t = img[3 * x + o]
                w2[t // 3] = t % 3
            orb.add(widx[tuple(w2)])
        chk(not (sup & orb), "orbit collision")
        sup |= orb
        for wi in orb:
            mu[wi] = wt
    chk(sum(mu) == 14616 and len(sup) == 216, "bad mu")
    Q = tuple(sorted(sup))
    muQ = tuple(mu[wi] for wi in Q)
    hitQ = []
    for g in range(111):
        gm = gmasks[g]
        hq = 0
        for qi, wi in enumerate(Q):
            if (gm >> wi) & 1:
                hq |= 1 << qi
        hitQ.append(hq)

    return bases, rays, p_bases, lines, words, grp_gp, mu, Q, muQ, hitQ, Z6


def verify_witness_zw(bases, words, Z6):
    """Independent Z[omega] verification of the 7-setting cover at G = I_3/3."""
    povms = [
        (3, [(3, (E0, E0, E1))] + [(1, (E1, e_neg(Z6[(2 * k) % 6]), E0)) for k in range(3)]),
    ]
    for c in range(3):
        zc = Z6[c]
        povms.append((2, [(2, (E1, E0, E0)), (1, (E0, E1, zc)), (1, (E0, E1, e_neg(zc)))]))
    for c in range(3):
        zc = Z6[c]
        povms.append((2, [(2, (E0, E1, E0)), (1, (E1, E0, zc)), (1, (E1, E0, e_neg(zc)))]))
    cov = 0
    for yi, (den, effs) in enumerate(povms):
        S = [[E0] * 3 for _ in range(3)]
        for wt, v in effs:
            for r in range(3):
                for c in range(3):
                    t = e_mul(v[r], e_cj(v[c]))
                    S[r][c] = e_add(S[r][c], (wt * t[0], wt * t[1]))
        chk(S == [[(den, 0) if r == c else E0 for c in range(3)] for r in range(3)],
            f"POVM {yi} completeness failed")
        vs = [v for _, v in effs]
        for wi, w in enumerate(words):
            if all(any(ev_dot(bases[x][w[x]], v) == E0 for x in range(7)) for v in vs):
                cov |= 1 << wi
    chk(cov == (1 << 2187) - 1, "witness incomplete in Z[omega]")


def main():
    t0 = time.time()
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT
    bases, rays, p_bases, lines, words, grp_gp, mu, Q, muQ, hitQ, Z6 = build_zw_geometry()

    with gzip.open(path, "rt", encoding="utf-8") as f:
        cert = strict_load(f.read())

    chk(cert["kind"] == "fourier7_allstate_exact_zsqrt3", "bad kind")
    chk(cert["config_name"] == "mubF6_s6:000|001|002|003|004|005", "bad config")
    chk(type(cert["tau_num"]) is int and type(cert["max_single_bob_num"]) is int, "bad tau")
    chk(cert["weight_den"] == 2088 and cert["weight_total"] == 14616, "bad weights")
    chk(cert["k_excluded"] == 6 and cert["max_single_bob_num"] == cert["tau_num"] - 1, "bad k/max")
    chk(6 * cert["max_single_bob_num"] < 14616, "does not rule out 7x6")
    tau_num = cert["tau_num"]

    # 1. Verify all word_cuts via explicit Q(omega) 2x2 LDL^dagger
    wc_emats = []
    for cid, (wi, h9) in enumerate(cert["word_cuts"]):
        chk(type(wi) is int and 0 <= wi < 2187, f"cut {cid} bad wi")
        M = h9_to_emat(h9)
        w = words[wi]
        for x in range(7):
            u1, u2 = p_bases[3 * x + w[x]]
            chk(ldl_2x2_psd_zw(M, u1, u2), f"cut {cid} failed 2x2 LDL^dagger on basis {x}")
        wc_emats.append(M)

    # 2. Verify all separators via explicit Q(omega) 2x2 & BOTH forward/reverse 3x3 LDL^dagger
    sep_masks = []
    n_cuts = len(wc_emats)
    for sid, (glist, h_cone, comb) in enumerate(cert["separators"]):
        chk(isinstance(glist, list) and len(glist) > 0, "empty glist")
        prev = -1
        fm = 0
        for g in glist:
            chk(type(g) is int and 0 <= g < 111 and g > prev, "bad glist")
            prev = g
            fm |= 1 << g
        Hc = h9_to_emat(h_cone)
        for g in glist:
            if g < 90:
                val = emat_sesq(Hc, lines[g], lines[g])
                chk(e_is_real(val) and val[0] >= 0, f"sep {sid} line {g} < 0")
            else:
                u1, u2 = p_bases[g - 90]
                chk(ldl_2x2_psd_zw(Hc, u1, u2), f"sep {sid} plane {g-90} non-PSD")
        chk(isinstance(comb, list) and len(comb) > 0, "empty comb")
        # Build -(H_c + sum wt * C_cid) directly in Z[omega]
        tot = [[Hc[r][c] for c in range(3)] for r in range(3)]
        pc = -1
        for cid, wt in comb:
            chk(type(cid) is int and 0 <= cid < n_cuts and cid > pc, "bad cid")
            chk(type(wt) is int and wt > 0, "bad wt")
            pc = cid
            Cm = wc_emats[cid]
            for r in range(3):
                for c in range(3):
                    tot[r][c] = e_add(tot[r][c], (wt * Cm[r][c][0], wt * Cm[r][c][1]))
        neg_tot = [[e_neg(tot[r][c]) for c in range(3)] for r in range(3)]
        chk(ldl_3x3_strict_pd_qw(neg_tot, (0, 1, 2)), f"sep {sid} fwd LDL^dagger failed")
        chk(ldl_3x3_strict_pd_qw(neg_tot, (2, 1, 0)), f"sep {sid} rev LDL^dagger failed")
        sep_masks.append(fm)

    # 3. Replay explicit orbital proof tree (also checking setwise H-invariance of K and X!)
    def pm(m, gp):
        o = 0
        x = m
        while x:
            lo = x & -x
            o |= 1 << gp[lo.bit_length() - 1]
            x ^= lo
        return o

    def wq(qm):
        s = 0
        x = qm
        while x:
            lo = x & -x
            s += muQ[lo.bit_length() - 1]
            x ^= lo
        return s

    ALL_G = (1 << 111) - 1
    ALL_Q = (1 << 216) - 1
    cache = {}
    def sym_sep(sid, sym):
        chk(type(sid) is int and 0 <= sid < len(sep_masks) and type(sym) is int and 0 <= sym < 72,
            "bad sid/sym")
        k = (sid, sym)
        v = cache.get(k)
        if v is None:
            v = pm(sep_masks[sid], grp_gp[sym])
            cache[k] = v
        return v

    nodes = 0
    stack = [(cert["tree"], 0, 0, tuple(range(72)), ALL_Q)]
    while stack:
        nd, K, X, H, TK = stack.pop()
        nodes += 1
        E = ALL_G & ~X
        tag = nd[0]
        if tag == "W":
            chk(len(nd) == 1 and wq(TK) < tau_num, "bad W")
        elif tag == "C":
            chk(len(nd) == 3 and (E & ~sym_sep(nd[1], nd[2])) == 0, "bad C")
        elif tag == "F":
            chk(len(nd) == 5, "bad F")
            g, sid, sym, ch = nd[1], nd[2], nd[3], nd[4]
            chk(type(g) is int and 0 <= g < 111 and ((E & ~K) >> g) & 1, "bad F g")
            chk(((E & ~(1 << g)) & ~sym_sep(sid, sym)) == 0, "bad F sep")
            Kn, TKn = K, TK
            for h in H:
                g2 = grp_gp[h][g]
                if not ((Kn >> g2) & 1):
                    Kn |= 1 << g2
                    TKn &= hitQ[g2]
            stack.append((ch, Kn, X, H, TKn))
        elif tag == "B":
            chk(len(nd) == 4, "bad B")
            g, left, right = nd[1], nd[2], nd[3]
            chk(type(g) is int and 0 <= g < 111 and ((E & ~K) >> g) & 1, "bad B g")
            Hg = tuple(h for h in H if grp_gp[h][g] == g)
            Xr = X
            for h in H:
                Xr |= 1 << grp_gp[h][g]
            stack.append((right, K, Xr, H, TK))
            stack.append((left, K | (1 << g), X, Hg, TK & hitQ[g]))
        else:
            raise AuditError(f"bad tag {tag!r}")

    # 4. Verify 7-setting upper-bound witness over Z[omega]
    verify_witness_zw(bases, words, Z6)

    dt = time.time() - t0
    print(f"PASS: independent_verify_fourier7_zw.py ({dt:.2f}s) [Z[omega]/Q(omega) fwd+rev LDL^dagger]")
    print(f"  word_cuts={len(wc_emats)} (2x2 LDL^dag), separators={len(sep_masks)} (fwd+rev 3x3 LDL^dag), tree_nodes={nodes}, tau={tau_num}/2088, 7-cover=2187/2187")


if __name__ == "__main__":
    main()
