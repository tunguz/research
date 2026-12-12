#!/usr/bin/env python3
"""Round 8 Wave 2 ZERO-SHARED-IMPORT INDEPENDENT stdlib verifier for `round8/mubf6_exact/`.

Uses completely distinct rings, decompositions, pivot orderings, plane bases,
linear-system solvers, and tree traversal from `verify_mubf6_allstate_r8w2.py`:
  1. `cert_mubf6_75_allstate_r8w2.json.gz`:
     - Eisenstein ring `Z[omega] / Q(omega)` (`omega = (-1 + sqrt(-3))/2`, `omega^2 = -1 - omega`),
       converting each `h9` entry `a + b*sqrt(-3) = (a + b) + 2b*omega`.
     - Explicit **reverse-order `(2, 1, 0)`** `Fraction` Hermitian `L D L^dag` factorization
       with full `3x3` `L D L^dag == M` equality reconstruction!
     - FIFO-BFS (`collections.deque`) traversal of the `(K, X, H)` orbital proof tree.
  2. `cert_b6tet_allstate_r8w2.json.gz`:
     - Reversed-axis `(e_2, e_1, e_0)` plane bases (`u = r x ax, v = r x u`).
     - **BOTH** fraction-free cyclic-`(1, 2, 0)` `3x3` integer Bareiss (checking exact zero
       remainders) **AND** reverse-order `(2, 1, 0)` `Fraction` `L D L^T` with full reconstruction!
     - Independent `Q(sqrt(2))` Gaussian elimination on the `13 x 6` linear system
       `Tr(G) = 1` + `Tr(H_k G) = 0` (after verifying cyclic sums force `G_ii <= 1/3 => G_ii = 1/3`
       and hence all 12 tight `Tr(H_k G) = 0`) proving unique solution `Re(G) = I_3/3`,
       plus explicit `3x3` cofactor/rank check (`det = -8 != 0`, `plane rank >= 1` -> `Im(G) = 0`).
     - Independent `2,916`-word upper-bound check & `7`-clique complementary slackness check.
  3. `--selftest`: 16 independent hostile tamper negative controls (incl. negative-index wraparound,
     empty lists, extra keys, `bool`/`float` injection, bad `K`, bad SHA-256 pin, tampered duals).

Refuses `-O` and `PYTHONOPTIMIZE=1`. Pure Python 3.9+ stdlib only.
"""
import argparse
import collections
import copy
import fractions
import gzip
import hashlib
import itertools
import json
import os
import pathlib
import sys
import time

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("ERROR: independent_verify_mubf6_r8w2.py refuses -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

F = fractions.Fraction
HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXP_GAME_SHA = "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb"
EXP_Z3_SHA = "04da2ef8be7477dcd148ce5c97a8c0d9046bb4b995eb44f76680f6f9139026e9"


class IndepErr(ValueError):
    pass


def chk(cond, msg):
    if not cond:
        raise IndepErr(msg)


def _i(x):
    return type(x) is int


def _nodup(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise IndepErr(f"dup key: {k!r}")
        out[k] = v
    return out


def _badconst(t):
    raise IndepErr(f"bad const: {t!r}")


def _badfloat(t):
    raise IndepErr(f"float in exact cert: {t!r}")


def load_strict_str(s):
    return json.loads(s, object_pairs_hook=_nodup, parse_constant=_badconst, parse_float=_badfloat)


def load_strict_gz(p):
    with gzip.open(p, "rb") as fh:
        return load_strict_str(fh.read().decode("utf-8"))


# ==================== EISENSTEIN Q(omega) ARITHMETIC ====================
# (a, b) represents a + b*omega, omega^2 = -1 - omega, conj(omega) = -1 - omega.

def w_add(x, y): return (x[0] + y[0], x[1] + y[1])
def w_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def w_cj(x): return (x[0] - x[1], -x[1])


def w_mul(x, y):
    a, b = x; c, d = y
    return (a*c - b*d, a*d + b*c - b*d)


def w_norm(x):
    a, b = x
    return a*a - a*b + b*b


def w_div_real(x, r):
    return (x[0] / r, x[1] / r)


def s3_to_w(a, b):
    """a + b*sqrt(-3) = (a + b) + 2b*omega since sqrt(-3) = 1 + 2*omega."""
    return (a + b, 2 * b)


def vw_dot(u, v):
    """u^dag v in Z[omega]."""
    return w_add(w_add(w_mul(w_cj(u[0]), v[0]), w_mul(w_cj(u[1]), v[1])), w_mul(w_cj(u[2]), v[2]))


def vw_cross(u, v):
    return (
        w_sub(w_mul(u[1], v[2]), w_mul(u[2], v[1])),
        w_sub(w_mul(u[2], v[0]), w_mul(u[0], v[2])),
        w_sub(w_mul(u[0], v[1]), w_mul(u[1], v[0])),
    )


def vw_zero(u): return u == ((0, 0), (0, 0), (0, 0))
def vw_par(u, v): return vw_zero(vw_cross(u, v))


def h9_to_wmat(h):
    chk(type(h) is list and len(h) == 9 and all(_i(x) for x in h), "bad h9")
    e01 = s3_to_w(h[3], h[4]); e02 = s3_to_w(h[5], h[6]); e12 = s3_to_w(h[7], h[8])
    return [
        [(h[0], 0), e01, e02],
        [w_cj(e01), (h[1], 0), e12],
        [w_cj(e02), w_cj(e12), (h[2], 0)],
    ]


def w_bilin(u, M, v):
    s = (0, 0)
    for i in range(3):
        uc = w_cj(u[i])
        row = (0, 0)
        for j in range(3):
            row = w_add(row, w_mul(M[i][j], v[j]))
        s = w_add(s, w_mul(uc, row))
    return s


def w_plane_psd(u, v, M):
    a = w_bilin(u, M, u)
    chk(a[1] == 0, "non-real quad form a")
    if a[0] < 0: return False
    b = w_bilin(v, M, v)
    chk(b[1] == 0, "non-real quad form b")
    if b[0] < 0: return False
    c = w_bilin(u, M, v)
    return a[0] * b[0] >= w_norm(c)


def is_hpd_rev_ldl_qw(h):
    """Reverse-order (2, 1, 0) exact Fraction Hermitian L D L^dag with full reconstruction!"""
    M0 = h9_to_wmat(h)
    ord_p = (2, 1, 0)
    A = [[(F(M0[ord_p[i]][ord_p[j]][0]), F(M0[ord_p[i]][ord_p[j]][1])) for j in range(3)] for i in range(3)]
    L = [[(F(1) if i == j else F(0), F(0)) for j in range(3)] for i in range(3)]
    D = [F(0)] * 3
    for j in range(3):
        s = A[j][j]
        for k in range(j):
            ln = w_norm(L[j][k])
            s = (s[0] - D[k] * ln, s[1])
        chk(s[1] == 0, "non-real pivot in Q(w)")
        if s[0] <= 0:
            return False
        D[j] = s[0]
        for i in range(j + 1, 3):
            t = A[i][j]
            for k in range(j):
                prod = w_mul(L[i][k], w_cj(L[j][k]))
                t = (t[0] - D[k] * prod[0], t[1] - D[k] * prod[1])
            L[i][j] = w_div_real(t, D[j])
    # Full L D L^dag == A equality reconstruction!
    for i in range(3):
        for j in range(3):
            acc = (F(0), F(0))
            for k in range(3):
                p = w_mul(L[i][k], w_cj(L[j][k]))
                acc = (acc[0] + D[k] * p[0], acc[1] + D[k] * p[1])
            chk(acc == A[i][j], f"Q(w) LDL^dag recon fail ({i},{j})")
    return True


def build_mubf6_zw():
    """Build E57 & mubf6_75_m7 purely in Z[omega]."""
    z0 = (0, 0)
    # 6th roots of unity in Z[omega]: 1, -w^2=1+w, w, -1, w^2=-1-w, -w
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def zc(v):
        best = None
        for u in units:
            t = (w_mul(u, v[0]), w_mul(u, v[1]), w_mul(u, v[2]))
            k = 0 if t[0] != z0 else (1 if t[1] != z0 else 2)
            key = (t[k], t)
            if best is None or key > best[0]: best = (key, t)
        return best[1]
    lib = {}
    for v in itertools.product((z0,) + units, repeat=3):
        if v != (z0, z0, z0):
            lib[zc(v)] = True
    e_rays = list(lib.keys())
    chk(len(e_rays) == 57, "E57 != 57 rays")
    e_bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if vw_dot(e_rays[i], e_rays[j]) == z0
        for k in range(j + 1, 57) if vw_dot(e_rays[i], e_rays[k]) == z0 and vw_dot(e_rays[j], e_rays[k]) == z0
    ]
    chk(len(e_bases) == 22, "E57 != 22 bases")
    bt = [0, 10, 11, 12, 14, 16, 19]
    rays = [e_rays[ri] for bi in bt for ri in e_bases[bi]]
    chk(len(rays) == 21, "bad ray count")
    # Independent plane bases in Z[omega] (reversed cyclic partner order (o+2, o+1))
    planes = [(rays[3*x + (o + 2) % 3], rays[3*x + (o + 1) % 3]) for x in range(7) for o in range(3)]
    for idx, (u, v) in enumerate(planes):
        chk(vw_dot(rays[idx], u) == z0 and vw_dot(rays[idx], v) == z0 and vw_dot(u, v) == z0, "bad plane")
    lines = []; linc = []
    for i in range(21):
        for j in range(i + 1, 21):
            c = vw_cross(rays[i], rays[j])
            u = (w_cj(c[0]), w_cj(c[1]), w_cj(c[2]))
            chk(not vw_zero(u), "zero cross")
            if not any(vw_par(u, p) for p in lines):
                lines.append(u)
                bm = 0
                for k in range(21):
                    if vw_dot(rays[k], u) == z0: bm |= 1 << k
                linc.append(bm)
    chk(len(lines) == 111, "nl != 111")

    def find_r(v):
        for k, r in enumerate(rays):
            if vw_par(v, r): return k
        return None
    def find_l(v):
        for k, l in enumerate(lines):
            if vw_par(v, l): return k
        raise IndepErr("line lost")

    bsets = {frozenset((3*x, 3*x+1, 3*x+2)) for x in range(7)}
    g_rp = []; g_gp = []
    for perm in itertools.permutations(range(3)):
        for a in units:
            for b in units:
                diag = ((1, 0), a, b)
                for cjf in (False, True):
                    rp = []
                    for r in rays:
                        v = tuple(w_mul(diag[perm[j]], w_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))
                        idx = find_r(v)
                        if idx is None: rp = None; break
                        rp.append(idx)
                    if rp is None or not all(frozenset(rp[3*x:3*x+3]) in bsets for x in range(7)):
                        continue
                    lp = [find_l(tuple(w_mul(diag[perm[j]], w_cj(u[perm[j]]) if cjf else u[perm[j]]) for j in range(3)))
                          for u in lines]
                    g_rp.append(tuple(rp)); g_gp.append(tuple(lp) + tuple(111 + r for r in rp))
    chk(len(g_gp) == 36, f"|G|={len(g_gp)} != 36")
    return rays, planes, lines, linc, g_rp, g_gp


def verify_mubf6_indep(d, geom, check_pin=True):
    rays, planes, lines, linc, g_rp, g_gp = geom
    req_k = {
        "kind", "config_name", "e57_bases", "m", "k_excluded", "group_order",
        "orbit_seeds", "total_weight_num", "tau_num", "max_single_bob_num",
        "pinned_wave1_z3_relpath", "pinned_wave1_z3_sha256",
        "word_cuts", "separators", "tree",
    }
    chk(type(d) is dict and set(d.keys()) == req_k, "bad keys")
    chk(d["kind"] == "mubf6_75_orbital_frac_zsqrt3_r8w2", "bad kind")
    chk(d["config_name"] == "mubF6_s6:000|001|002|004|010|013", "bad config")
    chk(type(d["e57_bases"]) is list and all(_i(x) for x in d["e57_bases"]) and d["e57_bases"] == [0, 10, 11, 12, 14, 16, 19], "bad bases")
    chk(_i(d["m"]) and d["m"] == 7 and _i(d["k_excluded"]) and d["k_excluded"] == 44 // 7 == 6, "bad m/K")
    chk(_i(d["group_order"]) and d["group_order"] == 36, "bad group_order")
    chk(d["pinned_wave1_z3_relpath"] == "round8/hunt_alg_povm/certs/flagships_zsqrt3_r8.json.gz", "bad pin relpath")
    chk(d["pinned_wave1_z3_sha256"] == EXP_Z3_SHA, "bad pin hash")
    if check_pin:
        wp = ROOT / d["pinned_wave1_z3_relpath"]
        chk(wp.is_file() and hashlib.sha256(wp.read_bytes()).hexdigest() == EXP_Z3_SHA, "W1 z3 pin fail")

    def chkw(w):
        chk(type(w) is list and len(w) == 7 and all(_i(o) and 0 <= o < 3 for o in w), "bad word")

    oseeds = d["orbit_seeds"]
    chk(type(oseeds) is list and len(oseeds) >= 1, "empty orbit_seeds")
    q_seen = {}; q_words = []; q_rm = []; q_wt = []
    for it in oseeds:
        chk(type(it) is list and len(it) == 2, "bad seed")
        sw, wt = it; chkw(sw); chk(_i(wt) and wt > 0, "bad wt")
        orb = set()
        for rp in g_rp:
            nw = [0] * 7
            for x in range(7):
                r2 = rp[3*x + sw[x]]; nw[r2 // 3] = r2 % 3
            orb.add(tuple(nw))
        for tw in sorted(orb):
            chk(tw not in q_seen, "dup orbit word")
            q_seen[tw] = len(q_words); q_words.append(tw)
            rm = 0
            for x in range(7): rm |= 1 << (3*x + tw[x])
            q_rm.append(rm); q_wt.append(wt)
    nq = len(q_words); wtot = sum(q_wt); tau = d["tau_num"]; msb = d["max_single_bob_num"]
    chk(_i(d["total_weight_num"]) and d["total_weight_num"] == wtot, "wtot mismatch")
    chk(_i(tau) and tau >= 2 and 6 * (tau - 1) < wtot, "tau slack fail")
    chk(_i(msb) and 0 <= msb < tau, "bad msb")

    ginc = list(linc) + [1 << r for r in range(21)]
    q_gm = []
    for rm in q_rm:
        bm = 0
        for g, inc in enumerate(ginc):
            if inc & rm: bm |= 1 << g
        q_gm.append(bm)
    q_perm = []
    for rp in g_rp:
        qp = []
        for tw in q_words:
            nw = [0] * 7
            for x in range(7):
                r2 = rp[3*x + tw[x]]; nw[r2 // 3] = r2 % 3
            q2 = q_seen[tuple(nw)]
            chk(q_wt[q2] == q_wt[len(qp)], "wt not G-inv")
            qp.append(q2)
        q_perm.append(tuple(qp))
    def mu_sum(bm):
        s = 0; x = bm
        while x:
            lb = x & -x; s += q_wt[lb.bit_length() - 1]; x ^= lb
        return s

    wcuts = d["word_cuts"]
    chk(type(wcuts) is list and len(wcuts) >= 1, "empty word_cuts")
    c_h9 = []
    for it in wcuts:
        chk(type(it) is list and len(it) == 2, "bad cut")
        w, h9 = it; chkw(w); M = h9_to_wmat(h9)
        for x in range(7):
            u, v = planes[3*x + w[x]]
            chk(w_plane_psd(u, v, M), "cut plane not PSD in Z[w]")
        c_h9.append(h9)

    seps = d["separators"]
    chk(type(seps) is list and len(seps) >= 1, "empty seps")
    smasks = []; ucuts = set()
    for si, so in enumerate(seps):
        chk(type(so) is dict and set(so.keys()) == {"gens", "h9", "comb"}, "bad sep keys")
        gens, h9, comb = so["gens"], so["h9"], so["comb"]
        chk(type(gens) is list and type(comb) is list, "bad sep types")
        H = h9_to_wmat(h9); fm = 0; prev = -1
        for g in gens:
            chk(_i(g) and 0 <= g < 132 and g > prev, "bad gen")
            prev = g; fm |= 1 << g
            if g < 111:
                val = w_bilin(lines[g], H, lines[g])
                chk(val[1] == 0 and val[0] >= 0, f"sep {si} line {g} < 0")
            else:
                u, v = planes[g - 111]
                chk(w_plane_psd(u, v, H), f"sep {si} plane not PSD")
        M = [-x for x in h9]; seen_c = set()
        for it in comb:
            chk(type(it) is list and len(it) == 2, "bad comb")
            ci, wt = it
            chk(_i(ci) and 0 <= ci < len(c_h9) and ci not in seen_c and _i(wt) and wt > 0, "bad comb ref")
            seen_c.add(ci); ucuts.add(ci)
            for k in range(9): M[k] -= wt * c_h9[ci][k]
        chk(is_hpd_rev_ldl_qw(M), f"sep {si} fails rev Q(w) LDL^dag")
        smasks.append(fm)
    chk(len(ucuts) == len(c_h9), "unused word_cuts")

    icache = {}
    def simg(sid, sym):
        key = (sid, sym)
        v = icache.get(key)
        if v is None:
            gp = g_gp[sym]; x = smasks[sid]; out = 0
            while x:
                lb = x & -x; out |= 1 << gp[lb.bit_length() - 1]; x ^= lb
            icache[key] = out; v = out
        return v

    # Verify G_36 closure & inverses independently
    gps = set(g_gp)
    chk(len(gps) == 36 and tuple(range(132)) in gps, "G_36 axioms")
    for gp in g_gp:
        ig = [0] * 132
        for k, v in enumerate(gp): ig[v] = k
        chk(tuple(ig) in gps, "G_36 inv")
        for gp2 in g_gp:
            chk(tuple(gp[v] for v in gp2) in gps, "G_36 closure")

    # FIFO-BFS word-branching traversal (independent of primary DFS!)
    all_g = (1 << 132) - 1; all_q = (1 << nq) - 1
    q = collections.deque([(d["tree"], 0, all_q, all_g, tuple(range(36)))])
    nodes = 0; mw = 0; useps = set()
    while q:
        nd, Im, Um, Em, Hg = q.popleft(); nodes += 1
        chk(type(nd) is list and len(nd) >= 1 and type(nd[0]) is str and (Im & Um) == 0, "bad node")
        tg = nd[0]
        if tg == "W":
            chk(len(nd) == 1, "bad W")
            wv = mu_sum(Im | Um); chk(wv < tau, "W >= tau")
            if wv > mw: mw = wv
        elif tg == "C":
            chk(len(nd) == 3 and _i(nd[1]) and 0 <= nd[1] < len(smasks) and _i(nd[2]) and 0 <= nd[2] < 36, "bad C")
            chk((Em & ~simg(nd[1], nd[2])) == 0, "C subset fail")
            useps.add(nd[1])
        elif tg == "X":
            chk(len(nd) == 5 and _i(nd[1]) and 0 <= nd[1] < nq
                and _i(nd[2]) and 0 <= nd[2] < len(smasks) and _i(nd[3]) and 0 <= nd[3] < 36, "bad X")
            q0, sid, sym, ch = nd[1], nd[2], nd[3], nd[4]
            chk((Um >> q0) & 1, "X word not in U")
            chk(((Em & q_gm[q0]) & ~simg(sid, sym)) == 0, "X subset fail")
            useps.add(sid)
            om = 0
            for gi in Hg: om |= 1 << q_perm[gi][q0]
            chk((om & ~Um) == 0, "X orbit leaves U")
            q.append((ch, Im, Um & ~om, Em, Hg))
        elif tg == "B":
            chk(len(nd) == 4 and _i(nd[1]) and 0 <= nd[1] < nq, "bad B")
            q0, lf, rt = nd[1], nd[2], nd[3]
            chk((Um >> q0) & 1, "B word not in U")
            om = 0; osz = 0
            for gi in Hg:
                q2 = q_perm[gi][q0]
                if not ((om >> q2) & 1): om |= 1 << q2; osz += 1
            sg = tuple(gi for gi in Hg if q_perm[gi][q0] == q0)
            chk(osz * len(sg) == len(Hg) and (om & ~Um) == 0, "B orb-stab")
            q.append((lf, Im | (1 << q0), Um & ~(1 << q0), Em & q_gm[q0], sg))
            q.append((rt, Im, Um & ~om, Em, Hg))
        else:
            raise IndepErr(f"bad tag {tg!r}")
    chk(len(useps) == len(smasks), "unused seps")
    chk(mw == msb, "max_w mismatch")
    return nodes, len(smasks), len(c_h9), F(wtot, mw)


# ==================== Q(sqrt(2)) ARITHMETIC & b6 + tet ====================

def r_add(x, y): return (x[0] + y[0], x[1] + y[1])
def r_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def r_mul(x, y): return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def r_inv(x):
    a, b = x; dn = a*a - 2*b*b
    chk(dn != 0, "zero inv in Q(sqrt(2))")
    return (a / dn, -b / dn)
def r_ge0(x):
    a, b = x
    if a >= 0 and b >= 0: return True
    if a <= 0 and b <= 0: return False
    return (a*a >= 2*b*b) if a > 0 else (2*b*b >= a*a)


def is_pd_bareiss_and_rev_ldl(h):
    """BOTH cyclic-(1,2,0) fraction-free Bareiss (exact zero remainder) AND reverse (2,1,0) Fraction LDL^T!"""
    chk(type(h) is list and len(h) == 6 and all(_i(x) for x in h), "bad h6")
    M = [[h[0], h[3], h[4]], [h[3], h[1], h[5]], [h[4], h[5], h[2]]]
    # 1. Cyclic-(1,2,0) fraction-free Bareiss
    cp = (1, 2, 0)
    B = [[M[cp[i]][cp[j]] for j in range(3)] for i in range(3)]
    prev = 1
    for k in range(3):
        piv = B[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, 3):
            for j in range(k + 1, 3):
                num = B[i][j] * piv - B[i][k] * B[k][j]
                chk(num % prev == 0, "Bareiss non-zero remainder")
                B[i][j] = num // prev
        prev = piv
    # 2. Reverse-(2,1,0) Fraction LDL^T with full matrix reconstruction
    rp = (2, 1, 0)
    A = [[F(M[rp[i]][rp[j]]) for j in range(3)] for i in range(3)]
    L = [[F(1) if i == j else F(0) for j in range(3)] for i in range(3)]
    D = [F(0)] * 3
    for j in range(3):
        s = A[j][j] - sum(D[k] * L[j][k] * L[j][k] for k in range(j))
        if s <= 0:
            return False
        D[j] = s
        for i in range(j + 1, 3):
            L[i][j] = (A[i][j] - sum(D[k] * L[i][k] * L[j][k] for k in range(j))) / D[j]
    for i in range(3):
        for j in range(3):
            chk(sum(D[k] * L[i][k] * L[j][k] for k in range(3)) == A[i][j], "LDL^T recon fail")
    return True


def vr_dot(u, v): return r_add(r_add(r_mul(u[0], v[0]), r_mul(u[1], v[1])), r_mul(u[2], v[2]))
def vr_cross(u, v):
    return (r_sub(r_mul(u[1], v[2]), r_mul(u[2], v[1])),
            r_sub(r_mul(u[2], v[0]), r_mul(u[0], v[2])),
            r_sub(r_mul(u[0], v[1]), r_mul(u[1], v[0])))
def vr_zero(u): return u == ((0, 0), (0, 0), (0, 0))
def vr_par(u, v): return vr_zero(vr_cross(u, v))
def r_bilin(u, M, v):
    s = (0, 0)
    for i in range(3):
        for j in range(3):
            s = r_add(s, r_mul(u[i], r_mul(M[i][j], v[j])))
    return s


def gauss_solve_qsqrt2(A_rows, b_vec):
    """Exact Gaussian elimination over Q(sqrt(2)) (Fraction pairs) verifying unique solution."""
    nr = len(A_rows); nc = len(A_rows[0])
    M = [list(A_rows[i]) + [b_vec[i]] for i in range(nr)]
    z = (F(0), F(0))
    row = 0
    for col in range(nc):
        piv = next((r for r in range(row, nr) if M[r][col] != z), None)
        chk(piv is not None, f"singular matrix at col {col}")
        M[row], M[piv] = M[piv], M[row]
        inv = r_inv(M[row][col])
        for j in range(col, nc + 1):
            M[row][j] = r_mul(M[row][j], inv)
        for r in range(nr):
            if r != row and M[r][col] != z:
                fac = M[r][col]
                for j in range(col, nc + 1):
                    M[r][j] = r_sub(M[r][j], r_mul(fac, M[row][j]))
        row += 1
    for r in range(nc, nr):
        chk(M[r][nc] == z, f"inconsistent eq row {r}")
    return [M[i][nc] for i in range(nc)]


def verify_b6tet_indep(d, check_pin=True):
    req_k = {
        "kind", "config_name", "m", "K",
        "pinned_wave1_game_relpath", "pinned_wave1_game_sha256",
        "settings_z2", "weights", "proof", "self_test_W_C_z2",
        "upper_bound_p7_z2", "upper_bound_p7_weights",
    }
    chk(type(d) is dict and set(d.keys()) == req_k, "bad b6tet keys")
    chk(d["kind"] == "peres33_b6tet_allstate_zsqrt2_r8w2", "bad kind")
    chk(d["config_name"] == "peres33_reversed_b6_plus_tet", "bad config")
    chk(_i(d["m"]) and d["m"] == 7 and _i(d["K"]) and d["K"] == 44 // 7 == 6, "bad m/K")
    chk(d["pinned_wave1_game_relpath"] == "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json", "bad game pin relpath")
    chk(d["pinned_wave1_game_sha256"] == EXP_GAME_SHA, "bad game pin hash")
    if check_pin:
        gp = ROOT / d["pinned_wave1_game_relpath"]
        chk(gp.is_file() and hashlib.sha256(gp.read_bytes()).hexdigest() == EXP_GAME_SHA, "W1 game pin fail")

    def parse_party(sr_raw, wr_raw):
        chk(type(sr_raw) is list and len(sr_raw) == 7 and type(wr_raw) is list and len(wr_raw) == 7, "bad party")
        sets = []; rays = []; sidx = []
        for s, ws in zip(sr_raw, wr_raw):
            chk(type(s) is list and len(s) >= 3 and type(ws) is list and len(ws) == len(s), "bad setting")
            vs = []; rids = []; wts = []
            for rv in s:
                chk(type(rv) is list and len(rv) == 3
                    and all(type(c) is list and len(c) == 2 and _i(c[0]) and _i(c[1]) for c in rv), "bad z2 vec")
                v = tuple((c[0], c[1]) for c in rv); chk(not vr_zero(v), "zero vec"); vs.append(v)
                hi = next((k for k, r in enumerate(rays) if vr_par(v, r)), None)
                if hi is None: hi = len(rays); rays.append(v)
                rids.append(hi)
            chk(len(set(rids)) == len(rids), "dup parallel outcome")
            for wp in ws:
                chk(type(wp) is list and len(wp) == 2 and _i(wp[0]) and _i(wp[1]) and wp[0] > 0 and wp[1] > 0, "bad wt")
                wts.append(F(wp[0], wp[1]))
            for r in range(3):
                for c in range(3):
                    sa = F(0); sb = F(0)
                    for wt, v in zip(wts, vs):
                        na, nb = vr_dot(v, v); dn = na*na - 2*nb*nb
                        chk(dn != 0 and r_ge0((na, nb)), "bad norm")
                        pa, pb = r_mul(v[r], v[c])
                        sa += wt * F(pa*na - 2*pb*nb, dn); sb += wt * F(pb*na - pa*nb, dn)
                    chk(sa == (1 if r == c else 0) and sb == 0, "completeness fail")
            sets.append(vs); sidx.append(tuple(rids))
        return sets, rays, sidx

    b_sets, rays, sidx = parse_party(d["settings_z2"], d["weights"])
    p7_sets, p7_rays, _ = parse_party(d["upper_bound_p7_z2"], d["upper_bound_p7_weights"])
    chk(len(rays) == 19 and len(p7_rays) == 21, "bad distinct ray counts")
    chk([len(s) for s in b_sets] == [3, 3, 3, 3, 3, 3, 4] and [len(s) for s in p7_sets] == [3]*7, "bad outcome profiles")

    # Reversed axes (e_2, e_1, e_0)!
    rev_ax = (((0, 0), (0, 0), (1, 0)), ((0, 0), (1, 0), (0, 0)), ((1, 0), (0, 0), (0, 0)))
    planes = []
    for r in rays:
        u = next(vr_cross(r, ax) for ax in rev_ax if not vr_zero(vr_cross(r, ax)))
        v = vr_cross(r, u)
        chk(vr_dot(r, u) == (0, 0) and vr_dot(r, v) == (0, 0) and vr_dot(u, v) == (0, 0), "bad plane")
        planes.append((u, v))
    lines = []; linc = []
    for i in range(19):
        for j in range(i + 1, 19):
            u = vr_cross(rays[i], rays[j])
            if not any(vr_par(u, p) for p in lines):
                lines.append(u)
                bm = 0
                for k, rk in enumerate(rays):
                    if vr_dot(u, rk) == (0, 0): bm |= 1 << k
                linc.append(bm)
    chk(len(lines) == 117, "nl != 117")

    def p_psd(pi, Hm):
        u, v = planes[pi]
        a = r_bilin(u, Hm, u); b = r_bilin(v, Hm, v); c = r_bilin(u, Hm, v)
        dt = r_sub(r_mul(a, b), r_mul(c, c))
        return r_ge0(a) and r_ge0(b) and r_ge0(dt), (a, b, dt)

    def h6m(h):
        chk(type(h) is list and len(h) == 6 and all(_i(x) for x in h), "bad h6")
        return [[(h[0], 0), (h[3], 0), (h[4], 0)], [(h[3], 0), (h[1], 0), (h[5], 0)], [(h[4], 0), (h[5], 0), (h[2], 0)]]

    def chkw(w):
        chk(type(w) is list and len(w) == 7 and all(_i(o) and 0 <= o < len(s) for o, s in zip(w, sidx)), "bad word")

    # 1. 21-pair 7-clique verified by BOTH Bareiss & reverse LDL^T!
    pr = d["proof"]
    chk(type(pr) is dict and set(pr.keys()) == {"type", "K", "words", "cuts", "pairs"}
        and pr["type"] == "clique" and _i(pr["K"]) and pr["K"] == 6, "bad proof")
    ws = pr["words"]; chk(type(ws) is list and len(ws) == 7, "bad words")
    rms = []; sw = set()
    for w in ws:
        chkw(w); tw = tuple(w); chk(tw not in sw, "dup w"); sw.add(tw)
        rm = 0
        for o, s in zip(tw, sidx): rm |= 1 << s[o]
        rms.append(rm)
    cuts = pr["cuts"]; chk(type(cuts) is list and len(cuts) >= 1, "bad cuts")
    cH = []
    for it in cuts:
        chk(type(it) is list and len(it) == 2, "bad cut")
        w, hi = it; chkw(w); Hm = h6m(hi)
        for o, s in zip(w, sidx): chk(p_psd(s[o], Hm)[0], "cut plane not PSD")
        cH.append(hi)
    pairs = pr["pairs"]; chk(type(pairs) is list and len(pairs) == 21, "bad pairs")
    sp = set(); uc = set()
    for it in pairs:
        chk(type(it) is list and len(it) == 4, "bad pair")
        i, j, hi, cp = it
        chk(_i(i) and _i(j) and 0 <= i < j < 7 and (i, j) not in sp, "bad pair idx"); sp.add((i, j))
        Hm = h6m(hi); ri, rj = rms[i], rms[j]
        for lv, inc in zip(lines, linc):
            if (inc & ri) and (inc & rj): chk(r_ge0(r_bilin(lv, Hm, lv)), "pair line < 0")
        sh = ri & rj
        while sh:
            lb = sh & -sh; chk(p_psd(lb.bit_length() - 1, Hm)[0], "pair plane not PSD"); sh ^= lb
        M = [-x for x in hi]; chk(type(cp) is list, "bad cp"); sc = set()
        for pc in cp:
            chk(type(pc) is list and len(pc) == 2, "bad pc")
            ci, cc = pc
            chk(_i(ci) and 0 <= ci < len(cH) and ci not in sc and _i(cc) and cc > 0, "bad cut ref")
            sc.add(ci); uc.add(ci)
            for k in range(6): M[k] -= cc * cH[ci][k]
        chk(is_pd_bareiss_and_rev_ldl(M), f"pair ({i},{j}) fails Bareiss/rev-LDL^T")
    chk(len(uc) == len(cH), "unused cuts")

    # 2. Independent 13x6 Q(sqrt(2)) Gauss elimination proving W_C(b6+tet) = {I_3/3}!
    stm = d["self_test_W_C_z2"]
    chk(type(stm) is list and len(stm) == 12, "expected 12 self-test matrices")
    A_sys = [[(F(1), F(0)), (F(1), F(0)), (F(1), F(0)), (F(0), F(0)), (F(0), F(0)), (F(0), F(0))]]
    b_sys = [(F(1), F(0))]
    ax_sums = {0: [(0, 0)]*6, 1: [(0, 0)]*6, 2: [(0, 0)]*6}
    seen_st = set()
    for rec in stm:
        chk(type(rec) is dict and set(rec.keys()) == {"axis", "s1", "s2", "word", "h6_z2", "plane_ranks"}, "bad st")
        ax, s1, s2 = rec["axis"], rec["s1"], rec["s2"]
        chk(_i(ax) and 0 <= ax < 3 and _i(s1) and s1 in (1, -1) and _i(s2) and s2 in (1, -1), "bad st idx")
        chk((ax, s1, s2) not in seen_st, "dup st"); seen_st.add((ax, s1, s2))
        w = rec["word"]; chkw(w)
        hz = rec["h6_z2"]
        chk(type(hz) is list and len(hz) == 6
            and all(type(c) is list and len(c) == 2 and _i(c[0]) and _i(c[1]) for c in hz), "bad hz")
        ht = [tuple(c) for c in hz]
        chk(r_add(r_add(ht[0], ht[1]), ht[2]) == (0, 0), "st Tr != 0")
        Hm = [[ht[0], ht[3], ht[4]], [ht[3], ht[1], ht[5]], [ht[4], ht[5], ht[2]]]
        # det(H) != 0 ensures no 2D plane lies in ker(H) => rank(H|_{r^perp}) >= 1 => Im(T_x) = 0!
        dt = r_add(r_sub(r_mul(Hm[0][0], r_sub(r_mul(Hm[1][1], Hm[2][2]), r_mul(Hm[1][2], Hm[2][1]))),
                         r_mul(Hm[0][1], r_sub(r_mul(Hm[1][0], Hm[2][2]), r_mul(Hm[1][2], Hm[2][0])))),
                   r_mul(Hm[0][2], r_sub(r_mul(Hm[1][0], Hm[2][1]), r_mul(Hm[1][1], Hm[2][0]))))
        chk(dt == (-8, 0), "st det != -8")
        rks = []
        for y in range(7):
            okp, (aa, bb, d2) = p_psd(sidx[y][w[y]], Hm)
            chk(okp and (aa != (0, 0) or bb != (0, 0)), "st plane not PSD or rank 0")
            rks.append(2 if d2 != (0, 0) else 1)
        chk(rks == rec["plane_ranks"], "st ranks mismatch")
        for k in range(6): ax_sums[ax][k] = r_add(ax_sums[ax][k], ht[k])
        # Tr(H Re(G)) = H00 G00 + H11 G11 + H22 G22 + 2 H01 G01 + 2 H02 G02 + 2 H12 G12 = 0
        dw = (1, 1, 1, 2, 2, 2)
        A_sys.append([(F(dw[k] * ht[k][0]), F(dw[k] * ht[k][1])) for k in range(6)])
        b_sys.append((F(0), F(0)))
    # Positive sum of all 12 matrices is 0 (0 <= sum Tr(H_k G) = 0 => every Tr(H_k G) == 0!)
    tot_sum = [r_add(r_add(ax_sums[0][k], ax_sums[1][k]), ax_sums[2][k]) for k in range(6)]
    chk(tot_sum == [(0, 0)] * 6, f"sum of 12 st matrices != 0: {tot_sum}")
    sol_g = gauss_solve_qsqrt2(A_sys, b_sys)
    exp_g = [(F(1, 3), F(0)), (F(1, 3), F(0)), (F(1, 3), F(0)), (F(0), F(0)), (F(0), F(0)), (F(0), F(0))]
    chk(sol_g == exp_g, f"Gauss solution != I_3/3: {sol_g}")

    # 3. Exhaustive 2,916 reversed word cover + 1-to-1 complementary slackness
    orth = [[[[vr_dot(p7_sets[x][a], b_sets[y][b]) == (0, 0) for b in range(len(b_sets[y]))]
              for y in range(7)] for a in range(3)] for x in range(7)]
    for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)):
        chk(any(all(any(orth[x][a][y][bw[y]] for y in range(7)) for a in range(3)) for x in range(7)), "uncov bw")
    cs = []
    for w in ws:
        hs = [x for x in range(7) if all(any(orth[x][a][y][w[y]] for y in range(7)) for a in range(3))]
        chk(len(hs) == 1, "bad CS"); cs.append(hs[0])
    chk(set(cs) == set(range(7)), "CS not bijection")
    return len(cH), cs


def run_indep_selftest(m6_d, geom, b6_d):
    n = 0
    def fail(nm, fn):
        nonlocal n
        try: fn()
        except IndepErr: n += 1; return
        raise AssertionError(f"INDEP NEG CTRL PASSED: {nm}")

    fail("dup_key", lambda: load_strict_str('{"k":1,"k":2}'))
    fail("float_lit", lambda: load_strict_str('{"k":3.5}'))
    fail("nan_const", lambda: load_strict_str('{"k":NaN}'))
    fail("qw_nonpd_zero", lambda: chk(is_hpd_rev_ldl_qw([1, 3, 1, 0, 1, 0, 0, 0, 0]), "x"))
    fail("r_nonpd_zero", lambda: chk(is_pd_bareiss_and_rev_ldl([1, 1, 1, 1, 0, 0]), "x"))

    def mm(fn): c = copy.deepcopy(m6_d); fn(c); verify_mubf6_indep(c, geom, check_pin=False)
    fail("m6_bad_K", lambda: mm(lambda c: c.__setitem__("k_excluded", 5)))
    fail("m6_extra", lambda: mm(lambda c: c.__setitem__("z", 0)))
    fail("m6_neg_comb", lambda: mm(lambda c: next(s for s in c["separators"] if s["comb"])["comb"].__setitem__(0, [-1, 2])))
    fail("m6_bad_h9", lambda: mm(lambda c: c["separators"][0]["h9"].__setitem__(2, c["separators"][0]["h9"][2] + 10**12)))
    fail("m6_empty_seps", lambda: mm(lambda c: c.__setitem__("separators", [])))
    fail("m6_neg_sym", lambda: mm(lambda c: c.__setitem__("tree", ["C", 0, -1])))
    fail("m6_bogus_X", lambda: mm(lambda c: c.__setitem__("tree", ["X", 0, 0, 0, ["W"]])))
    fail("m6_bool_eb", lambda: mm(lambda c: c["e57_bases"].__setitem__(0, False)))

    def mb(fn): c = copy.deepcopy(b6_d); fn(c); verify_b6tet_indep(c, check_pin=False)
    fail("b6_bool_K", lambda: mb(lambda c: c.__setitem__("K", True)))
    fail("b6_drop_pair", lambda: mb(lambda c: c["proof"]["pairs"].pop()))
    fail("b6_neg_cut", lambda: mb(lambda c: c["proof"]["pairs"][0][3].__setitem__(0, [-1, 1])))
    fail("b6_st_tamper", lambda: mb(lambda c: c["self_test_W_C_z2"][0]["h6_z2"].__setitem__(3, [0, 2])))
    fail("b6_bad_pin", lambda: mb(lambda c: c.__setitem__("pinned_wave1_game_sha256", "a"*64)))

    chk(n == 18, f"expected 18, got {n}")
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    geom = build_mubf6_zw()
    m6_d = load_strict_gz(HERE / "certs" / "cert_mubf6_75_allstate_r8w2.json.gz")
    nd, ns, nc, fc = verify_mubf6_indep(m6_d, geom, check_pin=True)
    print(f"INDEP [1] Z[omega] rev-LDL^dag + BFS OK: mubf6_75_m7 nodes={nd} seps={ns} cuts={nc} f_cov>={fc.numerator}/{fc.denominator} ({time.time()-t0:.2f}s)", flush=True)

    t1 = time.time()
    b6_d = load_strict_gz(HERE / "certs" / "cert_b6tet_allstate_r8w2.json.gz")
    nbc, cs = verify_b6tet_indep(b6_d, check_pin=True)
    print(f"INDEP [2] Z[sqrt(2)] cyc-Bareiss + rev-LDL^T + 13x6 Q(sqrt(2)) Gauss OK: b6+tet 21 pairs, cuts={nbc}, W_C={{I_3/3}}, CS={cs} ({time.time()-t1:.2f}s)", flush=True)

    if args.selftest:
        nn = run_indep_selftest(m6_d, geom, b6_d)
        print(f"INDEP [3] SELFTEST OK: {nn}/{nn} hostile controls rejected.", flush=True)
    print(f"ALL INDEPENDENT VERIFICATIONS PASSED in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
