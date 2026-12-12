#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, pure exact
integer Z and Fraction Q arithmetic, zero floating-point operations) for
real fixed-party lower-bound certificates in PC-1816.

Proof validity (complex states & complex POVMs, including rank-deficient G):
  Suppose fixed party A measures m real rank-one settings S_0, ..., S_{m-1}
  (each ray a in Z^3 \\ {0}). Any shared two-qutrit state rho (pure or mixed,
  any Schmidt rank <= 3) and any K arbitrary finite complex POVMs {E_{y,b}} for
  party B that win perfectly with no perfect classical response yield complex
  Hermitian PSD operators F_{y,b} = Tr_B((I x E_{y,b}) rho)^T >= 0 summing for
  each y to G = rho_A^T >= 0 with Tr(G) = 1.
  Replacing G and every F_{y,b} by their entrywise real parts
    G_R = (G + G^T)/2,    F_{y,b,R} = (F_{y,b} + F_{y,b}^T)/2
  preserves PSD-ness (since F >= 0 => F^T >= 0), the common sum G_R, Tr(G_R)=1
  (hence G_R != 0), and every orthogonality to real rays a in R^3:
    a^dag F_{y,b} a = 0  =>  a^T F_{y,b,R} a = Re(a^dag F_{y,b} a) = 0.
  Refining each real symmetric PSD F_{y,b,R} spectrally into positive real
  rank-one terms lambda u u^T (lambda > 0, u in R^3 \\ {0}) preserves all
  exclusions. Every nonzero u in R^3 orthogonal to >= 2 distinct rays of A lies
  on their unique real special line cross(a, b) in Z^3; every u orthogonal to
  only one ray a lies in a^perp subset R^3.

  1. Single-word cut: for any valid word w, G_R in K(w) = sum_{a in w} PSD(a^perp).
     Thus any symmetric L in Z^{3x3} PSD on a^perp for all a in w satisfies
     Tr(L G_R) >= 0.
  2. At G = I/3 (for a 5-clique): two words w_i, w_j cannot be jointly excluded
     by one setting if H in Z^{3x3} is >= 0 on every special line hitting both
     and PSD on every shared ray's plane, yet Tr(H) < 0 (since Tr(H I/3) < 0).
  3. Over ALL states: a tuple of generator masks (E_1, ..., E_k) cannot admit a
     common nonzero PSD real symmetric G_R in cap_r C(E_r) satisfying all cuts
     Tr(L_j G_R) >= 0 if there exist symmetric H_r in Z^{3x3} (>= 0 on every
     line and PSD on every plane of E_r) and positive integers c_j > 0 with
       M = -(sum_r H_r + sum_j c_j L_j) strictly positive definite (Sylvester).
     Since G_R >= 0 and Tr(G_R) = 1 (nonzero), Tr(M G_R) > 0 > -0 >= Tr(M G_R).
  4. Disjoint K-partition proof tree: any K-setting cover of finite test set S
     assigns each w in S to one excluding setting, giving <= K nonempty bins.
     Tree rules ["B", wi, subs] (branch into every existing bin and, if < K
     bins, one new empty bin by S_K symmetry), ["F", wi, r, sub] (valid when
     bins[r] subseteq elig(wi), since moving wi to r cannot shrink any bin's
     eligible generator mask), and ["P", pid] (injective matching b_r subseteq
     E_r to certified infeasible tuple) exhaustively refute K-setting covers.

Run with assertions enabled (NO -O flag):
  python3 verify_real_exact.py [--selftest] cert1.json [cert2.json ...]
"""
import copy
import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def req(cond, msg):
    if not cond:
        raise ValueError(msg)


def is_int(x):
    return type(x) is int  # excludes bool!


def is_z6(h):
    return isinstance(h, list) and len(h) == 6 and all(is_int(x) for x in h)


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])


def canon_ray(v):
    req(len(v) == 3 and all(is_int(x) for x in v), f"non-integer vector {v}")
    g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
    req(g > 0, "zero vector")
    v = (v[0]//g, v[1]//g, v[2]//g)
    for x in v:
        if x != 0:
            return (-v[0], -v[1], -v[2]) if x < 0 else v
    raise ValueError("zero vector")


def plane_basis(a):
    e = min(AXES, key=lambda ax: abs(dot(a, ax)))
    u = canon_ray(cross(a, e))
    v = canon_ray(cross(a, u))
    req(dot(a, u) == 0 and dot(a, v) == 0, "plane basis not orthogonal to ray")
    req(cross(u, v) != (0, 0, 0), "plane basis degenerate")
    return (u, v)


def quad(u, h):
    h00, h11, h22, h01, h02, h12 = h
    return (h00*u[0]*u[0] + h11*u[1]*u[1] + h22*u[2]*u[2]
            + 2*(h01*u[0]*u[1] + h02*u[0]*u[2] + h12*u[1]*u[2]))


def bilin(u, v, h):
    h00, h11, h22, h01, h02, h12 = h
    return (h00*u[0]*v[0] + h11*u[1]*v[1] + h22*u[2]*v[2]
            + h01*(u[0]*v[1] + u[1]*v[0])
            + h02*(u[0]*v[2] + u[2]*v[0])
            + h12*(u[1]*v[2] + u[2]*v[1]))


def psd_on_plane(uv, h):
    u, v = uv
    a = quad(u, h)
    if a < 0:
        return False
    b = quad(v, h)
    if b < 0:
        return False
    c = bilin(u, v, h)
    return a * b >= c * c


def is_strictly_pd(m):
    """Exact Sylvester's criterion for 3x3 integer symmetric matrix."""
    m00, m11, m22, m01, m02, m12 = m
    if m00 <= 0:
        return False
    if m00 * m11 - m01 * m01 <= 0:
        return False
    det = (m00*m11*m22 + 2*m01*m02*m12
           - m00*m12*m12 - m11*m02*m02 - m22*m01*m01)
    return det > 0


def build_exact_gens(int_rays):
    nr = len(int_rays)
    for i in range(nr):
        for j in range(i + 1, nr):
            req(cross(int_rays[i], int_rays[j]) != (0, 0, 0), f"duplicate rays {i},{j}")
    lines = []
    l2i = {}
    for i in range(nr):
        for j in range(i + 1, nr):
            rc = canon_ray(cross(int_rays[i], int_rays[j]))
            if rc not in l2i:
                l2i[rc] = len(lines)
                lines.append(rc)
    line_inc = []
    for lv in lines:
        bm = 0
        cnt = 0
        for r, rv in enumerate(int_rays):
            if dot(lv, rv) == 0:
                bm |= 1 << r
                cnt += 1
        req(cnt >= 2, "special line with < 2 incidences")
        line_inc.append(bm)
    planes = [plane_basis(rv) for rv in int_rays]
    return lines, line_inc, planes


def build_real2_library_exact():
    """Rebuild real2 ({0, +-1, +-2}^3 \\ {0}) in pure exact integer arithmetic,
    matching search/library_sweep.py order."""
    vals = (0, 1, -1, 2, -2)
    rays = []
    seen = set()
    for v in itertools.product(vals, repeat=3):
        if v == (0, 0, 0):
            continue
        rv = canon_ray(v)
        if rv not in seen:
            seen.add(rv)
            rays.append(rv)
    req(len(rays) == 49, f"expected 49 real2 rays, got {len(rays)}")
    bases = []
    for i in range(49):
        for j in range(i + 1, 49):
            if dot(rays[i], rays[j]) != 0:
                continue
            for k in range(j + 1, 49):
                if dot(rays[i], rays[k]) == 0 and dot(rays[j], rays[k]) == 0:
                    bases.append((i, j, k))
    req(len(bases) == 26, f"expected 26 real2 bases, got {len(bases)}")
    return rays, bases


def check_H_on_mask(h, mask, lines, planes):
    req(is_z6(h), "H must be 6 ints")
    nl = len(lines)
    nr = len(planes)
    req(is_int(mask) and 0 <= mask < (1 << (nl + nr)), "mask out of range")
    x = mask & ((1 << nl) - 1)
    while x:
        lb = x & -x
        li = lb.bit_length() - 1
        if quad(lines[li], h) < 0:
            return False
        x ^= lb
    x = mask >> nl
    while x:
        lb = x & -x
        pi = lb.bit_length() - 1
        if not psd_on_plane(planes[pi], h):
            return False
        x ^= lb
    return True


def match_subseteq(pmasks, bin_Es):
    """Return True iff pmasks can be injectively matched to bin_Es with b_r subseteq p_i."""
    k = len(pmasks)
    nb = len(bin_Es)
    if k > nb:
        return False
    if k == 1:
        pm = pmasks[0]
        return any((bE & ~pm) == 0 for bE in bin_Es)
    def rec(pi, used):
        if pi == k:
            return True
        pm = pmasks[pi]
        for r in range(nb):
            if not ((used >> r) & 1) and (bin_Es[r] & ~pm) == 0:
                if rec(pi + 1, used | (1 << r)):
                    return True
        return False
    return rec(0, 0)


def verify_all_state_tree(int_rays, sridx, lines, line_inc, planes, proof):
    req(isinstance(proof, dict) and set(proof.keys()) == {"K", "words", "cuts", "prunes", "tree"},
        f"unexpected proof keys: {sorted(proof.keys()) if isinstance(proof, dict) else type(proof)}")
    K = proof["K"]
    req(is_int(K) and K >= 1, "invalid K")
    m = len(sridx)
    nl = len(lines)
    nr = len(planes)
    ng = nl + nr

    # 1. Test words
    words = proof["words"]
    req(isinstance(words, list) and len(words) >= 1, "empty words")
    seen_w = set()
    w_elig = []
    for wi, w in enumerate(words):
        req(isinstance(w, list) and len(w) == m, f"bad word length at {wi}")
        for x, o in enumerate(w):
            req(is_int(o) and 0 <= o < len(sridx[x]), f"bad outcome at word {wi}, pos {x}")
        tw = tuple(w)
        req(tw not in seen_w, f"duplicate test word {tw}")
        seen_w.add(tw)
        rm = 0
        for x, o in enumerate(tw):
            rm |= 1 << sridx[x][o]
        em = 0
        for li, inc in enumerate(line_inc):
            if inc & rm:
                em |= 1 << li
        em |= rm << nl
        w_elig.append(em)

    # 2. Single-word cuts
    cuts = proof["cuts"]
    req(isinstance(cuts, list), "cuts must be list")
    cut_H = []
    for ci, c in enumerate(cuts):
        w = c["word"]
        h = c["H"]
        req(isinstance(w, list) and len(w) == m, f"bad cut word {ci}")
        req(is_z6(h), f"bad cut H {ci}")
        for x, o in enumerate(w):
            req(is_int(o) and 0 <= o < len(sridx[x]), f"bad cut outcome {ci},{x}")
            req(psd_on_plane(planes[sridx[x][o]], h), f"cut {ci} NOT PSD on plane of setting {x}")
        cut_H.append(h)

    # 3. Prune certificates
    prunes = proof["prunes"]
    req(isinstance(prunes, list) and len(prunes) >= 1, "prunes must be nonempty list")
    prune_masks = []
    for pid, p in enumerate(prunes):
        masks = p["masks"]
        Hs = p["Hs"]
        cpairs = p["cuts"]
        req(isinstance(masks, list) and 1 <= len(masks) <= K, f"prune {pid} bad masks len")
        req(isinstance(Hs, list) and len(Hs) == len(masks), f"prune {pid} Hs/masks mismatch")
        req(isinstance(cpairs, list), f"prune {pid} bad cuts")
        for bi, (mk, h) in enumerate(zip(masks, Hs)):
            req(check_H_on_mask(h, mk, lines, planes), f"prune {pid} bin {bi} H not in C(mask)*")
        M = [0] * 6
        for h in Hs:
            for i in range(6):
                M[i] -= h[i]
        seen_ci = set()
        for pair in cpairs:
            req(isinstance(pair, list) and len(pair) == 2, f"prune {pid} bad cut pair")
            ci, coeff = pair
            req(is_int(ci) and 0 <= ci < len(cut_H), f"prune {pid} cut index out of range")
            req(ci not in seen_ci, f"prune {pid} duplicate cut index {ci}")
            seen_ci.add(ci)
            req(is_int(coeff) and coeff > 0, f"prune {pid} non-positive cut coeff {coeff}")
            ch = cut_H[ci]
            for i in range(6):
                M[i] -= coeff * ch[i]
        req(is_strictly_pd(M), f"prune {pid} M not strictly positive definite: {M}")
        prune_masks.append(masks)

    # 4. Iterative tree replay
    n_words = len(words)
    stack = [(proof["tree"], 0, ())]  # (node, placed_bitmask, bin_Es tuple)
    nB = nF = nP = 0
    while stack:
        node, placed, bins = stack.pop()
        req(isinstance(node, list) and len(node) >= 2, "malformed tree node")
        tag = node[0]
        if tag == "P":
            req(len(node) == 2 and is_int(node[1]) and 0 <= node[1] < len(prune_masks), "bad P node")
            pm = prune_masks[node[1]]
            req(match_subseteq(pm, bins), f"P node {node[1]} failed injective subseteq matching")
            nP += 1
        elif tag == "F":
            req(len(node) == 4, "bad F node len")
            wi, r, sub = node[1], node[2], node[3]
            req(is_int(wi) and 0 <= wi < n_words and not ((placed >> wi) & 1), f"F bad word {wi}")
            req(is_int(r) and 0 <= r < len(bins), f"F bad bin {r}")
            req((bins[r] & ~w_elig[wi]) == 0, f"F invalid: bin {r} not subseteq elig({wi})")
            nF += 1
            stack.append((sub, placed | (1 << wi), bins))
        elif tag == "B":
            req(len(node) == 3 and isinstance(node[2], list), "bad B node")
            wi, subs = node[1], node[2]
            req(is_int(wi) and 0 <= wi < n_words and not ((placed >> wi) & 1), f"B bad word {wi}")
            nb = len(bins)
            expected = nb + (1 if nb < K else 0)
            req(len(subs) == expected, f"B node word {wi}: got {len(subs)} children, expected {expected}")
            ew = w_elig[wi]
            np_mask = placed | (1 << wi)
            if nb < K:
                stack.append((subs[nb], np_mask, bins + (ew,)))
            for r in range(nb - 1, -1, -1):
                stack.append((subs[r], np_mask, bins[:r] + (bins[r] & ew,) + bins[r+1:]))
            nB += 1
        else:
            raise ValueError(f"unknown tree tag {tag}")

    return {"K": K, "min_cover_lb": K + 1, "n_words": n_words, "n_cuts": len(cuts),
            "n_prunes": len(prunes), "nodes_B": nB, "nodes_F": nF, "nodes_P": nP,
            "nodes_total": nB + nF + nP}


def verify_reversed_real5x11_upper_bound():
    """Verify from followup/real-analogue-game.json in exact Fraction/int arithmetic
    that both sides resolve I_3 and Alice's 5 bases exclude ALL 3^9 * 8^2 = 1,259,712
    full deterministic words of Bob's 11 settings (and no 4 of them suffice)."""
    gpath = ROOT / "followup" / "real-analogue-game.json"
    game = json.loads(gpath.read_text())
    req(len(game["alice"]) == 5 and len(game["bob"]) == 11, "unexpected setting counts")
    for side in ("alice", "bob"):
        for si, s in enumerate(game[side]):
            req(len(s) >= 3, f"{side}[{si}] too few outcomes")
            for o in s:
                v = o["vector"]
                w_num, w_den = o["weight"]
                req(is_int(w_num) and is_int(w_den) and w_num > 0 and w_den > 0, "bad weight")
                canon_ray(v)
            for i in range(3):
                for j in range(3):
                    tot = sum(Fraction(o["weight"][0], o["weight"][1]) * o["vector"][i] * o["vector"][j] for o in s)
                    req(tot == (1 if i == j else 0), f"{side}[{si}] fails completeness at ({i},{j})")

    int_rays = []
    r2i = {}
    sridx = []
    for s in game["bob"]:
        cur = []
        for o in s:
            rv = canon_ray(o["vector"])
            if rv not in r2i:
                r2i[rv] = len(int_rays)
                int_rays.append(rv)
            cur.append(r2i[rv])
        req(len(set(cur)) == len(cur), "duplicate ray within a Bob setting")
        sridx.append(tuple(cur))
    req([len(s) for s in sridx] == [3]*9 + [8, 8], "unexpected Bob outcome sizes")
    req(len(int_rays) == 37, f"expected 37 distinct Bob rays, got {len(int_rays)}")

    alice_orth = []
    for ab in game["alice"]:
        req(len(ab) == 3, "Alice setting not 3-outcome")
        vecs = [tuple(o["vector"]) for o in ab]
        for u, v in itertools.combinations(vecs, 2):
            req(dot(u, v) == 0, "Alice basis not orthogonal")
        ob = []
        for v in vecs:
            bm = 0
            for ri, rv in enumerate(int_rays):
                if dot(v, rv) == 0:
                    bm |= 1 << ri
            ob.append(bm)
        alice_orth.append(tuple(ob))

    # Exhaustive check of all 3^9 * 8^2 = 1,259,712 words
    checked_total = 0
    uncov_after_9 = 0
    for w9 in itertools.product(range(3), repeat=9):
        rm9 = 0
        for x, o in enumerate(w9):
            rm9 |= 1 << sridx[x][o]
        if any((rm9 & o0) and (rm9 & o1) and (rm9 & o2) for o0, o1, o2 in alice_orth):
            checked_total += 64
        else:
            uncov_after_9 += 1
            for r9 in sridx[9]:
                rm10 = rm9 | (1 << r9)
                for r10 in sridx[10]:
                    rm11 = rm10 | (1 << r10)
                    req(any((rm11 & o0) and (rm11 & o1) and (rm11 & o2) for o0, o1, o2 in alice_orth),
                        "uncovered word in reversed real 5x11!")
                    checked_total += 1
    req(checked_total == (3**9) * (8**2) == 1259712, "word count mismatch")
    # Confirm none of the 5 Alice bases is redundant
    for drop in range(5):
        sub_a = [alice_orth[i] for i in range(5) if i != drop]
        found_uncov = False
        for w9 in itertools.product(range(3), repeat=9):
            rm9 = 0
            for x, o in enumerate(w9):
                rm9 |= 1 << sridx[x][o]
            if any((rm9 & o0) and (rm9 & o1) and (rm9 & o2) for o0, o1, o2 in sub_a):
                continue
            for r9 in sridx[9]:
                rm10 = rm9 | (1 << r9)
                for r10 in sridx[10]:
                    rm11 = rm10 | (1 << r10)
                    if not any((rm11 & o0) and (rm11 & o1) and (rm11 & o2) for o0, o1, o2 in sub_a):
                        found_uncov = True
                        break
                if found_uncov:
                    break
            if found_uncov:
                break
        req(found_uncov, f"Alice basis {drop} was unexpectedly redundant")
    return int_rays, sridx, {"full_words_covered": checked_total, "prefixes_surviving_9_bases": uncov_after_9}


def verify_cert_obj(cert, check_upper=True):
    t0 = time.time()
    kind = cert["kind"]
    if kind == "reversed_real_5x11":
        if check_upper:
            int_rays, sridx, ub = verify_reversed_real5x11_upper_bound()
        else:
            game = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
            int_rays, r2i, sridx = [], {}, []
            for s in game["bob"]:
                cur = []
                for o in s:
                    rv = canon_ray(o["vector"])
                    if rv not in r2i:
                        r2i[rv] = len(int_rays); int_rays.append(rv)
                    cur.append(r2i[rv])
                sridx.append(tuple(cur))
            ub = None
        lines, line_inc, planes = build_exact_gens(int_rays)
        nl = len(lines)
        # Verify at_I 5-clique
        cl = cert["at_I_5clique"]
        w5 = cl["words"]
        req(isinstance(w5, list) and len(w5) == 5, "5-clique needs 5 words")
        e5 = []
        seen_w = set()
        for w in w5:
            req(isinstance(w, list) and len(w) == 11, "bad 5-clique word len")
            for x, o in enumerate(w):
                req(is_int(o) and 0 <= o < len(sridx[x]), "bad 5-clique outcome")
            tw = tuple(w)
            req(tw not in seen_w, "duplicate 5-clique word")
            seen_w.add(tw)
            rm = 0
            for x, o in enumerate(tw):
                rm |= 1 << sridx[x][o]
            em = 0
            for li, inc in enumerate(line_inc):
                if inc & rm:
                    em |= 1 << li
            e5.append(em | (rm << nl))
        pairs = cl["pairs"]
        req(isinstance(pairs, list) and len(pairs) == 10, "5-clique needs 10 pairs")
        seen_p = set()
        for p in pairs:
            i, j, h = p["i"], p["j"], p["H"]
            req(is_int(i) and is_int(j) and 0 <= i < j < 5, "bad pair indices")
            req((i, j) not in seen_p, "duplicate pair")
            seen_p.add((i, j))
            req(check_H_on_mask(h, e5[i] & e5[j], lines, planes), f"5-clique pair ({i},{j}) H not in C*")
            req(h[0] + h[1] + h[2] < 0, f"5-clique pair ({i},{j}) Tr(H) >= 0")
        req(len(seen_p) == 10, "missing pair in 5-clique")
        res = {"kind": kind, "nr": len(int_rays), "nl": nl, "at_I_5clique": "VERIFIED"}
        if ub is not None:
            res["upper_bound_5"] = ub
        if cert.get("all_state_proof") is not None:
            res["all_state"] = verify_all_state_tree(int_rays, sridx, lines, line_inc, planes, cert["all_state_proof"])
        res["sec"] = round(time.time() - t0, 3)
        return res

    elif kind == "real2_projective":
        r2_rays, r2_bases = build_real2_library_exact()
        idx = cert["idx"]
        req(isinstance(idx, list) and len(idx) == len(set(idx)) and all(is_int(b) and 0 <= b < 26 for b in idx),
            "invalid real2 idx")
        used = sorted({r for b in idx for r in r2_bases[b]})
        rmap = {r: i for i, r in enumerate(used)}
        int_rays = [r2_rays[r] for r in used]
        sridx = [tuple(rmap[r] for r in r2_bases[b]) for b in idx]
        # Verify orthogonality of every selected basis directly
        for b in sridx:
            req(len(b) == 3, "basis size != 3")
            for u, v in itertools.combinations(b, 2):
                req(dot(int_rays[u], int_rays[v]) == 0, "basis not orthogonal")
        lines, line_inc, planes = build_exact_gens(int_rays)
        as_res = verify_all_state_tree(int_rays, sridx, lines, line_inc, planes, cert["all_state_proof"])
        return {"kind": kind, "label": cert.get("label"), "idx": idx, "nr": len(int_rays), "nl": len(lines),
                "all_state": as_res, "sec": round(time.time() - t0, 3)}
    else:
        raise ValueError(f"unknown cert kind: {kind}")


def verify_real9_o3z_orbits():
    """Verify in exact integer arithmetic that projective O(3, Z) (order 24) preserves
    real2 and REAL9 = [1,2,3,4,5,6,7,12,13], partitioning the 17 ten-basis extensions
    into 3 orbits [1, 4, 12] and the 136 eleven-basis extensions into 11 orbits."""
    rays, bases = build_real2_library_exact()
    r2i = {r: i for i, r in enumerate(rays)}
    b2i = {frozenset(b): i for i, b in enumerate(bases)}
    real9 = [bi for bi, b in enumerate(bases)
             if sorted(sum(1 for c in rays[r] if c != 0) for r in b) == [1, 2, 2]]
    req(real9 == [1, 2, 3, 4, 5, 6, 7, 12, 13], f"unexpected REAL9: {real9}")
    perms = set()
    for p in itertools.permutations(range(3)):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                sg = (1, s1, s2)
                rmap = [r2i[canon_ray(tuple(sg[k] * r[p[k]] for k in range(3)))] for r in rays]
                bp = tuple(b2i[frozenset(rmap[ri] for ri in b)] for b in bases)
                req({bp[b] for b in real9} == set(real9), "O(3,Z) failed to preserve REAL9")
                perms.add(bp)
    req(len(perms) == 24, f"expected 24 perms, got {len(perms)}")
    others = [b for b in range(26) if b not in real9]
    def orbs(items):
        seen, out = set(), []
        for it in items:
            t = tuple(sorted(it))
            if t in seen: continue
            o = {tuple(sorted(bp[b] for b in t)) for bp in perms}
            seen |= o
            out.append((min(o), len(o)))
        return sorted(out)
    o10 = orbs([real9 + [b] for b in others])
    o11 = orbs([real9 + list(c) for c in itertools.combinations(others, 2)])
    req(sorted(sz for _, sz in o10) == [1, 4, 12], f"bad o10: {o10}")
    req(sum(sz for _, sz in o11) == 136 and len(o11) == 11, f"bad o11: {o11}")
    return o10, o11


def run_selftest(cert):
    """Run hostile mutations; every single mutation MUST raise ValueError."""
    muts = []

    if cert["kind"] == "reversed_real_5x11":
        # M1: break 5-clique trace < 0
        c1 = copy.deepcopy(cert)
        h = c1["at_I_5clique"]["pairs"][0]["H"]
        bump = -(h[0] + h[1] + h[2])
        h[0] += bump
        muts.append(("5clique_trace_zero", c1))
        # M2: break 5-clique H >= 0 on cone
        c2 = copy.deepcopy(cert)
        h = c2["at_I_5clique"]["pairs"][0]["H"]
        h[0] -= 10**12; h[1] -= 10**12; h[2] -= 10**12
        muts.append(("5clique_H_not_psd", c2))
        # M3: duplicate word in 5-clique
        c3 = copy.deepcopy(cert)
        c3["at_I_5clique"]["words"][1] = list(c3["at_I_5clique"]["words"][0])
        muts.append(("5clique_dup_word", c3))

    proof = cert.get("all_state_proof")
    if proof is not None:
        # M4: corrupt single-word cut (if any cuts)
        if proof["cuts"]:
            c4 = copy.deepcopy(cert)
            ch = c4["all_state_proof"]["cuts"][0]["H"]
            ch[0] -= 10**9; ch[1] -= 10**9; ch[2] -= 10**9
            muts.append(("cut_not_psd", c4))
            # M5: set positive cut coeff to 0 (if any prune uses a cut)
            for pid, p in enumerate(proof["prunes"]):
                if p["cuts"]:
                    c5 = copy.deepcopy(cert)
                    c5["all_state_proof"]["prunes"][pid]["cuts"][0][1] = 0
                    muts.append(("cut_coeff_zero", c5))
                    c5b = copy.deepcopy(cert)
                    c5b["all_state_proof"]["prunes"][pid]["cuts"][0][1] = -1
                    muts.append(("cut_coeff_neg", c5b))
                    break
        # M6: corrupt prune H so not in C(mask)*
        for pid, p in enumerate(proof["prunes"]):
            if p["masks"][0] != 0:
                c6 = copy.deepcopy(cert)
                h = c6["all_state_proof"]["prunes"][pid]["Hs"][0]
                h[0] -= 10**12; h[1] -= 10**12; h[2] -= 10**12
                muts.append(("prune_H_invalid", c6))
                break
        # M7: break Sylvester M > 0 by increasing diagonal of H_0
        c7 = copy.deepcopy(cert)
        h = c7["all_state_proof"]["prunes"][0]["Hs"][0]
        h[0] += 10**15; h[1] += 10**15; h[2] += 10**15
        muts.append(("prune_M_not_pd", c7))
        # M8: duplicate test word
        if len(proof["words"]) >= 2:
            c8 = copy.deepcopy(cert)
            c8["all_state_proof"]["words"][1] = list(c8["all_state_proof"]["words"][0])
            muts.append(("dup_test_word", c8))
        # M9: drop a branch child at root (if root is B)
        if proof["tree"][0] == "B":
            c9 = copy.deepcopy(cert)
            c9["all_state_proof"]["tree"][2].pop()
            muts.append(("drop_branch_child", c9))
        # M10: shrink prune mask by dropping a bit from first nonzero mask
        for pid, p in enumerate(proof["prunes"]):
            if p["masks"][0] != 0:
                c10 = copy.deepcopy(cert)
                c10["all_state_proof"]["prunes"][pid]["masks"][0] = 0
                muts.append(("shrink_prune_mask", c10))
                break
        # M11: float injected into H (type check)
        c11 = copy.deepcopy(cert)
        c11["all_state_proof"]["prunes"][0]["Hs"][0][0] = float(c11["all_state_proof"]["prunes"][0]["Hs"][0][0])
        muts.append(("float_in_H", c11))
        # M12: bool injected into H (type check, since isinstance(True, int) is True)
        c12 = copy.deepcopy(cert)
        c12["all_state_proof"]["prunes"][0]["Hs"][0][0] = True
        muts.append(("bool_in_H", c12))
        # M13: forged invalid F node replacing a B node after at least 1 bin exists
        if proof["tree"][0] == "B" and len(proof["tree"][2]) == 1 and proof["tree"][2][0][0] == "B":
            c13 = copy.deepcopy(cert)
            bnode = c13["all_state_proof"]["tree"][2][0]
            c13["all_state_proof"]["tree"][2][0] = ["F", bnode[1], 0, bnode[2][0]]
            muts.append(("forged_F_node", c13))
        # M14: boundary det(M) == 0 with m00 > 0 and m00*m11 - m01^2 > 0
        c14 = copy.deepcopy(cert)
        c14["all_state_proof"]["prunes"].append({"masks": [0], "Hs": [[-1, -1, 0, 0, 0, 0]], "cuts": []})
        muts.append(("prune_M_det_zero", c14))
        # M15: boundary 2x2 leading minor == 0 with m00 > 0
        c15 = copy.deepcopy(cert)
        c15["all_state_proof"]["prunes"].append({"masks": [0], "Hs": [[-1, -1, -1, -1, 0, 0]], "cuts": []})
        muts.append(("prune_M_minor2_zero", c15))
        # M16: unexpected extra field (e.g. unverified sym_cuts) rejected
        c16 = copy.deepcopy(cert)
        c16["all_state_proof"]["sym_cuts"] = []
        muts.append(("unexpected_proof_key", c16))

    rejected = 0
    for name, bad in muts:
        try:
            verify_cert_obj(bad, check_upper=False)
        except ValueError:
            rejected += 1
            continue
        raise AssertionError(f"NEGATIVE CONTROL FAILED: accepted mutation '{name}'!")
    return rejected, len(muts)


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled (omit -O).")
    args = sys.argv[1:]
    selftest = False
    check_orbits = False
    paths = []
    for a in args:
        if a == "--selftest":
            selftest = True
        elif a == "--check-real9-orbits":
            check_orbits = True
        else:
            paths.append(a)
    if check_orbits:
        o10, o11 = verify_real9_o3z_orbits()
        print(f"ORBITS OK: REAL9+1 -> {len(o10)} orbits {[s for _,s in o10]}; REAL9+2 -> {len(o11)} orbits {[s for _,s in o11]} (sum={sum(s for _,s in o11)})")
    verified_idx_lb = {}
    for p in paths:
        cert = json.loads(Path(p).read_text())
        res = verify_cert_obj(cert, check_upper=True)
        if selftest:
            rej, tot = run_selftest(cert)
            res["selftest_rejected"] = f"{rej}/{tot}"
        if cert["kind"] == "real2_projective":
            t_idx = tuple(sorted(cert["idx"]))
            verified_idx_lb[t_idx] = max(verified_idx_lb.get(t_idx, 0), res["all_state"]["min_cover_lb"])
        print(f"OK {Path(p).name}: {json.dumps(res)}")
    if check_orbits and paths:
        # Check whether the supplied certs exhaust all 11 O(3,Z) orbits of REAL9+2 (136 configs)
        # and hence all 3 orbits of REAL9+1 (17 configs) by monotonicity!
        rays, bases = build_real2_library_exact()
        r2i = {r: i for i, r in enumerate(rays)}
        b2i = {frozenset(b): i for i, b in enumerate(bases)}
        perms = []
        for p_perm in itertools.permutations(range(3)):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    sg = (1, s1, s2)
                    rmap = [r2i[canon_ray(tuple(sg[k] * r[p_perm[k]] for k in range(3)))] for r in rays]
                    perms.append(tuple(b2i[frozenset(rmap[ri] for ri in b)] for b in bases))
        cov11 = set()
        for t_idx, lb in verified_idx_lb.items():
            if len(t_idx) == 11 and lb >= 5:
                for bp in perms:
                    cov11.add(tuple(sorted(bp[b] for b in t_idx)))
        all11_reps = {rep for rep, _ in o11}
        req(all11_reps <= cov11, f"missing REAL9+2 orbits: {sorted(all11_reps - cov11)}")
        real9 = [1, 2, 3, 4, 5, 6, 7, 12, 13]
        others = [b for b in range(26) if b not in real9]
        all11_cfgs = {tuple(sorted(real9 + list(c))) for c in itertools.combinations(others, 2)}
        req(all11_cfgs <= cov11, "not all 136 REAL9+2 configs covered")
        # Confirm every REAL9+1 config embeds in some covered REAL9+2 config
        all10_cfgs = [tuple(sorted(real9 + [b])) for b in others]
        for c10 in all10_cfgs:
            req(any(set(c10) < set(c11) for c11 in all11_cfgs), f"10-config {c10} missing superset")
        # Confirm REAL9 >= 6 covers all 9 eight-basis subsets >= 6
        req(verified_idx_lb.get(tuple(real9), 0) >= 6, "missing REAL9 >= 6 certificate")
        print(f"COVERAGE OK: 136/136 REAL9+2 (lb>=5), 17/17 REAL9+1 (lb>=5), 1/1 REAL9 (lb>=6), 9/9 REAL9_sub8 (lb>=6) -> 163/163 projective configs + reversed 5x11 certified EXACT over all states!")


if __name__ == "__main__":
    main()
