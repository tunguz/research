#!/usr/bin/env python3
"""PC-1816 Round 7 INDEPENDENT zero-shared-import exact verifier for `real2` pure-Z bundles.

Algorithmically independent from `verify_real2_z_r7.py`:
  - Independently constructs the 49 primitive integer rays of {0, +-1, +-2}^3 \\ {0},
    the 26 unordered orthogonal triples (orthonormal bases), and the full 48-element signed
    permutation group O(3, Z) (explicitly asserting Q^T Q = I_3, det(Q) in {-1, +1}, and
    group closure of the 24 projective basis permutations modulo +-I_3).
  - Accumulates full 3x3 integer symmetric matrices explicitly (not 6-tuples).
  - Verifies strict positive-definiteness via exact fraction-free 3x3 INTEGER BAREISS
    elimination (checking strict positivity of all three pivots AND exact zero remainder
    on the division step `(p2 * b22 - b12^2) % p1 == 0`).
  - Verifies orthogonal-complement PSD using an independent basis-selection order
    (z, y, x instead of x, y, z) and explicit 2x2 Gram matrix projection P^T H P.

Soundness over all complex two-qutrit states and finite complex POVMs holds via the
real-part projection R_{y,b} = (F_{y,b} + F_{y,b}^T) / 2 = Re(F_{y,b}) for Hermitian PSD
F_{y,b} = Tr_B((I x E_{y,b}) rho): since every Alice ray a is in R^3, Im(F_{y,b}) is real
skew-symmetric (a^T Im(F_{y,b}) a = 0), so a^T F_{y,b} a = 0 <=> a^T R_{y,b} a = 0, and
sum_b R_{y,b} = Re(rho_A) = G_R >= 0 with Tr(G_R) = 1.

ZERO repository or third-party imports (stock Python 3.9+ stdlib only).
Rejects `python3 -O` and `PYTHONOPTIMIZE`. Enforces explicit `K == 44 // m` for `7 <= m <= 11`.
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from pathlib import Path


class AuditError(Exception):
    pass


def assert_ok(cond, msg):
    if not cond:
        raise AuditError(msg)


def enforce_debug_mode():
    if not __debug__:
        raise SystemExit("ERROR: Assertions disabled (-O forbidden).")
    env = os.environ.get("PYTHONOPTIMIZE", "")
    if env not in ("", "0"):
        raise SystemExit(f"ERROR: PYTHONOPTIMIZE={env!r} forbidden.")


def strict_loads(raw_text):
    def pairs_hook(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise AuditError(f"duplicate JSON key {k!r}")
            d[k] = v
        return d

    def bad_const(c):
        raise AuditError(f"invalid JSON constant {c!r}")

    return json.loads(raw_text, object_pairs_hook=pairs_hook, parse_constant=bad_const)


def exact_int(x):
    return type(x) is int


def z6_to_mat3(vec):
    assert_ok(type(vec) is list and len(vec) == 6 and all(exact_int(c) for c in vec),
              "expected length-6 integer list")
    a00, a11, a22, a01, a02, a12 = vec
    return [
        [a00, a01, a02],
        [a01, a11, a12],
        [a02, a12, a22],
    ]


def mat3_sub_scaled(acc, mat, scale=1):
    for r in range(3):
        ar = acc[r]
        mr = mat[r]
        for c in range(3):
            ar[c] -= scale * mr[c]


def bareiss_pd_3x3(A):
    """Exact fraction-free integer Bareiss elimination for strict PD of a 3x3 symmetric integer matrix."""
    assert_ok(len(A) == 3 and all(len(row) == 3 for row in A), "not 3x3")
    assert_ok(A[0][1] == A[1][0] and A[0][2] == A[2][0] and A[1][2] == A[2][1], "not symmetric")
    # Stage 0 -> pivot 1 = A[0][0]
    p1 = A[0][0]
    if p1 <= 0:
        return False
    # Stage 1 (divisor p0 = 1)
    b11 = A[0][0] * A[1][1] - A[1][0] * A[0][1]
    b12 = A[0][0] * A[1][2] - A[1][0] * A[0][2]
    b21 = A[0][0] * A[2][1] - A[2][0] * A[0][1]
    b22 = A[0][0] * A[2][2] - A[2][0] * A[0][2]
    assert_ok(b12 == b21, "Bareiss symmetry lost")
    p2 = b11
    if p2 <= 0:
        return False
    # Stage 2 (exact integer division by p1 guaranteed by Sylvester/Bareiss identity)
    num = b11 * b22 - b21 * b12
    assert_ok(num % p1 == 0, "Bareiss non-exact remainder (impossible for integer matrix!)")
    p3 = num // p1
    return p3 > 0


def vec_dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def vec_cross(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def normalize_prim(v):
    x, y, z = v
    g = math.gcd(abs(x), math.gcd(abs(y), abs(z)))
    assert_ok(g > 0, "zero integer vector")
    x //= g
    y //= g
    z //= g
    if x < 0 or (x == 0 and y < 0) or (x == 0 and y == 0 and z < 0):
        return (-x, -y, -z)
    return (x, y, z)


def quad_mat3(u, H):
    t0 = H[0][0] * u[0] + H[0][1] * u[1] + H[0][2] * u[2]
    t1 = H[1][0] * u[0] + H[1][1] * u[1] + H[1][2] * u[2]
    t2 = H[2][0] * u[0] + H[2][1] * u[1] + H[2][2] * u[2]
    return u[0] * t0 + u[1] * t1 + u[2] * t2


def psd_on_plane_mat3(uv, H):
    """Explicit 2x2 Gram matrix P^T H P PSD check via integer 2x2 Bareiss."""
    u, v = uv
    hu = (
        H[0][0] * u[0] + H[0][1] * u[1] + H[0][2] * u[2],
        H[1][0] * u[0] + H[1][1] * u[1] + H[1][2] * u[2],
        H[2][0] * u[0] + H[2][1] * u[1] + H[2][2] * u[2],
    )
    g00 = u[0] * hu[0] + u[1] * hu[1] + u[2] * hu[2]
    if g00 < 0:
        return False
    g10 = v[0] * hu[0] + v[1] * hu[1] + v[2] * hu[2]
    g11 = quad_mat3(v, H)
    if g11 < 0:
        return False
    return g00 * g11 - g10 * g10 >= 0


def indep_plane_basis(a):
    # Reverse probe order (e_2, e_1, e_0) relative to primary verifier
    for axis in ((0, 0, 1), (0, 1, 0), (1, 0, 0)):
        w1 = vec_cross(axis, a)
        if w1 != (0, 0, 0):
            u = normalize_prim(w1)
            v = normalize_prim(vec_cross(u, a))
            assert_ok(vec_dot(a, u) == 0 and vec_dot(a, v) == 0 and vec_cross(u, v) != (0, 0, 0),
                      "invalid orthogonal complement basis")
            return (u, v)
    raise AuditError("zero ray in indep_plane_basis")


def build_independent_real2():
    # Match exact enumeration order of real2 canonical rays: product((0,1,-1,2,-2), repeat=3)
    rays = []
    seen = set()
    for trip in itertools.product((0, 1, -1, 2, -2), repeat=3):
        if trip == (0, 0, 0):
            continue
        p = normalize_prim(trip)
        if p not in seen:
            seen.add(p)
            rays.append(p)
    assert_ok(len(rays) == 49, f"expected 49 rays, got {len(rays)}")

    bases = []
    for i in range(49):
        ri = rays[i]
        for j in range(i + 1, 49):
            rj = rays[j]
            if vec_dot(ri, rj) != 0:
                continue
            for k in range(j + 1, 49):
                rk = rays[k]
                if vec_dot(ri, rk) == 0 and vec_dot(rj, rk) == 0:
                    bases.append((i, j, k))
    assert_ok(len(bases) == 26, f"expected 26 bases, got {len(bases)}")

    rmap = {r: i for i, r in enumerate(rays)}
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}

    # Construct all 48 matrices Q in O(3, Z) and explicitly verify orthogonality + det in {+1, -1}
    mat_count = 0
    proj_bperms = set()
    for p in itertools.permutations((0, 1, 2)):
        for s in itertools.product((-1, 1), repeat=3):
            Q = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
            for r in range(3):
                Q[r][p[r]] = s[r]
            # Verify Q^T Q == I_3
            for c1 in range(3):
                for c2 in range(3):
                    ip = sum(Q[r][c1] * Q[r][c2] for r in range(3))
                    assert_ok(ip == (1 if c1 == c2 else 0), "matrix not orthogonal")
            det = (Q[0][0] * (Q[1][1] * Q[2][2] - Q[1][2] * Q[2][1])
                   - Q[0][1] * (Q[1][0] * Q[2][2] - Q[1][2] * Q[2][0])
                   + Q[0][2] * (Q[1][0] * Q[2][1] - Q[1][1] * Q[2][0]))
            assert_ok(det in (-1, 1), "det not +-1")
            mat_count += 1
            rimg = [
                rmap[normalize_prim((
                    Q[0][0] * v[0] + Q[0][1] * v[1] + Q[0][2] * v[2],
                    Q[1][0] * v[0] + Q[1][1] * v[1] + Q[1][2] * v[2],
                    Q[2][0] * v[0] + Q[2][1] * v[1] + Q[2][2] * v[2],
                ))]
                for v in rays
            ]
            bp = tuple(bmap[frozenset((rimg[a], rimg[b], rimg[c]))] for a, b, c in bases)
            proj_bperms.add(bp)
    assert_ok(mat_count == 48, f"expected 48 O(3,Z) matrices, got {mat_count}")
    assert_ok(len(proj_bperms) == 24, f"expected 24 projective perms, got {len(proj_bperms)}")
    # Verify group closure under composition
    bp_list = sorted(proj_bperms)
    for g in bp_list:
        for h in bp_list:
            comp = tuple(g[h[i]] for i in range(26))
            assert_ok(comp in proj_bperms, "O(3,Z) projective basis group not closed")

    planes = [indep_plane_basis(r) for r in rays]
    return rays, bases, planes, bp_list


def special_lines_for_used(rays, used):
    loc = [rays[r] for r in used]
    seen = {}
    lines = []
    for i in range(len(loc)):
        for j in range(i + 1, len(loc)):
            c = normalize_prim(vec_cross(loc[i], loc[j]))
            if c not in seen:
                seen[c] = len(lines)
                lines.append(c)
    inc = []
    for lv in lines:
        mask = 0
        deg = 0
        for ri, rv in enumerate(loc):
            if vec_dot(lv, rv) == 0:
                mask |= 1 << ri
                deg += 1
        assert_ok(deg >= 2, "special line degree < 2")
        inc.append(mask)
    return lines, inc


def exists_injective_subset_match(pattern_masks, bin_masks):
    """Check if there is an injective map f: {0..len(pattern)-1} -> {0..len(bins)-1}
    such that bin_masks[f(i)] <= pattern_masks[i] (bitwise subset) for all i."""
    k = len(pattern_masks)
    nb = len(bin_masks)
    if k == 0:
        return True
    if k > nb:
        return False
    # Augmenting-path bipartite matching (independent of recursive bitmask DFS)
    adj = [[r for r in range(nb) if (bin_masks[r] & ~pattern_masks[i]) == 0] for i in range(k)]
    match_r = [-1] * nb

    def aug(u, vis):
        for r in adj[u]:
            if vis[r]:
                continue
            vis[r] = True
            if match_r[r] == -1 or aug(match_r[r], vis):
                match_r[r] = u
                return True
        return False

    for u in range(k):
        if not aug(u, [False] * nb):
            return False
    return True


def validate_word(w, sgr):
    assert_ok(type(w) is list and len(w) == len(sgr), "bad word length/type")
    for o, bas in zip(w, sgr):
        assert_ok(exact_int(o) and 0 <= o < len(bas), "bad word outcome")


def audit_proof(rays, planes, sgr, expected_K, proof):
    assert_ok(type(proof) is dict and type(proof.get("type")) is str, "bad proof dict")
    kind = proof["type"]

    if kind == "empty_W":
        assert_ok(set(proof.keys()) == {"type", "cuts"}, "bad empty_W keys")
        cuts = proof["cuts"]
        assert_ok(type(cuts) is list and len(cuts) >= 1, "empty cuts")
        M = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
        for item in cuts:
            assert_ok(type(item) is list and len(item) == 2, "bad cut item")
            w, h6 = item
            validate_word(w, sgr)
            H = z6_to_mat3(h6)
            for o, bas in zip(w, sgr):
                assert_ok(psd_on_plane_mat3(planes[bas[o]], H), "empty_W cut not PSD on ray^perp")
            mat3_sub_scaled(M, H, 1)
        assert_ok(bareiss_pd_3x3(M), "empty_W Bareiss PD check failed")
        return ("empty_W", 0, 0, 0)

    if kind == "clique":
        assert_ok(set(proof.keys()) == {"type", "K", "words", "cuts", "pairs"}, "bad clique keys")
        K = proof["K"]
        assert_ok(exact_int(K) and K == expected_K and K >= 1, "bad clique K")
        used = sorted({r for bas in sgr for r in bas})
        g2l = {r: i for i, r in enumerate(used)}
        lines, l_inc = special_lines_for_used(rays, used)
        words = proof["words"]
        assert_ok(type(words) is list and len(words) == K + 1, "bad clique word count")
        seen_w = set()
        rmasks = []
        for w in words:
            validate_word(w, sgr)
            tw = tuple(w)
            assert_ok(tw not in seen_w, "duplicate clique word")
            seen_w.add(tw)
            rm = 0
            for o, bas in zip(tw, sgr):
                rm |= 1 << g2l[bas[o]]
            rmasks.append(rm)
        cuts = proof["cuts"]
        assert_ok(type(cuts) is list, "bad cuts")
        cut_mats = []
        for item in cuts:
            assert_ok(type(item) is list and len(item) == 2, "bad cut entry")
            w, h6 = item
            validate_word(w, sgr)
            H = z6_to_mat3(h6)
            for o, bas in zip(w, sgr):
                assert_ok(psd_on_plane_mat3(planes[bas[o]], H), "clique cut plane failed")
            cut_mats.append(H)
        pairs = proof["pairs"]
        assert_ok(type(pairs) is list and len(pairs) == (K + 1) * K // 2, "bad clique pair count")
        seen_p = set()
        for entry in pairs:
            assert_ok(type(entry) is list and len(entry) == 4, "bad pair shape")
            i, j, h6, cp = entry
            assert_ok(exact_int(i) and exact_int(j) and 0 <= i < j < K + 1 and (i, j) not in seen_p,
                      "bad clique pair index")
            seen_p.add((i, j))
            H = z6_to_mat3(h6)
            assert_ok(type(cp) is list, "bad cp")
            ri, rj = rmasks[i], rmasks[j]
            for lv, inc in zip(lines, l_inc):
                if (inc & ri) and (inc & rj):
                    assert_ok(quad_mat3(lv, H) >= 0, "clique pair line < 0")
            shared = ri & rj
            for li_r in range(len(used)):
                if (shared >> li_r) & 1:
                    assert_ok(psd_on_plane_mat3(planes[used[li_r]], H), "clique pair plane failed")
            M = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
            mat3_sub_scaled(M, H, 1)
            used_c = set()
            for c_ent in cp:
                assert_ok(type(c_ent) is list and len(c_ent) == 2, "bad cp item")
                ci, cc = c_ent
                assert_ok(exact_int(ci) and 0 <= ci < len(cut_mats) and ci not in used_c
                          and exact_int(cc) and cc > 0, "bad cp coeff/ref")
                used_c.add(ci)
                mat3_sub_scaled(M, cut_mats[ci], cc)
            assert_ok(bareiss_pd_3x3(M), "clique pair Bareiss PD failed")
        return ("clique", 0, 0, 0)

    if kind == "tree":
        assert_ok(set(proof.keys()) == {"type", "K", "words", "cuts", "prunes", "tree"}, "bad tree keys")
        K = proof["K"]
        assert_ok(exact_int(K) and K == expected_K and K >= 1, "bad tree K")
        used = sorted({r for bas in sgr for r in bas})
        nr = len(used)
        g2l = {r: i for i, r in enumerate(used)}
        lines, l_inc = special_lines_for_used(rays, used)
        nl = len(lines)
        loc_pl = [planes[r] for r in used]

        words = proof["words"]
        assert_ok(type(words) is list and len(words) >= 1, "empty tree words")
        seen_w = set()
        elig = []
        for w in words:
            validate_word(w, sgr)
            tw = tuple(w)
            assert_ok(tw not in seen_w, "duplicate tree word")
            seen_w.add(tw)
            rm = 0
            for o, bas in zip(tw, sgr):
                rm |= 1 << g2l[bas[o]]
            em = rm << nl
            for li, inc in enumerate(l_inc):
                if inc & rm:
                    em |= 1 << li
            elig.append(em)

        cuts = proof["cuts"]
        assert_ok(type(cuts) is list, "bad cuts")
        cut_mats = []
        for item in cuts:
            assert_ok(type(item) is list and len(item) == 2, "bad cut item")
            w, h6 = item
            validate_word(w, sgr)
            H = z6_to_mat3(h6)
            for o, bas in zip(w, sgr):
                assert_ok(psd_on_plane_mat3(planes[bas[o]], H), "tree cut plane failed")
            cut_mats.append(H)

        prunes = proof["prunes"]
        assert_ok(type(prunes) is list and len(prunes) >= 1, "empty prunes")
        pmasks = []
        base_mats = []
        base_pd_ok = set()
        checked_mh = set()
        limit_mask = 1 << (nl + nr)
        line_bits = (1 << nl) - 1
        for pr in prunes:
            assert_ok(type(pr) is list and len(pr) == 3, "bad prune entry")
            masks, hs, cp = pr
            assert_ok(type(masks) is list and 0 <= len(masks) <= K
                      and type(hs) is list and len(hs) == len(masks)
                      and type(cp) is list, "bad prune fields")
            M = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
            for mk, h6 in zip(masks, hs):
                assert_ok(exact_int(mk) and 0 <= mk < limit_mask, "bad prune mask")
                H = z6_to_mat3(h6)
                hk = (mk, tuple(h6))
                if hk not in checked_mh:
                    lm = mk & line_bits
                    while lm:
                        lb = lm & -lm
                        assert_ok(quad_mat3(lines[lb.bit_length() - 1], H) >= 0, "prune line < 0")
                        lm ^= lb
                    pm = mk >> nl
                    while pm:
                        lb = pm & -pm
                        assert_ok(psd_on_plane_mat3(loc_pl[lb.bit_length() - 1], H), "prune plane fail")
                        pm ^= lb
                    checked_mh.add(hk)
                mat3_sub_scaled(M, H, 1)
            used_c = set()
            for c_ent in cp:
                assert_ok(type(c_ent) is list and len(c_ent) == 2, "bad prune cp item")
                ci, cc = c_ent
                assert_ok(exact_int(ci) and 0 <= ci < len(cut_mats) and ci not in used_c
                          and exact_int(cc) and cc > 0, "bad prune cp coeff/ref")
                used_c.add(ci)
                mat3_sub_scaled(M, cut_mats[ci], cc)
            pmasks.append(masks)
            base_mats.append(M)

        nw = len(words)
        stack = [(proof["tree"], 0, (), ())]
        nodes = 0
        nG = 0
        max_gd = 0
        ref_pids = set()
        while stack:
            nd, placed_bm, bins, gstack = stack.pop()
            assert_ok(type(nd) is list and len(nd) >= 2 and type(nd[0]) is str, "bad node")
            nodes += 1
            if len(gstack) > max_gd:
                max_gd = len(gstack)
            tag = nd[0]
            if tag == "P":
                assert_ok(len(nd) in (2, 3) and exact_int(nd[1]) and 0 <= nd[1] < len(pmasks), "bad P node")
                pid = nd[1]
                ref_pids.add(pid)
                assert_ok(exists_injective_subset_match(pmasks[pid], bins), "P matching failed")
                if len(nd) == 2:
                    if pid not in base_pd_ok:
                        assert_ok(bareiss_pd_3x3(base_mats[pid]), "P Bareiss PD failed")
                        base_pd_ok.add(pid)
                else:
                    gp = nd[2]
                    assert_ok(type(gp) is list and len(gp) >= 1, "bad P g_refs")
                    M = [row[:] for row in base_mats[pid]]
                    used_g = set()
                    for g_ent in gp:
                        assert_ok(type(g_ent) is list and len(g_ent) == 2, "bad g_ref item")
                        gi, gc = g_ent
                        assert_ok(exact_int(gi) and 0 <= gi < len(gstack) and gi not in used_g
                                  and exact_int(gc) and gc > 0, "bad g_ref index/coeff")
                        used_g.add(gi)
                        mat3_sub_scaled(M, gstack[gi], gc)
                    assert_ok(bareiss_pd_3x3(M), "P+G Bareiss PD failed")
            elif tag == "G":
                assert_ok(len(nd) == 4, "bad G arity")
                L6 = nd[1]
                Lmat = z6_to_mat3(L6)
                assert_ok(any(x != 0 for x in L6), "zero G-split hyperplane")
                neg_Lmat = [[-Lmat[r][c] for c in range(3)] for r in range(3)]
                nG += 1
                stack.append((nd[3], placed_bm, bins, gstack + (neg_Lmat,)))
                stack.append((nd[2], placed_bm, bins, gstack + (Lmat,)))
            elif tag == "F":
                assert_ok(len(nd) == 4, "bad F arity")
                wi, r_idx, child = nd[1], nd[2], nd[3]
                assert_ok(exact_int(wi) and 0 <= wi < nw and not ((placed_bm >> wi) & 1), "bad F word")
                assert_ok(exact_int(r_idx) and 0 <= r_idx < len(bins)
                          and (bins[r_idx] & ~elig[wi]) == 0, "bad F containment")
                stack.append((child, placed_bm | (1 << wi), bins, gstack))
            elif tag == "B":
                assert_ok(len(nd) == 3 and type(nd[2]) is list, "bad B node")
                wi, kids = nd[1], nd[2]
                assert_ok(exact_int(wi) and 0 <= wi < nw and not ((placed_bm >> wi) & 1), "bad B word")
                nb = len(bins)
                assert_ok(len(kids) == nb + (1 if nb < K else 0), "bad B child count")
                ew = elig[wi]
                npb = placed_bm | (1 << wi)
                if nb < K:
                    stack.append((kids[nb], npb, bins + (ew,), gstack))
                for r_idx in range(nb - 1, -1, -1):
                    stack.append((kids[r_idx], npb,
                                  bins[:r_idx] + (bins[r_idx] & ew,) + bins[r_idx + 1:], gstack))
            else:
                raise AuditError(f"unknown tree tag {tag!r}")
        assert_ok(len(ref_pids) == len(pmasks), "unreferenced prune entry")
        return ("tree", nodes, nG, max_gd)

    raise AuditError(f"unknown proof type {kind!r}")


def run_indep_selftest(rays, bases, planes):
    ok = 0

    def reject(label, fn):
        nonlocal ok
        try:
            fn()
        except AuditError:
            ok += 1
            return
        raise AssertionError(f"INDEP NEG CTRL NOT REJECTED: {label}")

    assert_ok(bareiss_pd_3x3([[3, 1, 1], [1, 3, 1], [1, 1, 3]]), "valid PD failed Bareiss")
    assert_ok(bareiss_pd_3x3([[7, 2, -3], [2, 5, 1], [-3, 1, 6]]), "valid PD 2 failed Bareiss")
    for bad in (
        [[0, 0, 0], [0, 1, 0], [0, 0, 1]],
        [[1, 1, 0], [1, 1, 0], [0, 0, 1]],
        [[2, 1, 1], [1, 2, 2], [1, 2, 2]],
        [[1, 0, 2], [0, 1, 0], [2, 0, 1]],
        [[-2, 0, 0], [0, 2, 0], [0, 0, 2]],
    ):
        assert_ok(not bareiss_pd_3x3(bad), "non-PD passed Bareiss")
        ok += 1
    reject("dup_key", lambda: strict_loads('{"k":1,"k":2}'))
    reject("nan_const", lambda: strict_loads('{"k":NaN}'))
    reject("inf_const", lambda: strict_loads('{"k":Infinity}'))
    sgr = [bases[i] for i in range(11)]
    reject("zero_G_L", lambda: audit_proof(rays, planes, sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*11], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [0]*6, ["P", 0, [[0, 1]]], ["P", 0, [[0, 1]]]],
    }))
    reject("wrong_sign_G", lambda: audit_proof(rays, planes, sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*11], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [1, 1, 1, 0, 0, 0], ["P", 0, [[0, 1]]], ["P", 0, [[0, 1]]]],
    }))
    reject("dup_gi", lambda: audit_proof(rays, planes, sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*11], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [-1, -1, -1, 0, 0, 0], ["P", 0, [[0, 1], [0, 1]]], ["P", 0, [[0, 1]]]],
    }))
    reject("zero_gc", lambda: audit_proof(rays, planes, sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*11], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [-1, -1, -1, 0, 0, 0], ["P", 0, [[0, 0]]], ["P", 0, [[0, 1]]]],
    }))
    reject("bool_int", lambda: z6_to_mat3([True, 1, 1, 0, 0, 0]))
    reject("float_int", lambda: z6_to_mat3([1.0, 1, 1, 0, 0, 0]))
    reject("none_int", lambda: z6_to_mat3([None, 1, 1, 0, 0, 0]))
    reject("bad_match", lambda: assert_ok(exists_injective_subset_match([0b11, 0b11], [0b10, 0b100]), "no"))
    reject("wrong_K", lambda: audit_proof(rays, planes, sgr, 4, {
        "type": "tree", "K": 5, "words": [[0]*11], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["P", 0],
    }))
    return ok


def main():
    enforce_debug_mode()
    args = sys.argv[1:]
    do_st = "--selftest" in args
    paths = [a for a in args if a != "--selftest"]
    assert_ok(len(paths) >= 1, "usage: independent_verify_real2_bareiss_r7.py [--selftest] <bundle.json[.gz]> ...")

    t_all = time.time()
    rays, bases, planes, bp_list = build_independent_real2()
    seen_orbs = set()
    tot_orbs = 0
    tot_cfgs = 0
    tot_nodes = 0
    tot_ng = 0
    tot_max_gd = 0
    for pstr in paths:
        t0 = time.time()
        p = Path(pstr)
        if p.suffix == ".gz":
            with gzip.open(p, "rt", encoding="utf-8") as fh:
                raw = fh.read()
        else:
            raw = p.read_text(encoding="utf-8")
        obj = strict_loads(raw)
        assert_ok(type(obj) is dict and set(obj.keys()) == {"kind", "entries"}, "bad bundle keys")
        assert_ok(obj["kind"] == "real2_all_state_bundle_z6", f"bad kind {obj['kind']!r}")
        ents = obj["entries"]
        assert_ok(type(ents) is list and len(ents) >= 1, "bad entries")
        tc = Counter()
        s_cfgs = 0; s_nodes = 0; s_ng = 0; s_gd = 0
        for ei, ent in enumerate(ents):
            assert_ok(type(ent) is dict and set(ent.keys()) == {"tag", "idx", "m", "K", "orbit_size", "proof"},
                      f"entry {ei} bad keys")
            tag, idx, m, K, sz, pr = ent["tag"], ent["idx"], ent["m"], ent["K"], ent["orbit_size"], ent["proof"]
            assert_ok(type(tag) is str and len(tag) >= 1 and exact_int(m) and 7 <= m <= 11
                      and exact_int(K) and K == 44 // m, f"entry {ei} bad header/K")
            assert_ok(type(idx) is list and len(idx) == m and idx == sorted(set(idx))
                      and all(exact_int(b) and 0 <= b < 26 for b in idx), f"entry {ei} bad idx")
            orb = {tuple(sorted(g[b] for b in idx)) for g in bp_list}
            assert_ok(exact_int(sz) and sz == len(orb), f"entry {ei} orbit_size mismatch")
            co = min(orb)
            assert_ok(co not in seen_orbs, f"duplicate orbit across bundles: {idx}")
            seen_orbs.add(co)
            sgr = [bases[b] for b in idx]
            pt, nd, ng, mgd = audit_proof(rays, planes, sgr, K, pr)
            tc[pt] += 1; s_cfgs += sz; s_nodes += nd; s_ng += ng
            if mgd > s_gd:
                s_gd = mgd
        tot_orbs += len(ents); tot_cfgs += s_cfgs; tot_nodes += s_nodes; tot_ng += s_ng
        if s_gd > tot_max_gd:
            tot_max_gd = s_gd
        print(f"[INDEP-BAREISS PASS] {p.name}: orbits={len(ents)} cfgs={s_cfgs} "
              f"types={dict(sorted(tc.items()))} nodes={s_nodes} G_splits={s_ng} "
              f"max_gd={s_gd} ({time.time() - t0:.2f}s)")
    print(f"[INDEP-BAREISS SUMMARY] {len(paths)} shard(s): orbits={tot_orbs} cfgs={tot_cfgs} "
          f"nodes={tot_nodes:,} G_splits={tot_ng} max_gd={tot_max_gd} ({time.time() - t_all:.2f}s)")
    if do_st:
        nc = run_indep_selftest(rays, bases, planes)
        print(f"[INDEP-BAREISS SELFTEST PASS] {nc}/{nc} negative controls rejected with AuditError.")


if __name__ == "__main__":
    main()
