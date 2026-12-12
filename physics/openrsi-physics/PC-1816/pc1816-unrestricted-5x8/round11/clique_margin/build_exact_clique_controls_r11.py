#!/usr/bin/env python3
"""Build self-contained zero-float exact clique-margin controls for Round 11 Line 1.

Constructs certs/exact_clique_controls_r11.json.gz certifying at G = I_3/3:
  1. Cabello 5x9 (Z[sqrt(-3)]):
       - Exact 9-clique (36 exact Z[sqrt(-3)] duals H_ij in K_2^* with Tr(H_ij) < 0)
         => exact rational lower bound Phi_9^2 > 0 (omega >= 9)
       - Exact 9-ONB Bob cover of all 243/243 words => Phi_10 = 0 (omega <= 9)
  2. Real 5x11 (pure Z):
       - Exact 10-clique (45 exact Z duals H_ij in K_2^* with Tr(H_ij) < 0)
         => exact rational lower bound Phi_10^2 > 0 (omega >= 10)
       - Exact 10-clique cover of J (10 pairwise-compatible word groups covering all
         243/243 words, every pair certified by exact O(3,Z)-mapped K_2 decomposition)
         => Phi_11 = 0 (omega <= 10)
  3. E57 [0, 10, 11, 16, 21] (Z[sqrt(-3)]):
       - Exact 15-clique (105 exact Z[sqrt(-3)] duals H_ij in K_2^* with Tr(H_ij) < 0)
         => exact rational lower bound Phi_15^2 > 0 (omega >= 15)
       - Exact 15-cover of all 243/243 words (9 Cabello ONBs covering 231/243 + 6 exact
         Z[sqrt(-3)] K_2-decomposed compatible pairs covering the 12 residual words)
         => Phi_16 = 0 (omega <= 15)
"""

import gzip
import itertools
import json
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "search"))
from e57_search import e57, bases_of  # only used by offline builder, never by verifier!


# ==================== Exact Z[sqrt(-3)] arithmetic: (a, b) = a + b*sqrt(-3) ====================
def c_add(u, v): return (u[0] + v[0], u[1] + v[1])
def c_sub(u, v): return (u[0] - v[0], u[1] - v[1])
def c_mul(u, v): return (u[0]*v[0] - 3*u[1]*v[1], u[0]*v[1] + u[1]*v[0])
def c_conj(u): return (u[0], -u[1])
def c_abs2(u): return u[0]*u[0] + 3*u[1]*u[1]
def c_scale(u, s): return (u[0]*s, u[1]*s)
def v_dot(u, v):
    s = (0, 0)
    for a, b in zip(u, v):
        s = c_add(s, c_mul(c_conj(a), b))
    return s
def v_cross_conj(u, v):
    c0 = c_sub(c_mul(u[1], v[2]), c_mul(u[2], v[1]))
    c1 = c_sub(c_mul(u[2], v[0]), c_mul(u[0], v[2]))
    c2 = c_sub(c_mul(u[0], v[1]), c_mul(u[1], v[0]))
    return (c_conj(c0), c_conj(c1), c_conj(c2))
def v_is_zero(u): return all(a == 0 and b == 0 for a, b in u)
def v_parallel(u, v): return v_is_zero(v_cross_conj(u, v))
def v_reduce(u):
    g = 0
    for a, b in u:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g <= 1:
        return u
    return tuple((a // g, b // g) for a, b in u)


def h9_to_mat(h):
    return [
        [(h[0], 0),    (h[3], h[4]),   (h[5], h[6])],
        [(h[3], -h[4]), (h[1], 0),     (h[7], h[8])],
        [(h[5], -h[6]), (h[7], -h[8]), (h[2], 0)],
    ]


def quad_form(H, u, v):
    s = (0, 0)
    for i in range(3):
        t = (0, 0)
        for j in range(3):
            t = c_add(t, c_mul(H[i][j], v[j]))
        s = c_add(s, c_mul(c_conj(u[i]), t))
    return s


def h9_norm2(h):
    return (h[0]**2 + h[1]**2 + h[2]**2
            + 2*(h[3]**2 + 3*h[4]**2 + h[5]**2 + 3*h[6]**2 + h[7]**2 + 3*h[8]**2))


def check_h9_on_k2(bases, w1, w2, h):
    """Verify exact Z[sqrt(-3)] H in K_2(w1, w2)^* and Tr(H) < 0."""
    if h[0] + h[1] + h[2] >= 0:
        return False, "trace >= 0"
    H = h9_to_mat(h)
    used_planes = set()
    for x in range(5):
        r1 = bases[x][w1[x]]
        for y in range(5):
            r2 = bases[y][w2[y]]
            c = v_cross_conj(r1, r2)
            if v_is_zero(c):
                if (x, w1[x]) not in used_planes:
                    used_planes.add((x, w1[x]))
                    a = w1[x]
                    u1, u2 = bases[x][(a+1)%3], bases[x][(a+2)%3]
                    p = quad_form(H, u1, u1)
                    q = quad_form(H, u2, u2)
                    r = quad_form(H, u1, u2)
                    assert p[1] == 0 and q[1] == 0
                    det = p[0]*q[0] - (r[0]*r[0] + 3*r[1]*r[1])
                    if p[0] < 0 or q[0] < 0 or det < 0:
                        return False, f"plane ({x},{a}) not PSD"
            else:
                val = quad_form(H, c, c)
                assert val[1] == 0
                if val[0] < 0:
                    return False, f"line ({x},{y}) negative: {val[0]}"
    return True, "ok"


def rationalize_h9(bases, w1, w2, h_flt):
    """Round float h9 to small exact integer h9 in K_2(w1,w2)^* with Tr(H) < 0."""
    for scale in (24, 60, 120, 360, 1000, 4000, 20000, 100000):
        h0 = [int(round(x * scale)) for x in h_flt]
        # Compute min eigenvalue / line ratio and shift diagonal minimally if needed
        # First check directly
        ok, _ = check_h9_on_k2(bases, w1, w2, h0)
        if ok:
            g = 0
            for v in h0: g = math.gcd(g, abs(v))
            return [v // g for v in h0] if g > 1 else h0
        # Shift diagonal upward by small positive integer s until PSD on all K_2 generators
        # Find exact needed shift in float then tighten by binary search in int!
        H = h9_to_mat(h0)
        need = 0.0
        for x in range(5):
            r1 = bases[x][w1[x]]
            for y in range(5):
                r2 = bases[y][w2[y]]
                c = v_cross_conj(r1, r2)
                if v_is_zero(c):
                    a = w1[x]
                    u1, u2 = bases[x][(a+1)%3], bases[x][(a+2)%3]
                    n1 = v_dot(u1, u1)[0]; n2 = v_dot(u2, u2)[0]
                    p = quad_form(H, u1, u1)[0] / n1
                    q = quad_form(H, u2, u2)[0] / n2
                    r = quad_form(H, u1, u2)
                    r2v = (r[0]*r[0] + 3*r[1]*r[1]) / (n1 * n2)
                    lmin = 0.5*(p + q - math.sqrt(max(0.0, (p-q)**2 + 4.0*r2v)))
                    if -lmin > need: need = -lmin
                else:
                    nc = v_dot(c, c)[0]
                    val = quad_form(H, c, c)[0] / nc
                    if -val > need: need = -val
        s_int = int(math.ceil(need)) + 1
        h1 = list(h0)
        h1[0] += s_int; h1[1] += s_int; h1[2] += s_int
        ok, _ = check_h9_on_k2(bases, w1, w2, h1)
        if ok:
            g = 0
            for v in h1: g = math.gcd(g, abs(v))
            return [v // g for v in h1] if g > 1 else h1
    raise RuntimeError(f"Failed to rationalize H for {w1}, {w2}")


def mat9_s3(v):
    m00 = v_dot([v[0]], [v[0]])[0]
    m11 = v_dot([v[1]], [v[1]])[0]
    m22 = v_dot([v[2]], [v[2]])[0]
    m01 = c_mul(v[0], c_conj(v[1]))
    m02 = c_mul(v[0], c_conj(v[2]))
    m12 = c_mul(v[1], c_conj(v[2]))
    return [Fraction(m00), Fraction(m11), Fraction(m22),
            Fraction(m01[0]), Fraction(m01[1]),
            Fraction(m02[0]), Fraction(m02[1]),
            Fraction(m12[0]), Fraction(m12[1])]


def find_exact_k2_povm_s3(bases, w1, w2):
    """Find exact rank-1 Z[sqrt(-3)] POVM in K_2(w1, w2) summing to I_3 via exact 5-eq LP + 2x2 PSD LDL^T on e0^perp."""
    assert w1[0] == w2[0] == 0 and bases[0][0] == ((2, 0), (0, 0), (0, 0))
    cands = []
    for x in range(1, 5):
        if w1[x] == w2[x]:
            a = w1[x]
            u1, u2 = bases[x][(a+1)%3], bases[x][(a+2)%3]
            cands.extend([u1, u2])
            for c in [(1,0),(-1,0),(1,1),(-1,1),(1,-1),(-1,-1),(0,1),(0,-1)]:
                cands.append(tuple(c_add(p, c_mul(c, q)) for p, q in zip(u1, u2)))
    for x in range(5):
        for y in range(5):
            c = v_cross_conj(bases[x][w1[x]], bases[y][w2[y]])
            if not v_is_zero(c) and c[0] != (0, 0):
                cands.append(v_reduce(c))
    uniq = []
    seen = set()
    for v in cands:
        vr = v_reduce(v)
        m = mat9_s3(vr)
        if m[0] == 0:
            continue
        key = tuple(z / m[0] for z in m)
        if key not in seen:
            seen.add(key)
            uniq.append((vr, m))
    nc = len(uniq)
    if nc == 0:
        return None
    rows_idx = [0, 3, 4, 5, 6]
    tgt = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    tot_c = nc + 10
    cost1 = [Fraction(0)] * nc + [Fraction(1)] * 10
    tab = []
    for ri, mi in enumerate(rows_idx):
        row = (
            [uniq[c][1][mi] for c in range(nc)]
            + [Fraction(1 if c == ri else 0) for c in range(5)]
            + [Fraction(-1 if c == ri else 0) for c in range(5)]
            + [tgt[ri]]
        )
        tab.append(row)
    basis = [nc + r for r in range(5)]
    def pivot_loop(cost, max_c):
        for _ in range(300):
            rc = [cost[c] for c in range(max_c)]
            for r in range(5):
                cb = cost[basis[r]]
                if cb != 0:
                    for c in range(max_c):
                        rc[c] -= cb * tab[r][c]
            ent = -1
            for c in range(max_c):
                if rc[c] < 0:
                    ent = c
                    break
            if ent < 0:
                break
            best_r = -1
            best_rat = None
            for r in range(5):
                if tab[r][ent] > 0:
                    rat = tab[r][-1] / tab[r][ent]
                    if best_rat is None or rat < best_rat or (rat == best_rat and basis[r] < basis[best_r]):
                        best_rat = rat
                        best_r = r
            if best_r < 0:
                break
            piv = tab[best_r][ent]
            tab[best_r] = [x / piv for x in tab[best_r]]
            for r in range(5):
                if r != best_r and tab[r][ent] != 0:
                    f = tab[r][ent]
                    tab[r] = [tab[r][c] - f * tab[best_r][c] for c in range(tot_c + 1)]
            basis[best_r] = ent
    pivot_loop(cost1, tot_c)
    if sum((tab[r][-1] for r in range(5) if basis[r] >= nc), Fraction(0)) != 0:
        return None
    cost2 = [uniq[c][1][1] + uniq[c][1][2] for c in range(nc)] + [Fraction(1000000)] * 10
    pivot_loop(cost2, nc)
    s11 = Fraction(0); s22 = Fraction(0); s12r = Fraction(0); s12i = Fraction(0)
    sol = []
    for r in range(5):
        if basis[r] < nc and tab[r][-1] > 0:
            v, m = uniq[basis[r]]
            t = tab[r][-1]
            sol.append((v, t))
            s11 += t * m[1]; s22 += t * m[2]; s12r += t * m[7]; s12i += t * m[8]
    y11 = Fraction(1) - s11
    y22 = Fraction(1) - s22
    y12r = -s12r
    y12i = -s12i
    det = y11 * y22 - (y12r * y12r + 3 * y12i * y12i)
    if not (y11 >= 0 and y22 >= 0 and det >= 0):
        return None
    if y11 > 0:
        def lcm2(a, b): return a * b // math.gcd(a, b)
        D = lcm2(lcm2(y11.denominator, y12r.denominator), y12i.denominator)
        v_raw = ((0, 0), (int(y11 * D), 0), (int(y12r * D), int(-y12i * D)))
        g_v = 0
        for re, im in v_raw:
            g_v = math.gcd(g_v, abs(re), abs(im))
        v_red = tuple((re // g_v, im // g_v) for re, im in v_raw)
        w_v = Fraction(g_v * g_v, D * D) / y11
        sol.append((v_red, w_v))
        if det > 0:
            sol.append((((0, 0), (0, 0), (1, 0)), det / y11))
    else:
        assert y12r == 0 and y12i == 0
        if y22 > 0:
            sol.append((((0, 0), (0, 0), (1, 0)), y22))
    acc = [Fraction(0)] * 9
    for v, w in sol:
        assert w > 0
        assert any(v_dot(bases[x][w1[x]], v) == (0, 0) for x in range(5))
        assert any(v_dot(bases[y][w2[y]], v) == (0, 0) for y in range(5))
        m = mat9_s3(v)
        for k in range(9):
            acc[k] += w * m[k]
    assert acc == [Fraction(1), Fraction(1), Fraction(1)] + [Fraction(0)] * 6, f"POVM sum mismatch: {acc}"
    return sol


def main():
    # ==================== 1. Cabello 5x9 (from R9 exact Z[sqrt(-3)] pair cert) ====================
    print("Building Cabello 5x9 control...")
    r9_cab = json.loads(gzip.open(os.path.join(ROOT, "round9/pair_bound/certs/cert_cabello5_pair_graph_zsqrt3.json.gz")).read())
    # Reconstruct Cabello-5 exact Z[sqrt(-3)] bases (2*(a+b*w) = (2a-b, b))
    rays_e57 = e57()
    _, triples_e57 = bases_of(rays_e57)
    rays_s3 = [tuple((2*a - b, b) for a, b in r) for r in rays_e57]
    cab_idx = r9_cab["e57_bases"]
    cab_bases = [[rays_s3[r] for r in triples_e57[bi]] for bi in cab_idx]
    cab_clq = [tuple(w) for w in r9_cab["indep_set_words"]]
    assert len(cab_clq) == 9

    # Map every pair in cab_clq to its exact H using R9's G432 orbit action or direct check!
    # Actually let's check R9's verify_pair_bound_r9.py convention or just load/check Cabello's 36 pairs!
    # Wait: R9's orbit_certs has H for each negative orbit under stab_g432_indices. Even simpler:
    # Rebuild G432 stabilizer directly OR check if all 36 pairs are already in orbit_certs / G432 images!
    # Let's generate G432 monomials preserving cab_bases (48 or 144? let's check aut_order!)
    z6_2 = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
    def apply_mon(v, perm, ph, conj_flag):
        out = []
        for i in range(3):
            z = v[perm[i]]
            if conj_flag: z = c_conj(z)
            # multiply by ph[i]/2 (exact since all entries divisible by 2 or uniform scaling)
            out.append(c_mul(z, ph[i]))
        return tuple(out)
    # Find all monomial/antiunitary symmetries of cab_bases (just 6*36*2 = 432 maps, takes 0.1s!)
    def find_word_aut(bases):
        auts = []
        for perm in itertools.permutations(range(3)):
            for p1 in range(6):
                for p2 in range(6):
                    ph = [z6_2[0], z6_2[p1], z6_2[p2]]
                    for cj in (0, 1):
                        bmap = []
                        ok = True
                        for x in range(5):
                            found_y = -1
                            omap = [0, 0, 0]
                            for y in range(5):
                                m_ok = True
                                tmp = [0, 0, 0]
                                for a in range(3):
                                    tv = apply_mon(bases[x][a], perm, ph, cj)
                                    fa = -1
                                    for b in range(3):
                                        if v_parallel(tv, bases[y][b]):
                                            fa = b; break
                                    if fa < 0: m_ok = False; break
                                    tmp[a] = fa
                                if m_ok: found_y = y; omap = tmp; break
                            if found_y < 0: ok = False; break
                            bmap.append((found_y, omap))
                        if ok and len({y for y, _ in bmap}) == 5:
                            auts.append((perm, ph, cj, bmap))
        return auts

    def map_word(w, bmap):
        out = [0]*5
        for x in range(5):
            y, omap = bmap[x]
            out[y] = omap[w[x]]
        return tuple(out)

    def map_h9(h, perm, ph, cj):
        # Matrix U: (U v)_i = ph[i] * v_{perm[i]} (with conj if cj)
        # H' = U H U^dag (with H -> H* = H^T if cj)
        H = h9_to_mat(h)
        if cj:
            H = [[c_conj(H[i][j]) for j in range(3)] for i in range(3)]
        Hp = [[(0, 0)]*3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                Hp[i][j] = c_mul(c_mul(ph[i], H[perm[i]][perm[j]]), c_conj(ph[j]))
        # Divide by gcd (every entry has factor 4 since |ph|^2 = 4)
        raw = [Hp[0][0][0], Hp[1][1][0], Hp[2][2][0],
               Hp[0][1][0], Hp[0][1][1], Hp[0][2][0], Hp[0][2][1], Hp[1][2][0], Hp[1][2][1]]
        g = 0
        for v in raw: g = math.gcd(g, abs(v))
        return [v // g for v in raw] if g > 1 else raw

    cab_auts = find_word_aut(cab_bases)
    print(f"  Cabello-5 word automorphisms found: {len(cab_auts)}")
    neg_orbits_cab = [o for o in r9_cab["orbit_certs"] if not o["excludable"]]
    cab_pair_H = {}
    for o in neg_orbits_cab:
        wa, wb = tuple(o["wa"]), tuple(o["wb"])
        h0 = o["H"]
        for perm, ph, cj, bmap in cab_auts:
            u = map_word(wa, bmap); v = map_word(wb, bmap)
            if u > v: u, v = v, u
            if (u, v) not in cab_pair_H:
                cab_pair_H[(u, v)] = map_h9(h0, perm, ph, cj)

    cab_duals = []
    cab_min_mu2 = None
    for i in range(9):
        for j in range(i + 1, 9):
            u, v = cab_clq[i], cab_clq[j]
            if u > v: u, v = v, u
            h = cab_pair_H[(u, v)]
            ok, msg = check_h9_on_k2(cab_bases, u, v, h)
            assert ok, f"Cabello pair ({u},{v}) failed: {msg}"
            mu2 = Fraction((h[0]+h[1]+h[2])**2, 9 * h9_norm2(h))
            if cab_min_mu2 is None or mu2 < cab_min_mu2: cab_min_mu2 = mu2
            cab_duals.append({"u": list(u), "v": list(v), "h9": h})
    # Cabello 9 Bob ONBs covering 243/243 words
    cab_bob9 = []
    for bi in r9_cab["bob_cover_indices"]:
        povm = []
        for r in triples_e57[bi]:
            vec = rays_s3[r]
            n2 = v_dot(vec, vec)[0]
            povm.append({"w": [1, n2], "v": [[c[0], c[1]] for c in vec]})
        cab_bob9.append(povm)
    print(f"  Cabello-5 OK: 36/36 exact duals, min_mu2={cab_min_mu2} (~{float(cab_min_mu2)**0.5:.6f}), 9 Bob ONBs")

    # ==================== 2. Real 5x11 (from R9 exact Q pair cert) ====================
    print("Building Real 5x11 control...")
    r9_real = json.loads(gzip.open(os.path.join(ROOT, "round9/pair_bound/certs/cert_real5_pair_graph_q.json.gz")).read())
    real_rays = [tuple((c, 0) for c in r) for r in r9_real["alice_rays_int"]]
    real_bases = [[real_rays[r] for r in b] for b in r9_real["alice_bases"]]
    real_clq = [tuple(w) for w in r9_real["indep_set_words"]]
    assert len(real_clq) == 10

    # O(3, Z) signed permutations (48 elements)
    def apply_o3z(v, perm, sgns):
        return tuple((v[perm[i]][0] * sgns[i], 0) for i in range(3))

    real_auts = []
    for perm in itertools.permutations(range(3)):
        for sgns in itertools.product((-1, 1), repeat=3):
            bmap = []
            ok = True
            for x in range(5):
                found_y = -1; omap = [0, 0, 0]
                for y in range(5):
                    m_ok = True; tmp = [0, 0, 0]
                    for a in range(3):
                        tv = apply_o3z(real_bases[x][a], perm, sgns)
                        fa = -1
                        for b in range(3):
                            if v_parallel(tv, real_bases[y][b]): fa = b; break
                        if fa < 0: m_ok = False; break
                        tmp[a] = fa
                    if m_ok: found_y = y; omap = tmp; break
                if found_y < 0: ok = False; break
                bmap.append((found_y, omap))
            if ok and len({y for y, _ in bmap}) == 5:
                real_auts.append((perm, sgns, bmap))
    print(f"  Real-5 O(3,Z) automorphisms found: {len(real_auts)}")

    def map_h6_real(h6, perm, sgns):
        # h6 = [h00, h11, h22, h01, h02, h12]
        H = [[h6[0], h6[3], h6[4]], [h6[3], h6[1], h6[5]], [h6[4], h6[5], h6[2]]]
        Hp = [[sgns[i]*sgns[j]*H[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
        return [Hp[0][0], Hp[1][1], Hp[2][2], Hp[0][1], Hp[0][2], Hp[1][2]]

    real_pair_H = {}
    for o in r9_real["orbit_certs"]:
        if not o["excludable"]:
            wa, wb = tuple(o["wa"]), tuple(o["wb"])
            h6 = o["H"]
            for perm, sgns, bmap in real_auts:
                u = map_word(wa, bmap); v = map_word(wb, bmap)
                if u > v: u, v = v, u
                if (u, v) not in real_pair_H:
                    real_pair_H[(u, v)] = map_h6_real(h6, perm, sgns)

    real_duals = []
    real_min_mu2 = None
    for i in range(10):
        for j in range(i + 1, 10):
            u, v = real_clq[i], real_clq[j]
            if u > v: u, v = v, u
            h6 = real_pair_H[(u, v)]
            h9 = [h6[0], h6[1], h6[2], h6[3], 0, h6[4], 0, h6[5], 0]
            ok, msg = check_h9_on_k2(real_bases, u, v, h9)
            assert ok, f"Real-5 pair ({u},{v}) failed: {msg}"
            mu2 = Fraction((h6[0]+h6[1]+h6[2])**2, 9 * h9_norm2(h9))
            if real_min_mu2 is None or mu2 < real_min_mu2: real_min_mu2 = mu2
            real_duals.append({"u": list(u), "v": list(v), "h6": h6})

    # Expand Real-5 exact 10-clique-cover of J (via frac_clique_cover_orbit_reps) and keep ONLY
    # the orbit-rep K_2 decompositions actually used by pairs inside those cliques!
    # First inspect frac_clique_cover_orbit_reps structure
    reps = r9_real["frac_clique_cover_orbit_reps"]
    print("  Real-5 cover reps:", len(reps), "sample keys:", list(reps[0].keys()) if isinstance(reps[0], dict) else type(reps[0]))
    # Build canonical orbit key for every pair (u, v) under real_auts
    pos_orbits_by_key = {}
    for o in r9_real["orbit_certs"]:
        if o["excludable"]:
            wa, wb = tuple(o["wa"]), tuple(o["wb"])
            orb_min = min(
                (map_word(wa, bmap), map_word(wb, bmap)) if map_word(wa, bmap) <= map_word(wb, bmap)
                else (map_word(wb, bmap), map_word(wa, bmap))
                for _, _, bmap in real_auts
            )
            pos_orbits_by_key[orb_min] = o

    # Verify exact orbit-averaged fractional 10-clique-cover of J (matching R9 exactly!)
    # Each orbit rep (wt, words) gets weight wt/48 on every g(words) for g in real_auts (|G|=48).
    # Total weight = sum(wt) / cov_denom == 10, and every word gets >= 48 * cov_denom weight.
    reps = r9_real["frac_clique_cover_orbit_reps"]
    cov_denom = r9_real["frac_clique_cover_denom"]
    cov_tot_wt = r9_real["frac_clique_cover_total"]
    assert cov_tot_wt == 10 * cov_denom
    used_pos_keys = set()
    w_sum = 0
    w_cov = {w: 0 for w in itertools.product(range(3), repeat=5)}
    cover_orbit_reps = []
    for rep in reps:
        w_wt = rep["weight"]
        clq_list = sorted(tuple(w) for w in rep["words"])
        assert len(set(clq_list)) == len(clq_list)
        w_sum += w_wt
        cover_orbit_reps.append({"weight": w_wt, "words": [list(w) for w in clq_list]})
        for a_i in range(len(clq_list)):
            for b_i in range(a_i + 1, len(clq_list)):
                u, v = clq_list[a_i], clq_list[b_i]
                kmin = min(
                    (map_word(u, bmap), map_word(v, bmap)) if map_word(u, bmap) <= map_word(v, bmap)
                    else (map_word(v, bmap), map_word(u, bmap))
                    for _, _, bmap in real_auts
                )
                assert kmin in pos_orbits_by_key, f"Real-5 cover pair not excludable: {u},{v}"
                used_pos_keys.add(kmin)
        for _, _, bmap in real_auts:
            for w in clq_list:
                w_cov[map_word(w, bmap)] += w_wt
    assert w_sum == cov_tot_wt
    assert all(v >= 48 * cov_denom for v in w_cov.values())
    # Convert used Real-5 positive pair orbit certs into 100% self-contained exact rank-1 Z^3 POVMs!
    def icross3(a, b):
        return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    def canon3(v):
        g = 0
        for x in v: g = math.gcd(g, abs(x))
        v = tuple(x // g for x in v)
        for x in v:
            if x != 0:
                if x < 0: v = tuple(-y for y in v)
                break
        return v
    int_rays_r9 = [canon3(tuple(r)) for r in r9_real["alice_rays_int"]]
    axes3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    planes_r9 = []
    for r in int_rays_r9:
        cands = [canon3(icross3(r, ax)) for ax in axes3 if icross3(r, ax) != (0, 0, 0)]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if icross3(a, b) != (0, 0, 0))
        planes_r9.append((u, v))
    lines_r9 = []
    lset_r9 = {}
    for i in range(15):
        for j in range(i + 1, 15):
            c = canon3(icross3(int_rays_r9[i], int_rays_r9[j]))
            if c not in lset_r9:
                lset_r9[c] = len(lines_r9); lines_r9.append(c)
    used_pos_certs = []
    for k in sorted(used_pos_keys):
        oc = pos_orbits_by_key[k]
        D = oc["D"]
        effs = []
        for gi, w_l in oc["lines"]:
            effs.append((lines_r9[gi], Fraction(w_l, D)))
        for ri, yv in oc["planes"]:
            u, v = planes_r9[ri]
            y0, y1, y2 = yv
            if y0 > 0:
                vec1 = tuple(y0*u[t] + y2*v[t] for t in range(3))
                g = 0
                for x in vec1: g = math.gcd(g, abs(x))
                effs.append((tuple(x // g for x in vec1), Fraction(g*g, y0 * D)))
                det = y0*y1 - y2*y2
                if det > 0:
                    effs.append((v, Fraction(det, y0 * D)))
            elif y1 > 0:
                effs.append((v, Fraction(y1, D)))
        used_pos_certs.append({
            "wa": oc["wa"], "wb": oc["wb"],
            "povm": [{"w": [w_e.numerator, w_e.denominator], "v": list(v_e)} for v_e, w_e in effs],
        })
    print(f"  Real-5 OK: 45/45 exact duals (min_mu2={real_min_mu2}), {len(cover_orbit_reps)} orbit reps (wt={cov_tot_wt}/{cov_denom}=10, min_cov={min(w_cov.values())}/{48*cov_denom}), {len(used_pos_certs)} pos pair orbits used")

    # ==================== 3. E57 [0, 10, 11, 16, 21] (exact omega = 15) ====================
    print("Building E57 [0,10,11,16,21] control (omega = 15)...")
    # Build E57 [0,10,11,16,21] in exact Z[sqrt(-3)] matching cm_engine.c ordering:
    # B0 = [e0, e1, e2] (norm^2=4 when scaled by 2); B_{1+b} = diag(1, zeta^a, zeta^b) F_3 for (a,b) in {(0,0),(0,1),(1,0),(1,5)}
    e57_bases = [
        [((2, 0), (0, 0), (0, 0)), ((0, 0), (2, 0), (0, 0)), ((0, 0), (0, 0), (2, 0))]
    ]
    for a_ph, b_ph in ((0, 0), (0, 1), (1, 0), (1, 5)):
        bas = []
        for k in range(3):
            bas.append((z6_2[0], z6_2[(a_ph + 2*k) % 6], z6_2[(b_ph + 4*k) % 6]))
        e57_bases.append(bas)
    # Cross-check exact ray-for-ray equivalence with E57 [0, 10, 11, 16, 21]!
    e57_ref_bases = [[rays_s3[r] for r in triples_e57[bi]] for bi in [0, 10, 11, 16, 21]]
    for x in range(5):
        for r in e57_bases[x]:
            assert any(v_parallel(r, s) for s in e57_ref_bases[x]), f"E57 basis {x} mismatch"

    raw_e57 = json.load(open("/tmp/e57_raw_duals.json"))
    assert raw_e57["omega"] == 15
    e57_clq = [tuple(w) for w in raw_e57["clique_tuples"]]
    e57_duals = []
    e57_min_mu2 = None
    words_list = list(itertools.product(range(3), repeat=5))
    for d_ent in raw_e57["duals"]:
        u = words_list[d_ent["u"]]
        v = words_list[d_ent["v"]]
        h9 = rationalize_h9(e57_bases, u, v, d_ent["h"])
        ok, msg = check_h9_on_k2(e57_bases, u, v, h9)
        assert ok, f"E57 pair ({u},{v}) failed: {msg}"
        mu2 = Fraction((h9[0]+h9[1]+h9[2])**2, 9 * h9_norm2(h9))
        if e57_min_mu2 is None or mu2 < e57_min_mu2: e57_min_mu2 = mu2
        e57_duals.append({"u": list(u), "v": list(v), "h9": h9})
    print(f"  E57 15-clique OK: 105/105 exact Z[sqrt(-3)] duals, min_mu2={e57_min_mu2} (~{float(e57_min_mu2)**0.5:.6f})")

    # Build exact 15-POVM cover of all 243 words of E57 [0,10,11,16,21]:
    # 9 Cabello Bob ONBs cover 231/243 words; find the 12 residual words in THIS ordering & exact 6 POVMs!
    onb9_vecs = [[rays_s3[r] for r in triples_e57[bi]] for bi in range(1, 10)]
    unc12 = []
    for w in words_list:
        cov = any(all(any(v_dot(e57_bases[x][w[x]], v) == (0, 0) for x in range(5)) for v in B) for B in onb9_vecs)
        if not cov:
            unc12.append(w)
    assert len(unc12) == 12, f"Expected 12 residual words, got {len(unc12)}"

    # Find exact 6-matching of the 12 residual words where every matched pair has an exact Z[sqrt(-3)] POVM!
    compat_povms = {}
    for i in range(12):
        for j in range(i + 1, 12):
            sol = find_exact_k2_povm_s3(e57_bases, unc12[i], unc12[j])
            if sol is not None:
                compat_povms[(i, j)] = sol
    print(f"  E57 12-residual exact compatible pairs found: {len(compat_povms)} / 66")
    # Exact backtracking to find a perfect 6-matching
    match6 = []
    def bt_match(rem, acc):
        if not rem:
            match6.extend(acc); return True
        first = rem[0]
        for idx, second in enumerate(rem[1:], 1):
            pair = (first, second) if first < second else (second, first)
            if pair in compat_povms:
                if bt_match(rem[1:idx] + rem[idx+1:], acc + [pair]):
                    return True
        return False
    ok_m = bt_match(list(range(12)), [])
    assert ok_m and len(match6) == 6, "Failed to find exact 6-matching of 12 residual E57 words!"

    e57_bob15 = []
    for B in onb9_vecs:
        povm = []
        for vec in B:
            n2 = v_dot(vec, vec)[0]
            povm.append({"w": [1, n2], "v": [[c[0], c[1]] for c in vec]})
        e57_bob15.append(povm)
    for pair in match6:
        sol = compat_povms[pair]
        povm = [{"w": [w.numerator, w.denominator], "v": [[c[0], c[1]] for c in vec]} for vec, w in sol]
        e57_bob15.append(povm)
    # Verify all 243/243 words covered by e57_bob15!
    for w in words_list:
        ok_w = False
        for povm in e57_bob15:
            if all(any(v_dot(e57_bases[x][w[x]], tuple(tuple(c) for c in eff["v"])) == (0, 0) for x in range(5)) for eff in povm):
                ok_w = True; break
        assert ok_w, f"E57 15-POVM cover missed word {w}!"
    print(f"  E57 15-POVM exact cover OK: 15 exact Z[sqrt(-3)] POVMs (9 ONBs + 6 special-line POVMs), 243/243 covered!")

    # ==================== Save certs/exact_clique_controls_r11.json.gz ====================
    cert = {
        "kind": "clique_margin_exact_controls_r11",
        "cabello_5x9": {
            "field": "Z[sqrt(-3)]",
            "omega_exact": 9,
            "alice_bases": [[[[c[0], c[1]] for c in vec] for vec in b] for b in cab_bases],
            "clique_words": [list(w) for w in cab_clq],
            "clique_duals": cab_duals,
            "min_mu2_lb": [cab_min_mu2.numerator, cab_min_mu2.denominator],
            "upper_bound_kind": "exact_povm_cover",
            "bob_cover_povms": cab_bob9,
        },
        "real_5x11": {
            "field": "Z",
            "omega_exact": 10,
            "alice_bases": [[[[c[0]] for c in vec] for vec in b] for b in real_bases],
            "clique_words": [list(w) for w in real_clq],
            "clique_duals": real_duals,
            "min_mu2_lb": [real_min_mu2.numerator, real_min_mu2.denominator],
            "upper_bound_kind": "exact_fractional_J_clique_cover",
            "cover_denom": cov_denom,
            "cover_total_weight": cov_tot_wt,
            "cover_orbit_reps": cover_orbit_reps,
            "pos_pair_orbit_certs": used_pos_certs,
        },
        "e57_omega15": {
            "field": "Z[sqrt(-3)]",
            "e57_basis_indices": [0, 10, 11, 16, 21],
            "omega_exact": 15,
            "alice_bases": [[[[c[0], c[1]] for c in vec] for vec in b] for b in e57_bases],
            "clique_words": [list(w) for w in e57_clq],
            "clique_duals": e57_duals,
            "min_mu2_lb": [e57_min_mu2.numerator, e57_min_mu2.denominator],
            "upper_bound_kind": "exact_povm_cover",
            "bob_cover_povms": e57_bob15,
        },
    }
    out_path = os.path.join(HERE, "certs", "exact_clique_controls_r11.json.gz")
    with gzip.open(out_path, "wt", encoding="utf-8", compresslevel=9) as fh:
        json.dump(cert, fh, separators=(",", ":"))
    print(f"Wrote {out_path} ({os.path.getsize(out_path)} bytes)")


if __name__ == "__main__":
    main()
