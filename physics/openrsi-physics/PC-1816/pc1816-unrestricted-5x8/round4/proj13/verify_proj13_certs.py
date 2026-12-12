#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, zero external deps)
for PC-1816 Round 4 Track 2 (proj13) exact theorems and C^3 core certificates.

Run with assertions enabled (do NOT pass -O):
    python3 verify_proj13_certs.py --selftest --check-sources certs/*.json

What this verifier checks in 100% exact integer / Eisenstein Z[omega] arithmetic:
  1. Exact 4-basis 10-ray SOS polynomial identity over Z[i] (17 strictly positive
     even-exponent monomials + degeneracy checks y[1], y[2], x[0]).
  2. Exact 5x8 shared-ray necessity theorem at |Phi_3> (max 25 words for 0 shared rays,
     8*25 = 200 < 243; max 65 words for 1 shared-ray equality, 65 + 7*25 = 240 < 243;
     hence sum_{a in A, b in B} E(a, b) >= 2 is strictly WLOG for 5x8, cross-checked
     by exhaustive enumeration over all 3^5 = 243 words).
  3. Exact E57 positive control (57 rays, 22 orthonormal bases built from scratch over
     Z[omega], omega^2 + omega + 1 = 0):
       - all 22 bases strictly orthonormal,
       - all C(22, 2) = 231 basis pairs have zero count in {0, 1, 4} (2-zero rule),
       - 0 violations of the 4-basis 10-ray SOS lemma across all 22 bases,
       - Cabello's 5x9 game (33 distinct rays, 78 orthogonality edges): 0/243 surviving
         classical words, 50 excluded words per Bob basis, exact rational check that
         Cabello's true (M_{uv}, T_{uvw}) satisfy every single scalar equality and
         inequality used by the Re-Gamma tracial relaxation (M in [0,1], T in [-1,1],
         triangle sums E^(M) = 0, E^(T) = 0, edge bounds S_{ab,v} >= 0, Q_{ab,cd} >= 0),
       - canonical relabeling of Cabello 5x9 into the full G_sym lex-leader domain
         satisfies E'[0][15] = True, sum E' = 9 >= 2, and xs <=_lex sigma(xs) for
         every generator (including star transpositions), while an uncanonicalized
         relabeling is rejected.
  4. Exact C^3 pure-orthogonality core certificates (allowing arbitrary vertex collapse!):
       - 'pole_4basis': union-find replay of triangle-pole, 4-basis SOS lemma, and
         bounded C4 / 3x3 unitary 2-zero case splits ending in a self-orthogonal edge.
       - 'M_lp', 'M_sdp', 'regamma_sdp', 'regamma_qab_sdp': exact integer dual proofs
         using Bareiss integer-preserving Sylvester criterion (strict positive
         definiteness of every nonzero Z_M, Z_u, Z_q) and Cauchy-Schwarz interval
         bounds M_{uv} in [0, 1], T_{uvw} in [-1, 1] giving
             0 <= F(x) <= C_const + sum max(c_{uv}, 0) + sum |r_{uvw}| < 0.
  5. Hostile negative controls (--selftest): mutated polynomial identity, dropped edges,
     broken SPD matrices, negative dual multipliers, bogus triangles, non-int types,
     and dropped Cabello basis (confirming surviving word appears).
"""
import argparse
import copy
import itertools
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


class CertError(ValueError):
    """Raised whenever a certificate or exact check fails."""


def need(cond, msg):
    if not cond:
        raise CertError(msg)


def need_int(x, label="value"):
    need(type(x) is int, f"{label} must be exact int, got {type(x).__name__}: {x!r}")
    return x


# ==================== 1. Exact 4-basis 10-ray SOS lemma over Z[i] ====================

def _p_add(a, b, sign=1):
    out = dict(a)
    for k, (vr, vi) in b.items():
        or_, oi = out.get(k, (0, 0))
        nv = (or_ + sign * vr, oi + sign * vi)
        if nv == (0, 0):
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _p_mul(a, b):
    out = defaultdict(lambda: [0, 0])
    for ka, (ar_, ai_) in a.items():
        for kb, (br_, bi_) in b.items():
            k = (ka[0] + kb[0], ka[1] + kb[1], ka[2] + kb[2],
                 ka[3] + kb[3], ka[4] + kb[4], ka[5] + kb[5])
            c = out[k]
            c[0] += ar_ * br_ - ai_ * bi_
            c[1] += ar_ * bi_ + ai_ * br_
    return {k: (v[0], v[1]) for k, v in out.items() if v[0] or v[1]}


def _p_conj(a):
    return {k: (vr, -vi) for k, (vr, vi) in a.items()}


def _p_var(idx, im=False):
    e = [0] * 6
    e[idx] = 1
    return {tuple(e): (0, 1) if im else (1, 0)}


def _v_perp(u, v):
    return (
        _p_conj(_p_add(_p_mul(u[1], v[2]), _p_mul(u[2], v[1]), -1)),
        _p_conj(_p_add(_p_mul(u[2], v[0]), _p_mul(u[0], v[2]), -1)),
        _p_conj(_p_add(_p_mul(u[0], v[1]), _p_mul(u[1], v[0]), -1)),
    )


def _v_hdot(u, v):
    s = {}
    for a, b in zip(u, v):
        s = _p_add(s, _p_mul(_p_conj(a), b))
    return s


def verify_4basis_sos_lemma(mutate_sign=False):
    P0 = {}
    P1 = {(0, 0, 0, 0, 0, 0): (1, 0)}
    C, S = _p_var(0), _p_var(1)
    ar, ai = _p_var(2), _p_var(3)
    br, bi = _p_var(4), _p_var(5)
    alpha = _p_add(ar, _p_var(3, im=True))
    beta = _p_add(br, _p_var(5, im=True))

    e0 = (P1, P0, P0)
    e1 = (P0, P1, P0)
    e2 = (P0, P0, P1)
    u0 = (C, S, P0)
    u1 = (_p_add(P0, S, -1), C, P0)
    z = (P0, alpha, beta)

    y = _v_perp(u0, z)
    x = _v_perp(y, z)
    t = _v_perp(e1, x)
    w = _v_perp(t, x)

    need(_v_hdot(u0, u1) == P0 and _v_hdot(u0, e2) == P0 and _v_hdot(u1, e2) == P0, "u basis not orth")
    need(_v_hdot(z, e0) == P0, "z not perp e0")
    need(_v_hdot(y, u0) == P0 and _v_hdot(y, z) == P0, "y orth fail")
    need(_v_hdot(x, y) == P0 and _v_hdot(x, z) == P0, "x orth fail")
    need(_v_hdot(t, e1) == P0 and _v_hdot(t, x) == P0, "t orth fail")
    need(_v_hdot(w, t) == P0 and _v_hdot(w, x) == P0, "w orth fail")

    Na = _p_add(_p_mul(ar, ar), _p_mul(ai, ai))
    Nb = _p_add(_p_mul(br, br), _p_mul(bi, bi))
    Nz = _p_add(Na, Nb)
    # Degeneracy guards:
    # (i) y = conj(u0 x z) = 0 => y[1] = -C*conj(beta) = 0 and y[2] = C*conj(alpha) = 0 => C = 0 (since z != 0).
    need(y[1] == _p_conj(_p_add(P0, _p_mul(C, beta), -1)), "y[1] mismatch")
    need(y[2] == _p_conj(_p_mul(C, alpha)), "y[2] mismatch")
    # (ii) t = conj(e1 x x) = 0 => x[0] = 0; since x[0] = -C * (|alpha|^2 + |beta|^2) and z != 0, C = 0.
    need(x[0] == _p_add(P0, _p_mul(C, Nz), -1), "x[0] mismatch")
    # (iii) w = conj(t x x) = 0 requires t = 0 (since t perp x and x != 0), reducing to (ii).

    lhs = _v_hdot(u1, w)
    two_Na_Nb = _p_add(_p_add(Na, Na), Nb)
    inner = _p_add(_p_mul(_p_mul(C, C), _p_mul(Nz, Nz)),
                   _p_mul(_p_mul(S, S), _p_mul(Nb, two_Na_Nb)))
    if mutate_sign:
        rhs = _p_mul(C, inner)
    else:
        rhs = _p_add(P0, _p_mul(C, inner), -1)
    need(lhs == rhs, "4-basis SOS polynomial identity mismatch")
    need(len(inner) == 17, f"expected 17 monomials, got {len(inner)}")
    for exp, (vr, vi) in inner.items():
        need(vi == 0 and vr > 0 and all(e % 2 == 0 for e in exp), f"non-SOS monomial {exp}: {(vr, vi)}")
    # Note: if C != 0 and z != 0, C^2 * Nz^2 > 0 and S^2 * Nb * (2 Na + Nb) >= 0, so inner > 0, hence <u1, w> != 0.
    # Therefore <u1, w> = 0 forces C = 0, i.e., u0 = (0, S, 0) || e1 (and u1 = (-S, 0, 0) || e0).
    return len(inner)


# ==================== 2. Exact 5x8 shared-ray necessity theorem ====================

def verify_5x8_shared_ray_necessity():
    """Verify by BOTH closed-form formula AND brute-force 243-word enumeration that:
      - A Bob basis with 0 shared rays with all 5 Alice bases excludes <= 25 words (8*25 = 200 < 243).
      - A Bob basis with 1 shared ray with 1 Alice basis (and 0 with the other 4) excludes <= 65 words
        (65 + 7*25 = 240 < 243).
      - Hence in any 5x8 projective game at |Phi_3>, sum_{a in A, b in B} E(a, b) >= 2.
    """
    words = list(itertools.product(range(3), repeat=5))
    assert len(words) == 243

    # Case 0: each Alice basis x has at most 1 zero with B, assigned to outcome c[x] in {-1, 0, 1, 2}
    # (WLOG outcome 0 of Alice basis x is orthogonal to B[c[x]] when c[x] >= 0).
    max0_formula = 0
    max0_brute = 0
    for n0 in range(6):
        for n1 in range(6 - n0):
            for n2 in range(6 - n0 - n1):
                cf = (3 ** (5 - n0 - n1 - n2)) * (3**n0 - 2**n0) * (3**n1 - 2**n1) * (3**n2 - 2**n2)
                assign = [0] * n0 + [1] * n1 + [2] * n2 + [-1] * (5 - n0 - n1 - n2)
                cb = sum(1 for w in words
                         if all(any(assign[x] == j and w[x] == 0 for x in range(5)) for j in range(3)))
                need(cf == cb, f"case 0 mismatch at {(n0, n1, n2)}: {cf} vs {cb}")
                if cf > max0_formula:
                    max0_formula = cf
                if cb > max0_brute:
                    max0_brute = cb
    need(max0_formula == 25 and 8 * max0_formula == 200 < 243, f"bad max0={max0_formula}")

    # Case 1: B[0] == A_0[0] (so B[0] perp A_0[1], A_0[2]; B[1], B[2] perp A_0[0]),
    # and NO other Alice-Bob equality exists (so A_0 has no other zeros with B, and
    # each of A_1..A_4 has at most 1 zero with B).
    max1_formula = 0
    for n0 in range(5):
        for n1 in range(5 - n0):
            for n2 in range(5 - n0 - n1):
                c_eq = (3 ** (4 - n0)) * (3**n0 - 2**n0)
                c_neq = 2 * (3 ** (4 - n1 - n2)) * (3**n1 - 2**n1) * (3**n2 - 2**n2)
                cf = c_eq + c_neq
                assign = [0] * n0 + [1] * n1 + [2] * n2 + [-1] * (4 - n0 - n1 - n2)
                cb = 0
                for w in words:
                    hit = [False, False, False]
                    if w[0] == 0:
                        hit[1] = hit[2] = True
                    else:
                        hit[0] = True
                    for k in range(4):
                        j = assign[k]
                        if j >= 0 and w[k + 1] == 0:
                            hit[j] = True
                    if hit[0] and hit[1] and hit[2]:
                        cb += 1
                need(cf == cb, f"case 1 mismatch at {(n0, n1, n2)}: {cf} vs {cb}")
                if cf > max1_formula:
                    max1_formula = cf
    need(max1_formula == 65 and max1_formula + 7 * max0_formula == 240 < 243, f"bad max1={max1_formula}")
    return max0_formula, max1_formula


def verify_reiman_min_rays():
    """Exact Reiman C4-free lower bound on distinct ray count R for k pairwise distinct
    orthonormal bases in C^3:
      - Two distinct orthonormal bases share <= 1 ray (else the 3rd agrees by cross product),
        so the k basis triangles are pairwise edge-disjoint.
      - Each vertex v belongs to b_v >= 0 bases with sum b_v = 3k, and has deg(v) >= 2 b_v.
      - By C4-freeness, every unordered pair of distinct vertices has <= 1 common neighbor, so
            sum_v 2 b_v (2 b_v - 1) <= sum_v deg(v)(deg(v) - 1) <= R (R - 1).
      - Because f(b) = 2b(2b-1) has f(b+1) - f(b) = 8b + 2 strictly increasing, the minimum
        over nonnegative integers summing to 3k is achieved by the balanced vector.
    Checks:
      - k = 7 (6x7 unconditional, since Bob's 7 bases are distinct): R >= 12.
      - k = 8 (5x8 unconditional, since Bob's 8 bases are distinct): R >= 13.
      - k = 13 (5x8 or 6x7 with no Alice basis identical to a Bob basis): R >= 18.
    """
    def f(b):
        return 2 * b * (2 * b - 1)
    for b in range(40):
        need(f(b + 1) - f(b) == 8 * b + 2, "convexity difference mismatch")
    out = {}
    for k, expected_min_r in ((7, 12), (8, 13), (13, 18)):
        for R in range(1, expected_min_r):
            q, rem = divmod(3 * k, R)
            lhs = rem * f(q + 1) + (R - rem) * f(q)
            need(lhs > R * (R - 1), f"k={k}, R={R} unexpectedly feasible: {lhs} <= {R*(R-1)}")
        q, rem = divmod(3 * k, expected_min_r)
        lhs = rem * f(q + 1) + (expected_min_r - rem) * f(q)
        need(lhs <= expected_min_r * (expected_min_r - 1), f"k={k}, R={expected_min_r} should satisfy bound")
        out[k] = (expected_min_r, lhs, expected_min_r * (expected_min_r - 1))
    return out


# ==================== 3. Exact E57 & Cabello 5x9 over Z[omega] ====================

def _zw_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _zw_mul(x, y):
    # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w since w^2 = -1 - w
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def _zw_conj(x):
    # conj(a + b w) = a + b w^2 = (a - b) - b w
    a, b = x
    return (a - b, -b)


def _zw_re_twice(x):
    # 2 * Re(a + b w) = 2a - b (exact int!)
    return 2 * x[0] - x[1]


def _zw_vdot(u, v):
    # <u | v> = sum conj(u_i) * v_i
    s = (0, 0)
    for ui, vi in zip(u, v):
        s = _zw_add(s, _zw_mul(_zw_conj(ui), vi))
    return s


def build_e57_exact():
    """Construct the 57-ray, 22-basis Eisenstein library from scratch over Z[omega].
    Entries lie in {0} union 6th roots of unity {+-1, +-w, +-w^2}."""
    roots6 = [
        (1, 0), (-1, 0),       # 1, -1
        (0, 1), (0, -1),       # w, -w
        (-1, -1), (1, 1),      # w^2, -w^2
    ]
    z0 = (0, 0)
    # Canonicalize ray up to multiplication by 6th roots of unity (first nonzero entry = (1, 0))
    rays_set = {}
    def canon(v):
        for x in v:
            if x != z0:
                inv = _zw_conj(x)  # unit on unit circle: x^{-1} = conj(x)
                return tuple(_zw_mul(inv, c) for c in v)
        raise CertError("zero vector")

    # 3 coordinate rays
    for i in range(3):
        v = [z0, z0, z0]; v[i] = (1, 0)
        rays_set[canon(tuple(v))] = 1
    # 18 two-coordinate rays: e_i + r e_j
    for i, j in itertools.combinations(range(3), 2):
        for r in roots6:
            v = [z0, z0, z0]; v[i] = (1, 0); v[j] = r
            rays_set[canon(tuple(v))] = 2
    # 36 three-coordinate (Fourier) rays: (1, r1, r2)
    for r1 in roots6:
        for r2 in roots6:
            rays_set[canon(((1, 0), r1, r2))] = 3

    rays = sorted(rays_set.keys())
    need(len(rays) == 57, f"expected 57 E57 rays, got {len(rays)}")
    norms = [rays_set[r] for r in rays]
    for r, nm in zip(rays, norms):
        need(_zw_vdot(r, r) == (nm, 0), "norm mismatch")
    orth = [[_zw_vdot(rays[i], rays[j]) == z0 for j in range(57)] for i in range(57)]
    bases = [t for t in itertools.combinations(range(57), 3)
             if orth[t[0]][t[1]] and orth[t[0]][t[2]] and orth[t[1]][t[2]]]
    need(len(bases) == 22, f"expected 22 E57 bases, got {len(bases)}")
    return rays, norms, orth, bases


def verify_e57_and_cabello(selftest=False):
    rays, norms, orth, bases = build_e57_exact()

    # 1. Check 3x3 unitary 2-zero counts on all C(22, 2) = 231 basis pairs
    zhist = defaultdict(int)
    for b0, b1 in itertools.combinations(range(22), 2):
        zc = sum(1 for i in bases[b0] for j in bases[b1] if orth[i][j])
        need(zc in (0, 1, 4), f"E57 pair ({b0},{b1}) has invalid zero count {zc}")
        zhist[zc] += 1

    # 2. Check 0 violations of the 4-basis 10-ray SOS lemma across all 22 E57 bases
    sh_pairs = []
    for b0, b1 in itertools.combinations(range(22), 2):
        sh = set(bases[b0]) & set(bases[b1])
        if len(sh) == 1:
            sh_pairs.append((b0, b1, next(iter(sh))))
    for b0, b1, e2 in sh_pairs:
        r0 = [r for r in bases[b0] if r != e2]
        r1 = [r for r in bases[b1] if r != e2]
        for e0, e1 in ((r0[0], r0[1]), (r0[1], r0[0])):
            for u0, u1 in ((r1[0], r1[1]), (r1[1], r1[0])):
                for b2, b3, x in sh_pairs:
                    r2 = [r for r in bases[b2] if r != x]
                    r3 = [r for r in bases[b3] if r != x]
                    for y, z in ((r2[0], r2[1]), (r2[1], r2[0])):
                        if not (orth[z][e0] and orth[y][u0]):
                            continue
                        for w, t in ((r3[0], r3[1]), (r3[1], r3[0])):
                            need(not (orth[t][e1] and orth[w][u1]), "E57 violated 4-basis lemma!")

    # 3. Extract Cabello's 9 two-coordinate bases (NINE) and standard basis (STD) and 4 signed Fourier bases
    std_list = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 1, 1]]
    nine = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 2, 2]]
    fourier = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [3, 3, 3]]
    need(len(std_list) == 1 and len(nine) == 9 and len(fourier) == 12, "unexpected E57 basis partition")
    std_b = std_list[0]

    # Pick one of the 3 Cabello 5-basis orbits: STD + 4 Fourier bases excluding all 243 words via NINE
    cab5 = None
    for sub in itertools.combinations(fourier, 4):
        ab = [bases[std_b]] + [bases[bi] for bi in sub]
        ok = True
        for w in itertools.product(range(3), repeat=5):
            ar = [ab[x][w[x]] for x in range(5)]
            if not any(all(any(orth[b][a] for a in ar) for b in bases[yi]) for yi in nine):
                ok = False
                break
        if ok:
            cab5 = [std_b] + list(sub)
            break
    need(cab5 is not None, "could not locate Cabello 5x9 inside E57")

    # Verify each Bob basis excludes exactly 50 words, and dropping any Bob basis leaves surviving words
    ab = [bases[bi] for bi in cab5]
    bb = [bases[yi] for yi in nine]
    for yi, B in enumerate(bb):
        exc = sum(1 for w in itertools.product(range(3), repeat=5)
                  if all(any(orth[b][ab[x][w[x]]] for x in range(5)) for b in B))
        need(exc == 50, f"Cabello Bob basis {yi} excluded {exc} != 50 words")
    if selftest:
        # Negative control: dropping Bob basis 0 must leave 8 surviving words
        surv_drop = sum(1 for w in itertools.product(range(3), repeat=5)
                        if not any(all(any(orth[b][ab[x][w[x]]] for x in range(5)) for b in B) for B in bb[1:]))
        need(surv_drop == 8, f"expected 8 surviving words when dropping 1 Cabello Bob basis, got {surv_drop}")

    # 4. Exact rational verification of Re-Gamma relaxation inequalities on Cabello 5x9 (33 rays, 78 edges)
    cab_rays = sorted({r for b in ab + bb for r in b})
    R = len(cab_rays)
    need(R == 33, f"expected 33 distinct rays in Cabello 5x9, got {R}")
    edges = [(i, j) for i in range(R) for j in range(i + 1, R) if orth[cab_rays[i]][cab_rays[j]]]
    need(len(edges) == 78, f"expected 78 edges in Cabello 5x9, got {len(edges)}")
    eset = set(edges)
    adj = [set() for _ in range(R)]
    for i, j in edges:
        adj[i].add(j); adj[j].add(i)
    tris = [t for t in itertools.combinations(range(R), 3)
            if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]
    dots = [[_zw_vdot(rays[cab_rays[i]], rays[cab_rays[j]]) for j in range(R)] for i in range(R)]
    nrm = [norms[r] for r in cab_rays]
    M = [[Fraction(_zw_mul(dots[i][j], _zw_conj(dots[i][j]))[0], nrm[i] * nrm[j])
          for j in range(R)] for i in range(R)]
    for i in range(R):
        need(M[i][i] == 1, "M[i][i] != 1")
        for j in range(R):
            need(0 <= M[i][j] <= 1, "M out of [0,1]")
            if (min(i, j), max(i, j)) in eset:
                need(M[i][j] == 0, "M nonzero on edge")
    for t in tris:
        for v in range(R):
            need(M[t[0]][v] + M[t[1]][v] + M[t[2]][v] == 1, "E^(M) failed on Cabello")
    for a, b in edges:
        for v in range(R):
            need(M[a][v] + M[b][v] <= 1, "S_{ab,v} failed on Cabello")
    for i, (a, b) in enumerate(edges):
        for c, d in edges[i + 1:]:
            need(M[a][c] + M[a][d] + M[b][c] + M[b][d] >= 1, "Q_{ab,cd} failed on Cabello")
    # Spot-check ALL independent triples for T_{uvw} in [-1, 1], S_3 symmetry, and triangle sums E^(T) = 0
    def T_exact(u, v, w):
        prod = _zw_mul(_zw_mul(dots[u][v], dots[v][w]), dots[w][u])
        return Fraction(_zw_re_twice(prod), 2 * nrm[u] * nrm[v] * nrm[w])
    for u in range(R):
        for w in range(u + 1, R):
            if (u, w) in eset:
                continue
            for t in tris:
                s = T_exact(u, t[0], w) + T_exact(u, t[1], w) + T_exact(u, t[2], w)
                need(s == M[u][w], "E^(T) failed on Cabello")
    for u, v, w in itertools.combinations(range(R), 3):
        t_val = T_exact(u, v, w)
        need(-1 <= t_val <= 1, "T out of [-1, 1]")
        need(t_val == T_exact(v, u, w) == T_exact(w, u, v), "T not S3-symmetric")

    # 5. Exact check that Cabello 5x9 canonicalizes into the G_sym lex-leader domain!
    slots = [r for b in ab + bb for r in b]
    S = len(slots)
    Om = [[orth[slots[p]][slots[q]] if p != q else False for q in range(S)] for p in range(S)]
    Em = [[slots[p] == slots[q] for q in range(S)] for p in range(S)]
    a_sl = list(range(15))
    b_sl = list(range(15, 42))
    pairs = ([(p, q) for p in a_sl for q in b_sl]
             + [(p, q) for p in a_sl for q in a_sl if p // 3 < q // 3]
             + [(p, q) for p in b_sl for q in b_sl if p // 3 < q // 3])
    order = [('E', p, q) for p, q in pairs] + [('O', p, q) for p, q in pairs]

    def make_gens(m, n):
        St = 3 * (m + n)
        gs = []
        def sw(ls):
            pm = list(range(St))
            for u, v in ls:
                pm[u], pm[v] = v, u
            gs.append(pm)
        for b in range(m + n):
            sw([(3 * b, 3 * b + 1)])
            sw([(3 * b + 1, 3 * b + 2)])
            if b in (0, m):
                sw([(3 * b, 3 * b + 2)])
        for x in range(m - 1):
            sw([(3 * x + i, 3 * (x + 1) + i) for i in range(3)])
        for x in range(2, m):
            sw([(i, 3 * x + i) for i in range(3)])
        for y in range(n - 1):
            sw([(3 * (m + y) + i, 3 * (m + y + 1) + i) for i in range(3)])
        for y in range(2, n):
            sw([(3 * m + i, 3 * (m + y) + i) for i in range(3)])
        return gs

    def key_of(Omat, Emat):
        return tuple(not (Emat[p][q] if k == 'E' else Omat[p][q]) for k, p, q in order)

    def perm_mat(Omat, Emat, pm):
        return ([[Omat[pm[p]][pm[q]] for q in range(S)] for p in range(S)],
                [[Emat[pm[p]][pm[q]] for q in range(S)] for p in range(S)])

    gens = make_gens(5, 9)
    # Put shared ray at (0, 15) first
    pm = list(range(S))
    if not Em[0][15]:
        for x in range(5):
            for i in range(3):
                for y in range(9):
                    for j in range(3):
                        if Em[3 * x + i][15 + 3 * y + j]:
                            if x:
                                for k in range(3):
                                    pm[k], pm[3 * x + k] = pm[3 * x + k], pm[k]
                            if i:
                                pm[0], pm[i] = pm[i], pm[0]
                            if y:
                                for k in range(3):
                                    pm[15 + k], pm[15 + 3 * y + k] = pm[15 + 3 * y + k], pm[15 + k]
                            if j:
                                pm[15], pm[15 + j] = pm[15 + j], pm[15]
                            break
                    else:
                        continue
                    break
                else:
                    continue
                break
            else:
                continue
            break
    Oc, Ec = perm_mat(Om, Em, pm)
    kc = key_of(Oc, Ec)
    while True:
        moved = False
        for g in gens:
            Ot, Et = perm_mat(Oc, Ec, g)
            kt = key_of(Ot, Et)
            if kt < kc:
                pm = [pm[g[p]] for p in range(S)]
                Oc, Ec, kc = Ot, Et, kt
                moved = True
                break
        if not moved:
            break
    need(Ec[0][15] is True, "canonical Cabello missing E[0][15]")
    ab_eq = sum(1 for p in a_sl for q in b_sl if Ec[p][q])
    need(ab_eq == 9, f"expected 9 Alice-Bob shared rays in Cabello 5x9, got {ab_eq}")
    for gi, g in enumerate(gens):
        Ot, Et = perm_mat(Oc, Ec, g)
        need(kc <= key_of(Ot, Et), f"canonical Cabello violated generator {gi}")
    if selftest:
        # Swapping Alice basis 0 with Alice basis 1 (which shares 0 rays with Bob) must violate symbreak!
        bad_pm = list(range(S))
        for k in range(3):
            bad_pm[k], bad_pm[3 + k] = bad_pm[3 + k], bad_pm[k]
        Ob, Eb = perm_mat(Oc, Ec, bad_pm)
        kb = key_of(Ob, Eb)
        viol = any(kb > key_of(*perm_mat(Ob, Eb, g)) for g in gens)
        need(viol and not Eb[0][15], "negative control: uncanonicalized Cabello was not rejected")
    return dict(zhist), len(tris), ab_eq


# ==================== 4. Bareiss exact SPD & core certificate checker ====================

def verify_int_spd_bareiss(k, flat, label="matrix"):
    need_int(k, f"{label}.size")
    need(k >= 1, f"{label} must be nonempty")
    need(isinstance(flat, list) and len(flat) == k * (k + 1) // 2,
         f"{label} upper-triangle length mismatch: got {len(flat) if isinstance(flat, list) else type(flat)}")
    A = [[0] * k for _ in range(k)]
    pos = 0
    for i in range(k):
        for j in range(i, k):
            v = need_int(flat[pos], f"{label}[{i},{j}]")
            A[i][j] = v
            A[j][i] = v
            pos += 1
    Z_copy = [row[:] for row in A]
    prev = 1
    for p in range(k):
        piv = A[p][p]
        need(piv > 0, f"{label} failed Sylvester criterion at pivot {p}: minor={piv} <= 0")
        for i in range(p + 1, k):
            aip = A[i][p]
            for j in range(i, k):
                num = piv * A[i][j] - aip * A[p][j]
                need(num % prev == 0, f"{label} Bareiss non-exact division at ({p},{i},{j})")
                val = num // prev
                A[i][j] = val
                A[j][i] = val
        prev = piv
    return Z_copy


def parse_and_validate_graph(cert):
    R = need_int(cert.get('R'), 'R')
    need(R >= 1, "R must be >= 1")
    raw_edges = cert.get('edges')
    need(isinstance(raw_edges, list) and len(raw_edges) >= 1, "edges must be a nonempty list")
    eset = set()
    for e in raw_edges:
        need(isinstance(e, list) and len(e) == 2, f"bad edge {e!r}")
        a = need_int(e[0], 'edge[0]')
        b = need_int(e[1], 'edge[1]')
        need(0 <= a < R and 0 <= b < R and a != b, f"invalid edge endpoints {(a, b)} for R={R}")
        pair = (a, b) if a < b else (b, a)
        need(pair not in eset, f"duplicate edge {pair}")
        eset.add(pair)
    return R, sorted(eset), eset


def verify_pole_4basis_cert(cert):
    R, el, eset = parse_and_validate_graph(cert)
    proof = cert.get('proof')
    need(isinstance(proof, dict), "missing proof tree")

    def replay(node, parent, depth):
        need(depth <= 20, "proof tree depth exceeded")
        need(isinstance(node, dict), "bad proof node")
        parent = list(parent)

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        def cur_orth(u, v):
            ru, rv = find(u), find(v)
            return any((find(a) == ru and find(b) == rv) or (find(a) == rv and find(b) == ru) for a, b in el)

        def cur_tri(t):
            need(isinstance(t, list) and len(t) == 3, f"bad tri {t!r}")
            a, b, c = (need_int(t[0]), need_int(t[1]), need_int(t[2]))
            need(0 <= a < R and 0 <= b < R and 0 <= c < R, "tri vertex out of range")
            need(cur_orth(a, b) and cur_orth(a, c) and cur_orth(b, c), f"not a triangle in quotient: {t}")
            return a, b, c

        def merge(u, v):
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[max(ru, rv)] = min(ru, rv)

        steps = node.get('steps', [])
        need(isinstance(steps, list), "steps must be list")
        for st in steps:
            need(isinstance(st, dict), "bad step")
            rule = st.get('rule')
            if rule == 'pole':
                x = need_int(st['x']); w = need_int(st['w'])
                need(0 <= x < R and 0 <= w < R, "pole vertex out of range")
                u, v, ww = cur_tri(st['tri'])
                need(find(ww) == find(w), "pole target mismatch")
                need(cur_orth(x, u) and cur_orth(x, v), "pole orthogonality missing")
                merge(x, w)
            elif rule == '4basis':
                e0, e1, e2 = cur_tri(st['b0'])
                u0, u1, e2p = cur_tri(st['b1'])
                x, y, z = cur_tri(st['b2'])
                xp, w, t = cur_tri(st['b3'])
                need(find(e2) == find(e2p), "4basis shared e2 missing")
                need(find(x) == find(xp), "4basis shared x missing")
                need(cur_orth(z, e0) and cur_orth(y, u0) and cur_orth(t, e1) and cur_orth(w, u1),
                     "4basis cross-orthogonality missing")
                # Exact 4-basis 10-ray SOS lemma => u0 || e1 (and u1 || e0)
                merge(u0, e1)
                merge(u1, e0)
            else:
                raise CertError(f"unknown pole_4basis step rule: {rule!r}")

        kind = node.get('kind')
        if kind == 'leaf':
            ce = node.get('contra_edge')
            need(isinstance(ce, list) and len(ce) == 2, "bad contra_edge")
            a, b = need_int(ce[0]), need_int(ce[1])
            pair = (a, b) if a < b else (b, a)
            need(pair in eset, f"contra_edge {pair} not in E")
            need(find(a) == find(b), f"contra_edge {pair} endpoints not proven parallel")
            return 1 + len(steps)
        elif kind == 'split_c4':
            a, b = [need_int(v) for v in node['pair1']]
            c, d = [need_int(v) for v in node['pair2']]
            for v in (a, b, c, d):
                need(0 <= v < R, "c4 vertex out of range")
            need(cur_orth(a, c) and cur_orth(a, d) and cur_orth(b, c) and cur_orth(b, d), "c4 edges missing")
            p1 = list(parent); p1[max(find(a), find(b))] = min(find(a), find(b))
            p2 = list(parent); p2[max(find(c), find(d))] = min(find(c), find(d))
            return len(steps) + replay(node['left'], p1, depth + 1) + replay(node['right'], p2, depth + 1)
        elif kind == 'split_2zero':
            t1 = cur_tri(node['t1'])
            t2 = cur_tri(node['t2'])
            x1, y1 = [need_int(v) for v in node['e1']]
            x2, y2 = [need_int(v) for v in node['e2']]
            need(x1 in t1 and x2 in t1 and x1 != x2, "2zero t1 mismatch")
            need(y1 in t2 and y2 in t2 and y1 != y2, "2zero t2 mismatch")
            need(cur_orth(x1, y1) and cur_orth(x2, y2), "2zero edges missing")
            p1 = list(parent); p1[max(find(x2), find(y1))] = min(find(x2), find(y1))
            p2 = list(parent); p2[max(find(x1), find(y2))] = min(find(x1), find(y2))
            return len(steps) + replay(node['left'], p1, depth + 1) + replay(node['right'], p2, depth + 1)
        else:
            raise CertError(f"unknown proof node kind: {kind!r}")

    nsteps = replay(proof, range(R), 0)
    return {'method': 'pole_4basis', 'R': R, 'edges': len(el), 'steps': nsteps}


def verify_dual_cert(cert):
    method = cert.get('method')
    need(method in ('M_lp', 'M_sdp', 'regamma_sdp', 'regamma_qab_sdp'), f"unknown method {method!r}")
    R, el, eset = parse_and_validate_graph(cert)

    raw_tris = cert.get('tris', [])
    need(isinstance(raw_tris, list), "tris must be list")
    tris = []
    for t in raw_tris:
        need(isinstance(t, list) and len(t) == 3, f"bad triangle {t!r}")
        a, b, c = need_int(t[0]), need_int(t[1]), need_int(t[2])
        need(0 <= a < R and 0 <= b < R and 0 <= c < R, f"triangle vertex out of range: {t}")
        need(len({a, b, c}) == 3, f"degenerate triangle: {t}")
        for u, v in ((a, b), (a, c), (b, c)):
            pair = (u, v) if u < v else (v, u)
            need(pair in eset, f"triangle {t} missing edge {pair}")
        tris.append((a, b, c))

    C_const = 0
    c_m = defaultdict(int)
    c_t = defaultdict(int)

    def has_e(u, v):
        return (u, v) in eset if u < v else (v, u) in eset

    def add_m(u, v, coef):
        nonlocal C_const
        if coef == 0:
            return
        if u == v:
            C_const += coef
            return
        if u > v:
            u, v = v, u
        if (u, v) in eset:
            return
        c_m[(u, v)] += coef

    def add_t(u, v, w, coef):
        nonlocal C_const
        if coef == 0:
            return
        if u > v: u, v = v, u
        if v > w: v, w = w, v
        if u > v: u, v = v, u
        if u == v:
            add_m(u, w, coef)
            return
        if v == w:
            add_m(u, v, coef)
            return
        if (u, v) in eset or (u, w) in eset or (v, w) in eset:
            return
        c_t[(u, v, w)] += coef

    # Z_M block: <Z_M, 3M - J> >= 0
    n_spd = 0
    zm_flat = cert.get('Z_M')
    if zm_flat is not None:
        need(method != 'M_lp', "M_lp must not contain Z_M")
        ZM = verify_int_spd_bareiss(R, zm_flat, 'Z_M')
        n_spd += 1
        for i in range(R):
            zii = ZM[i][i]
            if zii:
                C_const += 2 * zii
            for j in range(i + 1, R):
                zij = ZM[i][j]
                if zij:
                    w = 2 * zij
                    add_m(i, j, 3 * w)
                    C_const -= w

    # Z_u blocks: <Z_u, B_u> >= 0 where (B_u)_{v,w} = Re Tr(P_u P_v P_w) = T_{u,v,w}
    zu_list = cert.get('Z_u', [])
    need(isinstance(zu_list, list), "Z_u must be list")
    if zu_list:
        need(method in ('regamma_sdp', 'regamma_qab_sdp'), f"{method} must not contain Z_u")
    for idx, entry in enumerate(zu_list):
        need(isinstance(entry, dict), f"bad Z_u[{idx}]")
        u = need_int(entry.get('u'), f'Z_u[{idx}].u')
        need(0 <= u < R, f"Z_u[{idx}].u out of range")
        Su = entry.get('S')
        need(isinstance(Su, list) and len(Su) >= 1, f"bad Z_u[{idx}].S")
        Su_i = [need_int(v, f'Z_u[{idx}].S') for v in Su]
        need(all(0 <= v < R for v in Su_i) and len(set(Su_i)) == len(Su_i), f"invalid Z_u[{idx}].S")
        Zu = verify_int_spd_bareiss(len(Su_i), entry.get('upper'), f'Z_u[{u}]')
        n_spd += 1
        k = len(Su_i)
        for i in range(k):
            vi = Su_i[i]
            zii = Zu[i][i]
            if zii:
                add_t(u, vi, vi, zii)
            for j in range(i + 1, k):
                zij = Zu[i][j]
                if zij:
                    add_t(u, vi, Su_i[j], 2 * zij)

    # Z_q blocks: <Z_q, B_{Q_{ab}}> >= 0 where Q_{ab} = I_3 - P_a - P_b for edge (a,b) in E
    zq_list = cert.get('Z_q', [])
    need(isinstance(zq_list, list), "Z_q must be list")
    if zq_list:
        need(method == 'regamma_qab_sdp', f"{method} must not contain Z_q")
    for idx, entry in enumerate(zq_list):
        need(isinstance(entry, dict), f"bad Z_q[{idx}]")
        ed = entry.get('edge')
        need(isinstance(ed, list) and len(ed) == 2, f"bad Z_q[{idx}].edge")
        a, b = need_int(ed[0]), need_int(ed[1])
        need(0 <= a < R and 0 <= b < R and has_e(a, b), f"Z_q[{idx}] edge {(a, b)} not in E")
        Sq = entry.get('S')
        need(isinstance(Sq, list) and len(Sq) >= 1, f"bad Z_q[{idx}].S")
        Sq_i = [need_int(v, f'Z_q[{idx}].S') for v in Sq]
        need(all(0 <= v < R for v in Sq_i) and len(set(Sq_i)) == len(Sq_i), f"invalid Z_q[{idx}].S")
        Zq = verify_int_spd_bareiss(len(Sq_i), entry.get('upper'), f'Z_q[{a},{b}]')
        n_spd += 1
        k = len(Sq_i)
        for i in range(k):
            vi = Sq_i[i]
            zii = Zq[i][i]
            if zii:
                add_m(vi, vi, zii)
                add_t(a, vi, vi, -zii)
                add_t(b, vi, vi, -zii)
            for j in range(i + 1, k):
                zij = Zq[i][j]
                if zij:
                    vj = Sq_i[j]
                    w = 2 * zij
                    add_m(vi, vj, w)
                    add_t(a, vi, vj, -w)
                    add_t(b, vi, vj, -w)

    # mu: val * (1 - M_{av} - M_{bv}) >= 0 for (a,b) in E, val >= 0
    for item in cert.get('mu', []):
        need(isinstance(item, list) and len(item) == 4, f"bad mu item {item!r}")
        a, b, v, val = [need_int(x, 'mu') for x in item]
        need(0 <= a < R and 0 <= b < R and 0 <= v < R and has_e(a, b), f"mu edge {(a,b)} not in E")
        need(val >= 0, f"negative mu multiplier {val}")
        if val:
            C_const += val
            add_m(a, v, -val)
            add_m(b, v, -val)

    # nu: val * (M_{ac} + M_{ad} + M_{bc} + M_{bd} - 1) >= 0 for (a,b), (c,d) in E, val >= 0
    for item in cert.get('nu', []):
        need(isinstance(item, list) and len(item) == 5, f"bad nu item {item!r}")
        a, b, c, d, val = [need_int(x, 'nu') for x in item]
        need(0 <= a < R and 0 <= b < R and 0 <= c < R and 0 <= d < R, "nu vertex out of range")
        need(has_e(a, b) and has_e(c, d), f"nu edges {(a,b)}, {(c,d)} not both in E")
        need(val >= 0, f"negative nu multiplier {val}")
        if val:
            C_const -= val
            add_m(a, c, val)
            add_m(a, d, val)
            add_m(b, c, val)
            add_m(b, d, val)

    # alpha: val * (M_{t0,v} + M_{t1,v} + M_{t2,v} - 1) = 0 for triangle t, val in Z
    ntri = len(tris)
    for item in cert.get('alpha', []):
        need(isinstance(item, list) and len(item) == 3, f"bad alpha item {item!r}")
        ti, v, val = [need_int(x, 'alpha') for x in item]
        need(0 <= ti < ntri and 0 <= v < R, f"alpha index out of range {(ti, v)}")
        if val:
            t0, t1, t2 = tris[ti]
            C_const -= val
            add_m(t0, v, val)
            add_m(t1, v, val)
            add_m(t2, v, val)

    # beta: val * (T_{u,t0,w} + T_{u,t1,w} + T_{u,t2,w} - M_{u,w}) = 0 for triangle t, val in Z
    beta_list = cert.get('beta', [])
    if beta_list:
        need(method in ('regamma_sdp', 'regamma_qab_sdp'), f"{method} must not contain beta")
    for item in beta_list:
        need(isinstance(item, list) and len(item) == 4, f"bad beta item {item!r}")
        ti, u, w, val = [need_int(x, 'beta') for x in item]
        need(0 <= ti < ntri and 0 <= u < R and 0 <= w < R, f"beta index out of range {(ti, u, w)}")
        if val:
            t0, t1, t2 = tris[ti]
            add_t(u, t0, w, val)
            add_t(u, t1, w, val)
            add_t(u, t2, w, val)
            add_m(u, w, -val)

    sum_pos_m = sum(v for v in c_m.values() if v > 0)
    sum_abs_t = sum(abs(v) for v in c_t.values())
    rhs = C_const + sum_pos_m + sum_abs_t
    need(rhs < 0, f"certificate does NOT yield contradiction: rhs={rhs} >= 0 (C={C_const}, +M={sum_pos_m}, |T|={sum_abs_t})")
    return {
        'method': method, 'R': R, 'edges': len(el), 'tris': ntri,
        'spd_blocks': n_spd, 'C_const': C_const,
        'sum_pos_m': sum_pos_m, 'sum_abs_t': sum_abs_t, 'rhs': rhs,
    }


def verify_cert(cert):
    need(isinstance(cert, dict), "certificate must be a JSON object")
    if cert.get('method') == 'pole_4basis':
        return verify_pole_4basis_cert(cert)
    return verify_dual_cert(cert)


def check_source_match(cert):
    src = cert.get('source')
    if not src:
        return "no-source"
    fn = src['file']
    p = ROOT / fn
    need(p.is_file(), f"source file not found: {p}")
    d = json.loads(p.read_text())
    ci = src['core_index']
    key = src.get('list_key', 'cores_non')
    raw_ed = d[key][ci]['cedges']
    vs = sorted({int(v) for e in raw_ed for v in e})
    mp = {v: i for i, v in enumerate(vs)}
    expected = sorted({(min(mp[int(a)], mp[int(b)]), max(mp[int(a)], mp[int(b)])) for a, b in raw_ed})
    actual = sorted((min(e[0], e[1]), max(e[0], e[1])) for e in cert['edges'])
    need(actual == expected, f"edges do not match source {fn}[{key}][{ci}]")
    need(cert.get('orig_verts') == vs, f"orig_verts mismatch for source {fn}[{key}][{ci}]")
    return f"{fn}[{key}][{ci}]"


def expect_reject(fn, desc):
    try:
        fn()
    except CertError:
        return
    raise AssertionError(f"NEGATIVE CONTROL ACCEPTED (should have been rejected): {desc}")


def run_negative_controls(cert, name):
    count = 0
    # 1. Drop an edge that is guaranteed to break the proof (try every edge; assert ALL break or at least first breaking)
    # Wait: for a truly minimal proof, dropping a used edge must fail!
    method = cert['method']
    if method == 'pole_4basis':
        # Drop contra_edge from leftmost leaf
        node = cert['proof']
        while node['kind'] != 'leaf':
            node = node['left']
        ce = sorted(node['contra_edge'])
        mut = copy.deepcopy(cert)
        mut['edges'] = [e for e in mut['edges'] if sorted(e) != ce]
        expect_reject(lambda: verify_cert(mut), f"{name}: drop contra_edge {ce}")
        count += 1
        # Corrupt 4basis step
        mut2 = copy.deepcopy(cert)
        if mut2['proof']['steps']:
            mut2['proof']['steps'][0]['rule'] = 'bogus'
            expect_reject(lambda: verify_cert(mut2), f"{name}: bogus step rule")
            count += 1
        return count

    # Dual cert negative controls:
    # (a) Drop an edge appearing in a triangle (if any)
    if cert.get('tris'):
        t0, t1, _ = cert['tris'][0]
        target = sorted([t0, t1])
        mut = copy.deepcopy(cert)
        mut['edges'] = [e for e in mut['edges'] if sorted(e) != target]
        expect_reject(lambda: verify_cert(mut), f"{name}: drop triangle edge {target}")
        count += 1
    # (b) Drop an edge appearing in nu or mu (if any)
    if cert.get('nu'):
        a, b = cert['nu'][0][0], cert['nu'][0][1]
        target = sorted([a, b])
        mut = copy.deepcopy(cert)
        mut['edges'] = [e for e in mut['edges'] if sorted(e) != target]
        expect_reject(lambda: verify_cert(mut), f"{name}: drop nu edge {target}")
        count += 1
    # (c) Flip sign of a positive multiplier (mu or nu)
    if cert.get('mu'):
        mut = copy.deepcopy(cert)
        mut['mu'][0][3] = -abs(mut['mu'][0][3]) - 1
        expect_reject(lambda: verify_cert(mut), f"{name}: negative mu")
        count += 1
    if cert.get('nu'):
        mut = copy.deepcopy(cert)
        mut['nu'][0][4] = -abs(mut['nu'][0][4]) - 1
        expect_reject(lambda: verify_cert(mut), f"{name}: negative nu")
        count += 1
    # (d) Break SPD of Z_M or Z_u[0] by setting [0,0] diagonal entry to -1
    if cert.get('Z_M') is not None:
        mut = copy.deepcopy(cert)
        mut['Z_M'][0] = -1
        expect_reject(lambda: verify_cert(mut), f"{name}: non-SPD Z_M")
        count += 1
    if cert.get('Z_u'):
        mut = copy.deepcopy(cert)
        mut['Z_u'][0]['upper'][0] = 0
        expect_reject(lambda: verify_cert(mut), f"{name}: singular Z_u[0]")
        count += 1
    # (e) Inject float into alpha/mu/Z_M
    mut = copy.deepcopy(cert)
    if mut.get('alpha'):
        mut['alpha'][0][2] = float(mut['alpha'][0][2])
    elif mut.get('mu'):
        mut['mu'][0][3] = float(mut['mu'][0][3])
    expect_reject(lambda: verify_cert(mut), f"{name}: float multiplier injection")
    count += 1
    # (f) Inject bogus non-triangle triple into tris
    R = cert['R']
    eset = {(min(e[0], e[1]), max(e[0], e[1])) for e in cert['edges']}
    for a, b, c in itertools.combinations(range(R), 3):
        if not ((a, b) in eset and (a, c) in eset and (b, c) in eset):
            mut = copy.deepcopy(cert)
            mut['tris'] = list(mut.get('tris', [])) + [[a, b, c]]
            expect_reject(lambda: verify_cert(mut), f"{name}: bogus triangle {(a,b,c)}")
            count += 1
            break
    # (g) Erase ALL multipliers except a huge positive shift (must fail rhs < 0)
    mut = copy.deepcopy(cert)
    mut['alpha'] = []; mut['beta'] = []; mut['nu'] = []; mut['mu'] = []
    mut['Z_u'] = []; mut['Z_q'] = []; mut['Z_M'] = None
    expect_reject(lambda: verify_cert(mut), f"{name}: empty dual certificate")
    count += 1
    return count


def main():
    if not __debug__:
        raise SystemExit("ERROR: Run with assertions enabled (do NOT pass -O).")
    ap = argparse.ArgumentParser(description="Standalone exact verifier for Round 4 proj13 certificates.")
    ap.add_argument('certs', nargs='*', help='Certificate JSON files to verify')
    ap.add_argument('--selftest', action='store_true', help='Run hostile negative controls')
    ap.add_argument('--check-sources', action='store_true', help='Verify edges match source core JSON files')
    args = ap.parse_args()

    t0 = time.time()
    n_mon = verify_4basis_sos_lemma()
    print(f"[PASS] Exact 4-basis 10-ray SOS identity over Z[i] ({n_mon} strictly positive even monomials).")
    if args.selftest:
        expect_reject(lambda: verify_4basis_sos_lemma(mutate_sign=True), "mutated 4-basis SOS sign")
        print("[PASS] Negative control rejected: mutated 4-basis SOS sign.")

    m0, m1 = verify_5x8_shared_ray_necessity()
    print(f"[PASS] Exact 5x8 shared-ray necessity at |Phi_3>: max0={m0} (8*{m0}=200<243), "
          f"max1={m1} ({m1}+7*{m0}=240<243) => sum E(a,b) >= 2 (verified on all 243 words).")

    reiman = verify_reiman_min_rays()
    print(f"[PASS] Exact Reiman C4-free minimum distinct rays: "
          f"k=7 (6x7 uncond) => R>={reiman[7][0]}, "
          f"k=8 (5x8 uncond) => R>={reiman[8][0]}, "
          f"k=13 (no A_x=B_y) => R>={reiman[13][0]}.")

    zhist, n_cab_tris, ab_eq = verify_e57_and_cabello(selftest=args.selftest)
    print(f"[PASS] Exact E57 (57 rays, 22 bases over Z[omega]): zero-hist={sorted(zhist.items())}, "
          f"0 violations of 4-basis lemma; Cabello 5x9 (33v, 78e, {n_cab_tris} tris, {ab_eq} AB-shared): "
          f"0/243 surviving words, exact rational Re-Gamma constraints hold, canonical lex-leader PASS.")

    tot_neg = 0
    for cpath in args.certs:
        tc = time.time()
        p = Path(cpath)
        cert = json.loads(p.read_text())
        info = verify_cert(cert)
        src_msg = f" src={check_source_match(cert)}" if args.check_sources else ""
        if info['method'] == 'pole_4basis':
            print(f"[PASS] {p.name:28s} {info['R']:2d}v/{info['edges']:2d}e  method={info['method']:12s} "
                  f"steps={info['steps']}{src_msg} ({time.time()-tc:.3f}s)")
        else:
            print(f"[PASS] {p.name:28s} {info['R']:2d}v/{info['edges']:2d}e  method={info['method']:12s} "
                  f"spd={info['spd_blocks']:2d} rhs={info['rhs']} (C={info['C_const']}, +M={info['sum_pos_m']}, |T|={info['sum_abs_t']})"
                  f"{src_msg} ({time.time()-tc:.3f}s)")
        if args.selftest:
            nc = run_negative_controls(cert, p.name)
            tot_neg += nc

    if args.selftest:
        print(f"[PASS] All {tot_neg} per-certificate hostile negative controls rejected (+ 3 global controls).")
    print(f"ALL CHECKS PASSED in {time.time() - t0:.2f}s (stdlib Python {sys.version.split()[0]}).")


if __name__ == '__main__':
    main()
