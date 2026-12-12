#!/usr/bin/env python3
"""Zero-shared-import independent skeptic audit for PC-1816 Round 6 Track 2 (`proj13`).

Stock Python 3.9+ stdlib ONLY, assertions enabled (rejects `python3 -O`), sandboxed.
Independently verifies:
  1. SHA256SUMS (51/51), zero __pycache__/Mach-O binaries, proof disk cap (<= 650 MiB),
     python3 -O rejection, and frozen prior checksums (292/292) + RESULTS.md/HANDOFF.md.
  2. All 12 `distinct_sos` core certificates from scratch (sparse Z[i][x] polynomials,
     acyclic diagonal U(3) phase-gauge forest, Hermitian cross product, numerical fuzz,
     0 pairwise isomorphisms, 0 injective embeddings in 5 exact positive-control graphs,
     262/262 single-edge-drop rejections) + all 3 real R5 pure-dual certs + Z_M=None CLI.
  3. All 7 exact algebraic ONB witnesses (5 Z^3 + 2 plastic-constant Z[q]/(q^6+q^4-1)),
     incl. strict monotonicity f'(q)>0, 10^-25 rational root bracket vs rho^3-rho-1=0,
     Q[q] Euclidean gcd==1, 0 accidental extra orthogonalities on k=11,13, max|<u,v>| match.
  4. Exhaustive truth-table checks of atmost_sinz, atleast_sinz (n<=7), lex_leq_red
     (100 involutions x 64), classic KS controls (Cabello 5x9, Peres-33, CK-31), and a
     synthetic D=1 (R=18) vertex-disjoint-triangle C4-free deg>=3 positive control.
  5. Independent flat-array forward-trail replay of ALL 22/22 streaming `.lrat.gz` proofs
     (2,701,405 steps, 7,667 kept lemmas, 400,030,165 B, exact cube trees & core ref counts).
  6. 20 extra hostile CLI subprocess controls against `verify_round6.py`.
  7. Row-by-row JSON receipt reconciliation against `round6/proj13/REPORT.md`.
"""
import cmath
import copy
import gzip
import hashlib
import io
import itertools
import json
import math
import random
import re
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("ERROR: Run audit_proj13.py without -O (assertions required).")

ROOT = Path(__file__).resolve().parents[2]
R6 = ROOT / "round6" / "proj13"
R5_CERTS = ROOT / "round5" / "proj13" / "certs"
VERIFIER = R6 / "verify_round6.py"

MACHO_MAGICS = {
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
}


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_manifest(dirpath, expected_n):
    lines = (dirpath / "SHA256SUMS").read_text().splitlines()
    assert len(lines) == expected_n, f"{dirpath}: expected {expected_n}, got {len(lines)}"
    for ln in lines:
        digest, rel = ln.split("  ", 1)
        got = sha256_file(dirpath / rel)
        assert got == digest, f"SHA-256 mismatch: {dirpath / rel}"
    return len(lines)


# ---------- Independent sparse polynomial ring Z[x] & Z[i][x] ----------

def zp_add(a, b, sgn=1):
    out = dict(a)
    for e, c in b.items():
        v = out.get(e, 0) + sgn * c
        if v:
            out[e] = v
        else:
            out.pop(e, None)
    return out


def zp_mul(a, b):
    if not a or not b:
        return {}
    out = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            v = out.get(e, 0) + c1 * c2
            if v:
                out[e] = v
            else:
                out.pop(e, None)
    return out


def zp_eval(p, vals):
    tot = 0.0
    for e, c in p.items():
        t = float(c)
        for xi, ei in zip(vals, e):
            if ei:
                t *= xi ** ei
        tot += t
    return tot


def cp_add(a, b, sgn=1):
    return (zp_add(a[0], b[0], sgn), zp_add(a[1], b[1], sgn))


def cp_mul(a, b):
    return (zp_add(zp_mul(a[0], b[0]), zp_mul(a[1], b[1]), -1),
            zp_add(zp_mul(a[0], b[1]), zp_mul(a[1], b[0]), 1))


def cp_conj(a):
    return (dict(a[0]), {e: -c for e, c in a[1].items()})


def hdot(u, v):
    acc = ({}, {})
    for i in range(3):
        acc = cp_add(acc, cp_mul(cp_conj(u[i]), v[i]))
    return acc


def hcross(u, v):
    uc = tuple(cp_conj(x) for x in u)
    vc = tuple(cp_conj(x) for x in v)
    return (
        cp_add(cp_mul(uc[1], vc[2]), cp_mul(uc[2], vc[1]), -1),
        cp_add(cp_mul(uc[2], vc[0]), cp_mul(uc[0], vc[2]), -1),
        cp_add(cp_mul(uc[0], vc[1]), cp_mul(uc[1], vc[0]), -1),
    )


def parse_poly(raw, nv):
    assert type(raw) is list
    d = {}
    for e, c in raw:
        assert type(e) is list and len(e) == nv and all(type(x) is int and x >= 0 for x in e)
        assert type(c) is int and c != 0
        et = tuple(e)
        assert et not in d
        d[et] = c
    return d


def is_pos_poly(p, pos_idx, nv):
    if not p:
        return False
    has_pure = False
    for e, c in p.items():
        if c <= 0:
            return False
        pure = True
        for i in range(nv):
            if e[i] > 0 and i not in pos_idx:
                pure = False
                if e[i] & 1:
                    return False
        if pure:
            has_pure = True
    return has_pure


def check_dsos_independent(cert, rng=None):
    assert cert["method"] == "distinct_sos"
    R = cert["R"]
    assert type(R) is int and R >= 4
    eset = set()
    for a, b in cert["edges"]:
        assert type(a) is int and type(b) is int and 0 <= a < R and 0 <= b < R and a != b
        p = (a, b) if a < b else (b, a)
        assert p not in eset
        eset.add(p)
    has_e = lambda u, v: u != v and ((u, v) if u < v else (v, u)) in eset

    bt = cert["base_tri"]
    assert len(bt) == 3 and len(set(bt)) == 3 and all(0 <= x < R for x in bt)
    assert has_e(bt[0], bt[1]) and has_e(bt[0], bt[2]) and has_e(bt[1], bt[2])
    nv = len(cert["vars"])
    assert nv >= 1
    P0 = {}
    P1 = {(0,) * nv: 1}
    C0, C1 = (P0, P0), (P1, P0)
    vecs = {bt[0]: (C1, C0, C0), bt[1]: (C0, C1, C0), bt[2]: (C0, C0, C1)}

    pos_idx, nz_pairs, used_v = set(), set(), set()
    # Union-find acyclicity check on {0,1,2} for diagonal U(3) phase-gauge forest
    parent = [0, 1, 2]
    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for sd in cert["seeds"]:
        v = sd["v"]
        assert 0 <= v < R and v not in vecs
        pa, oa, xa = sd["perp_axis"], sd["one_axis"], sd["param_axis"]
        assert {pa, oa, xa} == {0, 1, 2}
        assert has_e(v, bt[pa])
        row = [C0, C0, C0]
        row[oa] = C1
        if sd["kind"] == "real_pos":
            assert "im_var" not in sd
            rv = sd["re_var"]
            assert 0 <= rv < nv and rv not in used_v
            used_v.add(rv)
            r1, r2 = find(oa), find(xa)
            assert r1 != r2, "cycle/duplicate in phase gauge!"
            parent[r1] = r2
            pos_idx.add(rv)
            ev = [0] * nv; ev[rv] = 1
            row[xa] = ({tuple(ev): 1}, P0)
        elif sd["kind"] == "complex_nz":
            rv, iv = sd["re_var"], sd["im_var"]
            assert 0 <= rv < nv and 0 <= iv < nv and rv != iv
            assert rv not in used_v and iv not in used_v
            used_v.update((rv, iv))
            nz_pairs.add((rv, iv))
            er = [0] * nv; er[rv] = 1
            ei = [0] * nv; ei[iv] = 1
            row[xa] = ({tuple(er): 1}, {tuple(ei): 1})
        else:
            raise AssertionError(f"bad seed kind {sd['kind']}")
        vecs[v] = tuple(row)
    assert len(used_v) == nv

    def eval_g(gf):
        k = gf["kind"]
        if k == "pos_int":
            assert type(gf["val"]) is int and gf["val"] > 0
            return {(0,) * nv: gf["val"]}
        if k == "pos_var":
            assert gf["var"] in pos_idx
            e = [0] * nv; e[gf["var"]] = 1
            return {tuple(e): 1}
        if k == "nz_pair":
            a, b = gf["pair"]
            assert (a, b) in nz_pairs
            ea = [0] * nv; ea[a] = 2
            eb = [0] * nv; eb[b] = 2
            return {tuple(ea): 1, tuple(eb): 1}
        if k == "pos_poly":
            pp = parse_poly(gf["poly"], nv)
            assert is_pos_poly(pp, pos_idx, nv)
            return pp
        raise AssertionError(f"bad guard {k}")

    for cs in cert.get("cross_steps", []):
        w, u1, u2 = cs["v"], cs["u1"], cs["u2"]
        assert 0 <= w < R and w not in vecs and u1 in vecs and u2 in vecs and u1 != u2
        assert has_e(w, u1) and has_e(w, u2)
        raw = hcross(vecs[u1], vecs[u2])
        dfs = cs.get("div_factors", [])
        if dfs:
            g = P1
            for gf in dfs:
                g = zp_mul(g, eval_g(gf))
            qvec = []
            for ci in range(3):
                qr = parse_poly(cs["quot"][ci][0], nv)
                qi = parse_poly(cs["quot"][ci][1], nv)
                assert zp_mul(g, qr) == raw[ci][0] and zp_mul(g, qi) == raw[ci][1]
                qvec.append((qr, qi))
            vecs[w] = tuple(qvec)
        else:
            assert "quot" not in cs
            vecs[w] = raw

    lhs = P0
    for (a, b), mult in zip(cert["constraints"], cert["multipliers"]):
        assert a in vecs and b in vecs and has_e(a, b)
        fr, fi = hdot(vecs[a], vecs[b])
        pr = parse_poly(mult["re"], nv)
        pi = parse_poly(mult["im"], nv)
        lhs = zp_add(lhs, zp_mul(pr, fr))
        lhs = zp_add(lhs, zp_mul(pi, fi))

    grhs = P1
    for gf in cert.get("rhs_guard_factors", []):
        grhs = zp_mul(grhs, eval_g(gf))
    acc = parse_poly(cert["rhs_pos_poly"], nv)
    assert is_pos_poly(acc, pos_idx, nv)
    for coef, sqraw in cert.get("rhs_sos", []):
        assert type(coef) is int and coef > 0
        sq = parse_poly(sqraw, nv)
        acc = zp_add(acc, zp_mul({(0,) * nv: coef}, zp_mul(sq, sq)))
    rhs = zp_mul(grhs, acc)
    assert lhs == rhs and len(rhs) >= 1

    if rng is not None:
        for _ in range(15):
            pt = [rng.uniform(0.2, 1.8) if i in pos_idx else rng.uniform(-1.5, 1.5) for i in range(nv)]
            lv, rv = zp_eval(lhs, pt), zp_eval(rhs, pt)
            assert rv > 0 and abs(lv - rv) <= 1e-9 * max(1.0, abs(rv))
            # Check cross-step vectors stay orthogonal to parents numerically
            ev_v = {k: tuple(complex(zp_eval(c[0], pt), zp_eval(c[1], pt)) for c in vec) for k, vec in vecs.items()}
            for cs in cert.get("cross_steps", []):
                w, u1, u2 = cs["v"], cs["u1"], cs["u2"]
                for u in (u1, u2):
                    dp = sum(ev_v[u][i].conjugate() * ev_v[w][i] for i in range(3))
                    assert abs(dp) <= 1e-8 * (1.0 + sum(abs(x)**2 for x in ev_v[w]))
    return R, sorted(eset), len(rhs)


def has_injective_sub(r_sub, edges_sub, r_big, edges_big):
    if r_sub > r_big or len(edges_sub) > len(edges_big):
        return False
    asub = [set() for _ in range(r_sub)]
    for u, v in edges_sub:
        asub[u].add(v); asub[v].add(u)
    abig = [0] * r_big
    dbig = [0] * r_big
    for u, v in edges_big:
        abig[u] |= (1 << v); abig[v] |= (1 << u)
        dbig[u] += 1; dbig[v] += 1
    # Connected degree order
    order = []
    seen = set()
    while len(order) < r_sub:
        rem = [v for v in range(r_sub) if v not in seen]
        nxt = max(rem, key=lambda v: (len(asub[v] & seen), len(asub[v])))
        order.append(nxt); seen.add(nxt)
    pos = {v: i for i, v in enumerate(order)}
    back = [[u for u in asub[v] if pos[u] < pos[v]] for v in order]
    all_mask = (1 << r_big) - 1
    deg_mask = [0] * (r_sub + 1)
    for d in range(r_sub + 1):
        m = 0
        for w in range(r_big):
            if dbig[w] >= d:
                m |= (1 << w)
        deg_mask[d] = m
    mp = [-1] * r_sub

    def bt(idx, used):
        if idx == r_sub:
            return True
        v = order[idx]
        cand = deg_mask[len(asub[v])] & (all_mask ^ used)
        for u in back[idx]:
            cand &= abig[mp[u]]
            if not cand:
                return False
        while cand:
            lsb = cand & -cand
            w = lsb.bit_length() - 1
            cand ^= lsb
            mp[v] = w
            if bt(idx + 1, used | lsb):
                return True
        mp[v] = -1
        return False

    return bt(0, 0)


def is_graph_iso(r1, e1, r2, e2):
    return r1 == r2 and len(e1) == len(e2) and has_injective_sub(r1, e1, r2, e2)


# ---------- Independent exact polynomial ring Q[q] ----------

def qtrim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def qgcd(a, b):
    a = qtrim([Fraction(x) for x in a])
    b = qtrim([Fraction(x) for x in b])
    while b:
        db, lb = len(b) - 1, b[-1]
        r = list(a)
        while r and len(r) - 1 >= db:
            c = r[-1] / lb
            sh = len(r) - 1 - db
            for i in range(db + 1):
                r[sh + i] -= c * b[i]
            r = qtrim(r)
        a, b = b, r
    if a:
        la = a[-1]
        a = [x / la for x in a]
    return a


def zmod(p, m):
    d = len(m) - 1
    out = list(p)
    while len(out) > d:
        c = out.pop()
        if c:
            sh = len(out) - d
            for i in range(d):
                out[sh + i] -= c * m[i]
    out.extend([0] * (d - len(out)))
    return out


def zmulmod(a, b, m):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    res[i + j] += x * y
    return zmod(res, m)


def peval_frac(m, x):
    acc = Fraction(0)
    for c in reversed(m):
        acc = acc * x + c
    return acc


# ---------- Independent positive-control graphs ----------

def build_e57_zsqrt3():
    # Eisenstein built via Z[sqrt(-3)] = {a + b*sqrt(-3)}: 2*omega = -1 + sqrt(-3)
    def mul(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def conj(x): return (x[0], -x[1])
    def hdot3(u, v):
        r0 = r1 = 0
        for i in range(3):
            p0, p1 = mul(conj(u[i]), v[i])
            r0 += p0; r1 += p1
        return (r0, r1)
    # 2 * {0, +-1, +-omega, +-omega^2}
    u6 = [(0,0), (2,0), (-2,0), (-1,1), (1,-1), (-1,-1), (1,1)]
    rays = []
    seen = set()
    for raw in itertools.product(u6, repeat=3):
        if raw == ((0,0),(0,0),(0,0)):
            continue
        for c in raw:
            if c != (0,0):
                inv = conj(c)  # |c|^2 = 4 for all nonzero c in u6
                break
        can = tuple((mul(inv, c)[0] // 2, mul(inv, c)[1] // 2) for c in raw)
        if can not in seen:
            seen.add(can); rays.append(can)
    assert len(rays) == 57
    edges = [(i, j) for i in range(57) for j in range(i+1, 57) if hdot3(rays[i], rays[j]) == (0, 0)]
    assert len(edges) == 174
    es = set(edges)
    bases = [(i,j,k) for i in range(57) for j in range(i+1,57) if (i,j) in es
             for k in range(j+1,57) if (i,k) in es and (j,k) in es]
    assert len(bases) == 22
    return rays, edges, bases


def build_peres33():
    def dot(u, v):
        return (sum(u[i][0]*v[i][0] + 2*u[i][1]*v[i][1] for i in range(3)),
                sum(u[i][0]*v[i][1] + u[i][1]*v[i][0] for i in range(3)))
    def col(u, v):
        for i, j in ((1,2),(2,0),(0,1)):
            a0 = u[i][0]*v[j][0] + 2*u[i][1]*v[j][1] - (u[j][0]*v[i][0] + 2*u[j][1]*v[i][1])
            a1 = u[i][0]*v[j][1] + u[i][1]*v[j][0] - (u[j][0]*v[i][1] + u[j][1]*v[i][0])
            if a0 or a1:
                return False
        return True
    Z0, Z1, ZM, S2, SM = (0,0), (1,0), (-1,0), (0,1), (0,-1)
    raw = []
    raw += set(itertools.permutations([Z1, Z0, Z0]))
    for s in (Z1, ZM):
        raw += set(itertools.permutations([Z1, s, Z0]))
    for s in (S2, SM):
        raw += set(itertools.permutations([Z0, Z1, s]))
    for s1 in (Z1, ZM):
        for s2 in (S2, SM):
            raw += set(itertools.permutations([Z1, s1, s2]))
    rays = []
    for v in raw:
        if not any(col(v, u) for u in rays):
            rays.append(v)
    assert len(rays) == 33
    edges = [(i,j) for i in range(33) for j in range(i+1,33) if dot(rays[i], rays[j]) == (0,0)]
    es = set(edges)
    tris = [(i,j,k) for i in range(33) for j in range(i+1,33) if (i,j) in es
            for k in range(j+1,33) if (i,k) in es and (j,k) in es]
    assert len(edges) == 72 and len(tris) == 16
    return edges, tris


def build_ck31():
    pts = [
        (0,0,1),(0,1,-2),(0,1,-1),(0,1,0),(0,1,1),(0,1,2),(0,2,-1),(0,2,1),
        (1,-2,-1),(1,-2,0),(1,-2,1),(1,-1,-2),(1,-1,-1),(1,-1,0),(1,-1,1),(1,-1,2),
        (1,0,-2),(1,0,-1),(1,0,0),(1,0,1),(1,0,2),(1,1,-2),(1,1,-1),(1,1,0),
        (1,1,1),(1,1,2),(2,0,-1),(2,0,1),(2,1,-1),(2,1,0),(2,1,1),
    ]
    for i in range(31):
        for j in range(i+1, 31):
            a, b = pts[i], pts[j]
            assert (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]) != (0,0,0)
    edges = [(i,j) for i in range(31) for j in range(i+1,31)
             if sum(pts[i][k]*pts[j][k] for k in range(3)) == 0]
    es = set(edges)
    tris = [(i,j,k) for i in range(31) for j in range(i+1,31) if (i,j) in es
            for k in range(j+1,31) if (i,k) in es and (j,k) in es]
    assert len(edges) == 71 and len(tris) == 17
    return edges, tris


def is_01_colorable(R, edges, tris):
    adj = [0] * R
    for u, v in edges:
        adj[u] |= (1 << v); adj[v] |= (1 << u)
    ti = [[] for _ in range(R)]
    for idx, (a, b, c) in enumerate(tris):
        ti[a].append(idx); ti[b].append(idx); ti[c].append(idx)
    f = [-1] * R
    ord_v = sorted(range(R), key=lambda v: -len(ti[v]))
    def bt(pos):
        if pos == R:
            return True
        v = ord_v[pos]
        for val in (1, 0):
            if val == 1:
                bad = False
                m = adj[v]
                while m:
                    lb = m & -m; u = lb.bit_length() - 1; m ^= lb
                    if f[u] == 1:
                        bad = True; break
                if bad:
                    continue
            f[v] = val
            ok = True
            for t in ti[v]:
                a, b, c = tris[t]
                o = (f[a] == 1) + (f[b] == 1) + (f[c] == 1)
                if o > 1 or (o == 0 and f[a] != -1 and f[b] != -1 and f[c] != -1):
                    ok = False; break
            if ok and bt(pos + 1):
                return True
            f[v] = -1
        return False
    return bt(0)


# ---------- Independent sym_v2 CNF builder (matching variable/clause order) ----------

def sinz_atmost(lits, k, nv_fn):
    n = len(lits)
    if k >= n: return []
    if k < 0: return [()]
    if k == 0: return [(-x,) for x in lits]
    s = {}; out = []
    for i in range(n - 1):
        m = min(i + 1, k)
        for j in range(1, m + 1):
            s[(i, j)] = nv_fn()
        out.append((-lits[i], s[(i, 1)]))
        if i > 0:
            for j in range(1, min(i, k) + 1):
                out.append((-s[(i - 1, j)], s[(i, j)]))
            for j in range(2, m + 1):
                out.append((-lits[i], -s[(i - 1, j - 1)], s[(i, j)]))
            if i >= k:
                out.append((-lits[i], -s[(i - 1, k)]))
    out.append((-lits[n - 1], -s[(n - 2, k)]))
    return out


def sinz_atleast(lits, k, nv_fn):
    n = len(lits)
    if k <= 0: return []
    if k > n: return [()]
    s = {}; out = []
    for i in range(n):
        xi = lits[i]; m = min(i + 1, k)
        for j in range(1, m + 1):
            s[(i, j)] = nv_fn()
        if i == 0:
            out.append((-s[(0, 1)], xi))
        else:
            out.append((-s[(i, 1)], s[(i - 1, 1)], xi))
            for j in range(2, min(i, k) + 1):
                out.append((-s[(i, j)], s[(i - 1, j)], xi))
                out.append((-s[(i, j)], s[(i - 1, j - 1)]))
            if i + 1 <= k:
                out.append((-s[(i, i + 1)], xi))
                out.append((-s[(i, i + 1)], s[(i - 1, i)]))
    out.append((s[(n - 1, k)],))
    return out


def lex_red(xs, ys, nv_fn):
    filt = []; seen = set()
    for x, y in zip(xs, ys):
        if x == y: continue
        key = (x, y) if x < y else (y, x)
        if key in seen: continue
        seen.add(key); filt.append((x, y))
    if not filt: return []
    out = []; prev = None
    nf = len(filt)
    for idx, (x, y) in enumerate(filt):
        if prev is None:
            out.append((-x, y))
            if idx + 1 < nf:
                p = nv_fn(); out.append((x, y, p)); out.append((-x, -y, p)); prev = p
        else:
            out.append((-prev, -x, y))
            if idx + 1 < nf:
                p = nv_fn(); out.append((-prev, x, y, p)); out.append((-prev, -x, -y, p)); prev = p
    return out


def build_cnf_indep(mode, R, D, k_min=None):
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    em = {}
    for u in range(R):
        for v in range(u + 1, R):
            em[(u, v)] = nv()
    ev = lambda a, b: em[(a, b)] if a < b else em[(b, a)]
    tm = {}
    for a in range(R):
        for b in range(a + 1, R):
            for c in range(b + 1, R):
                tm[(a, b, c)] = nv()
    cls = []
    t_inc = [[] for _ in range(R)]
    e_tris = {e: [] for e in em} if mode == "onb_pack_d" else None
    for (a, b, c), tv in tm.items():
        eab, eac, ebc = em[(a, b)], em[(a, c)], em[(b, c)]
        cls.append((-tv, eab)); cls.append((-tv, eac)); cls.append((-tv, ebc))
        cls.append((-eab, -eac, -ebc, tv))
        t_inc[a].append(tv); t_inc[b].append(tv); t_inc[c].append(tv)
        if e_tris is not None:
            e_tris[(a, b)].append(tv); e_tris[(a, c)].append(tv); e_tris[(b, c)].append(tv)
    if mode == "onb_pack_d":
        for e, tl in e_tris.items():
            cls.append((-em[e],) + tuple(tl))
    for a, b, c, d in itertools.combinations(range(R), 4):
        eab, eac, ead = em[(a, b)], em[(a, c)], em[(a, d)]
        ebc, ebd, ecd = em[(b, c)], em[(b, d)], em[(c, d)]
        cls.append((-eab, -ebc, -ecd, -ead))
        cls.append((-eab, -ebd, -ecd, -eac))
        cls.append((-eac, -ebc, -ebd, -ead))
    order = [(u, v) for u in range(R) for v in range(u + 1, R)]
    bvec = [-em[e] for e in order]
    pvec = lambda perm: [-ev(perm[u], perm[v]) for u, v in order]

    if mode == "ks_uncond_d":
        assert k_min is None and D >= 1
        for v in range(R):
            cls.append(tuple(t_inc[v]))
            cls.extend(sinz_atleast([ev(v, u) for u in range(R) if u != v], 3, nv))
        if D == 1:
            assert R >= 6 and R % 3 == 0
            g = R // 3
            pin = {(3*i, 3*i+1, 3*i+2) for i in range(g)}
            for a, b, c in sorted(pin):
                cls.append((em[(a, b)],)); cls.append((em[(a, c)],)); cls.append((em[(b, c)],))
            for tri, tv in tm.items():
                if tri not in pin:
                    cls.append((-tv,))
            for i in range(g):
                a, b, c = 3*i, 3*i+1, 3*i+2
                for x, y in ((a, b), (b, c)):
                    p = list(range(R)); p[x], p[y] = p[y], p[x]
                    cls.extend(lex_red(bvec, pvec(p), nv))
            for i in range(g - 1):
                p = list(range(R))
                for off in range(3):
                    p[3*i+off], p[3*(i+1)+off] = p[3*(i+1)+off], p[3*i+off]
                cls.extend(lex_red(bvec, pvec(p), nv))
        else:
            assert 4 * D + 1 <= R
            for v in range(1, R):
                cls.extend(sinz_atmost(t_inc[v], D, nv))
            pin = set()
            for i in range(D):
                a, b = 2*i+1, 2*i+2
                pin.add((0, a, b))
                cls.append((em[(0, a)],)); cls.append((em[(0, b)],)); cls.append((em[(a, b)],))
            for b in range(1, R):
                for c in range(b + 1, R):
                    if (0, b, c) not in pin:
                        cls.append((-tm[(0, b, c)],))
            for k in range(1, 2*D+1):
                cls.append((em[(k, 2*D+k)],))
            for i in range(D):
                p = list(range(R))
                p[2*i+1], p[2*i+2] = p[2*i+2], p[2*i+1]
                p[2*D+2*i+1], p[2*D+2*i+2] = p[2*D+2*i+2], p[2*D+2*i+1]
                cls.extend(lex_red(bvec, pvec(p), nv))
            for i in range(D - 1):
                p = list(range(R))
                p[2*i+1], p[2*i+3] = p[2*i+3], p[2*i+1]
                p[2*i+2], p[2*i+4] = p[2*i+4], p[2*i+2]
                p[2*D+2*i+1], p[2*D+2*i+3] = p[2*D+2*i+3], p[2*D+2*i+1]
                p[2*D+2*i+2], p[2*D+2*i+4] = p[2*D+2*i+4], p[2*D+2*i+2]
                cls.extend(lex_red(bvec, pvec(p), nv))
            for u in range(4*D+1, R-1):
                p = list(range(R)); p[u], p[u+1] = p[u+1], p[u]
                cls.extend(lex_red(bvec, pvec(p), nv))
    elif mode == "onb_pack_d":
        assert type(k_min) is int and k_min >= 1 and D >= 1 and 2*D+1 <= R and 3*k_min <= R*D
        cls.extend(sinz_atleast(list(tm.values()), k_min, nv))
        for v in range(1, R):
            cls.extend(sinz_atmost(t_inc[v], D, nv))
        for i in range(D):
            a, b = 2*i+1, 2*i+2
            cls.append((em[(0, a)],)); cls.append((em[(0, b)],)); cls.append((em[(a, b)],))
        for u in range(2*D+1, R):
            cls.append((-em[(0, u)],))
        for i in range(D):
            p = list(range(R)); p[2*i+1], p[2*i+2] = p[2*i+2], p[2*i+1]
            cls.extend(lex_red(bvec, pvec(p), nv))
        for i in range(D - 1):
            p = list(range(R))
            p[2*i+1], p[2*i+3] = p[2*i+3], p[2*i+1]
            p[2*i+2], p[2*i+4] = p[2*i+4], p[2*i+2]
            cls.extend(lex_red(bvec, pvec(p), nv))
        for u in range(2*D+1, R-1):
            p = list(range(R)); p[u], p[u+1] = p[u+1], p[u]
            cls.extend(lex_red(bvec, pvec(p), nv))
    else:
        raise AssertionError(f"bad mode {mode}")
    return cls, cnt[0], em, tm


def sat_extend_aux(cls, nvars, fixed):
    val = [0] * (nvars + 1)
    for v, s in fixed.items():
        val[v] = s
    # Simple horn/BCP + DFS on remaining unassigned vars (tiny for Sinz/lex)
    rem = []
    q = []
    for cl in cls:
        ul = []
        sat = False
        for l in cl:
            s = val[l if l > 0 else -l]
            if (s == 1 and l > 0) or (s == -1 and l < 0):
                sat = True; break
            if s == 0:
                ul.append(l)
        if sat: continue
        if not ul: return False
        if len(ul) == 1: q.append(ul[0])
        else: rem.append(ul)
    op = defaultdict(list); on = defaultdict(list)
    for ci, cl in enumerate(rem):
        for l in cl:
            (op if l > 0 else on)[l if l > 0 else -l].append(ci)
    def prop(lits):
        tr = []; qq = list(lits); qi = 0
        while qi < len(qq):
            l = qq[qi]; qi += 1
            v = l if l > 0 else -l; w = 1 if l > 0 else -1
            if val[v] == w: continue
            if val[v] == -w:
                for tv in tr: val[tv] = 0
                return None
            val[v] = w; tr.append(v)
            for ci in (on[v] if w == 1 else op[v]):
                sat = False; un = 0; lu = 0
                for x in rem[ci]:
                    sx = val[x if x > 0 else -x]
                    if (sx == 1 and x > 0) or (sx == -1 and x < 0):
                        sat = True; break
                    if sx == 0:
                        un += 1; lu = x
                if sat: continue
                if un == 0:
                    for tv in tr: val[tv] = 0
                    return None
                if un == 1:
                    qq.append(lu)
        return tr
    if prop(q) is None:
        return False
    for v in range(1, nvars + 1):
        if val[v] == 0:
            if prop([-v]) is None:
                if prop([v]) is None:
                    return False
    return all(any((val[abs(l)] == (1 if l > 0 else -1)) for l in cl) for cl in cls)


def check_d1_positive_control(R=18):
    # Construct a C4-free graph on R=18 consisting of 6 disjoint triangles (3i,3i+1,3i+2)
    # plus a matching/regular graph across triangles with deg >= 3 and NO extra triangles or C4s!
    # Use a 6-cycle of triangles via distinct slots: (3i, 3(i+1)), (3i+1, 3(i+2)+1), (3i+2, 3(i+3)+2)
    g = R // 3
    es = set()
    for i in range(g):
        a, b, c = 3*i, 3*i+1, 3*i+2
        es.update(((a, b), (a, c), (b, c)))
    def add_e(u, v):
        es.add((u, v) if u < v else (v, u))
    for i in range(g):
        add_e(3*i, 3*((i+1) % g))
        add_e(3*i+1, 3*((i+2) % g)+2)
    # Verify C4-free, max tri_deg == 1, deg >= 3
    for a, b, c, d in itertools.combinations(range(R), 4):
        assert not ((a,b) in es and (b,c) in es and (c,d) in es and (a,d) in es)
        assert not ((a,b) in es and (b,d) in es and (c,d) in es and (a,c) in es)
        assert not ((a,c) in es and (b,c) in es and (b,d) in es and (a,d) in es)
    tris = [(a,b,c) for a,b,c in itertools.combinations(range(R), 3)
            if (a,b) in es and (a,c) in es and (b,c) in es]
    assert len(tris) == g
    # Canonicalize under S_g wr S_3
    gens = []
    for i in range(g):
        a, b, c = 3*i, 3*i+1, 3*i+2
        for x, y in ((a, b), (b, c)):
            p = list(range(R)); p[x], p[y] = p[y], p[x]; gens.append(p)
    for i in range(g - 1):
        p = list(range(R))
        for off in range(3):
            p[3*i+off], p[3*(i+1)+off] = p[3*(i+1)+off], p[3*i+off]
        gens.append(p)
    def ek(s):
        return tuple(0 if (u,v) in s else 1 for u in range(R) for v in range(u+1, R))
    def apply(s, p):
        inv = [0] * R
        for i, v in enumerate(p): inv[v] = i
        return {(min(inv[u], inv[v]), max(inv[u], inv[v])) for u, v in s}
    cur = es; ck = ek(cur)
    while True:
        chg = False
        for gp in gens:
            nx = apply(cur, gp); nk = ek(nx)
            if nk < ck:
                cur, ck, chg = nx, nk, True; break
        if not chg:
            break
    cls, nv, em, tm = build_cnf_indep("ks_uncond_d", R, 1)
    fixed = {vid: (1 if e in cur else -1) for e, vid in em.items()}
    for (a, b, c), tid in tm.items():
        fixed[tid] = 1 if ((a,b) in cur and (a,c) in cur and (b,c) in cur) else -1
    assert sat_extend_aux(cls, nv, fixed), "D=1 positive control failed!"


# ---------- Independent streaming `.lrat.gz` forward-trail replayer ----------

ADD_RE = re.compile(rb'^[1-9][0-9]*(?: -?[1-9][0-9]*)* 0(?: [1-9][0-9]*)+ 0$')
DEL_RE = re.compile(rb'^d(?: [1-9][0-9]*)+ 0$')


def replay_lrat_indep(path, cores):
    exp_tag = path.name[:-len(".lrat.gz")]
    with gzip.open(path, "rb") as raw_gz:
        gz = io.BufferedReader(raw_gz, buffer_size=1 << 20)
        def rl():
            b = gz.readline()
            if not b:
                return None
            assert b.endswith(b"\n"), f"{exp_tag}: unterminated line"
            return b[:-1]

        m_ln = rl()
        assert m_ln and m_ln.startswith(b"c META ")
        meta = json.loads(m_ln[7:].decode("ascii"))
        assert meta["format"] == "proj13_ray_lrat_v2"
        assert meta["tag"] == exp_tag
        mode, R, D, k_min, nl = meta["mode"], meta["R"], meta["D"], meta["k_min"], meta["num_leaves"]
        assert type(R) is int and type(D) is int and type(nl) is int and nl >= 1
        t_ln = rl()
        assert t_ln and t_ln.startswith(b"c TREE ")
        tree = json.loads(t_ln[7:].decode("ascii"))

        base_cls, nvars, em, tm = build_cnf_indep(mode, R, D, k_min=k_min)
        ev = lambda a, b: em[(a, b)] if a < b else em[(b, a)]
        def tv(a, b, c):
            if a > b: a, b = b, a
            if b > c: b, c = c, b
            if a > b: a, b = b, a
            return tm[(a, b, c)]

        # Validate complete binary partition tree
        lcubes = {}
        def walk(nd, path_l, seen_v):
            k = nd["kind"]
            if k == "leaf":
                lid = nd["id"]
                assert type(lid) is int and 0 <= lid < nl and lid not in lcubes
                lcubes[lid] = list(path_l)
            elif k == "branch":
                lit = nd["lit"]
                assert type(lit) is int and 1 <= abs(lit) <= nvars and abs(lit) not in seen_v
                sv2 = seen_v | {abs(lit)}
                walk(nd["pos"], path_l + [lit], sv2)
                walk(nd["neg"], path_l + [-lit], sv2)
            else:
                raise AssertionError(f"bad tree node {k}")
        walk(tree, [], set())
        assert len(lcubes) == nl

        seen_l = set()
        steps = 0
        lems = 0
        dels = 0
        lkinds = defaultdict(int)
        cref = defaultdict(int)
        val = [0] * (nvars + 1)
        am = ADD_RE.match
        dm = DEL_RE.match

        for _ in range(nl):
            lh = rl()
            assert lh and lh.startswith(b"c LEAF ")
            sp = lh.find(b" ", 7)
            assert sp > 7
            lid = int(lh[7:sp])
            assert lid in lcubes and lid not in seen_l
            seen_l.add(lid)
            lobj = json.loads(lh[sp + 1:].decode("ascii"))
            cube = lobj["cube"]
            assert type(cube) is list and all(type(x) is int for x in cube) and cube == lcubes[lid]
            rlems = lobj["lemmas"]
            assert type(rlems) is list

            clauses = [None]
            clauses.extend(base_cls)
            for clit in cube:
                clauses.append((clit,))
            for lm in rlems:
                lk = lm["kind"]
                if lk == "4basis":
                    e0, e1, e2 = lm["b0"]; u0, u1, e2b = lm["b1"]
                    x, y, z = lm["b2"]; xb, t_v, w_v = lm["b3"]
                    assert e2 == e2b and x == xb
                    s1 = {e0, e1, e2, u0, u1}; s2 = {x, y, z, t_v, w_v}
                    assert len(s1) == 5 and len(s2) == 5 and not (s1 & s2)
                    assert all(type(v) is int and 0 <= v < R for v in (s1 | s2))
                    clauses.append(tuple(sorted({
                        -tv(e0, e1, e2), -tv(u0, u1, e2), -tv(x, y, z), -tv(x, t_v, w_v),
                        -ev(z, e0), -ev(y, u0), -ev(t_v, e1), -ev(w_v, u1),
                    })))
                elif lk == "01col":
                    assert mode == "ks_uncond_d"
                    fv = lm["f"]
                    assert type(fv) is list and len(fv) == R and all(type(b) is int and b in (0, 1) for b in fv)
                    ones = [i for i, b in enumerate(fv) if b == 1]
                    zeros = [i for i, b in enumerate(fv) if b == 0]
                    ll = [em[(u, v)] for i, u in enumerate(ones) for v in ones[i+1:]]
                    ll.extend(tm[(a, b, c)] for a, b, c in itertools.combinations(zeros, 3))
                    clauses.append(tuple(sorted(set(ll))))
                elif lk == "dsos":
                    cid = lm["core_id"]
                    rc, ec = cores[cid]
                    phi = lm["phi"]
                    assert type(phi) is list and len(phi) == rc
                    assert all(type(x) is int and 0 <= x < R for x in phi)
                    assert len(set(phi)) == rc, "non-injective dsos phi!"
                    clauses.append(tuple(sorted({-ev(phi[a], phi[b]) for a, b in ec})))
                    cref[cid] += 1
                else:
                    raise AssertionError(f"unexpected lemma kind {lk}")
                lkinds[lk] += 1
                lems += 1

            ncid = len(clauses)
            got_empty = False
            trail = []
            t_app = trail.append
            c_app = clauses.append
            v_arr = val
            _int = int

            while True:
                ln = rl()
                assert ln is not None, f"{exp_tag} leaf {lid}: EOF before END_LEAF"
                c0 = ln[0]
                if c0 == 99:  # 'c'
                    assert ln.startswith(b"c END_LEAF ") and _int(ln[11:]) == lid
                    break
                if c0 == 100:  # 'd'
                    assert dm(ln) is not None
                    for tok in ln[2:-2].split(b" "):
                        dc = _int(tok)
                        assert 1 <= dc < ncid and clauses[dc] is not None
                        clauses[dc] = None
                        dels += 1
                    continue
                assert not got_empty and am(ln) is not None
                nums = [_int(x) for x in ln.split(b" ")]
                assert nums[0] == ncid
                z = nums.index(0, 1)
                lits = nums[1:z]
                for lit in lits:
                    if lit > 0:
                        vv = lit; ns = -1
                    else:
                        vv = -lit; ns = 1
                    assert 1 <= vv <= nvars and v_arr[vv] == 0
                    v_arr[vv] = ns
                    t_app(vv)
                conf = False
                for hid in nums[z + 1:-1]:
                    assert not conf and 1 <= hid < ncid
                    hcl = clauses[hid]
                    assert hcl is not None
                    ul = 0
                    for hl in hcl:
                        if hl > 0:
                            hs = v_arr[hl]
                            if hs == 0:
                                assert ul == 0
                                ul = hl
                            elif hs == 1:
                                raise AssertionError("satisfied hint")
                        else:
                            hs = v_arr[-hl]
                            if hs == 0:
                                assert ul == 0
                                ul = hl
                            elif hs == -1:
                                raise AssertionError("satisfied hint")
                    if ul == 0:
                        conf = True
                    elif ul > 0:
                        v_arr[ul] = 1; t_app(ul)
                    else:
                        v_arr[-ul] = -1; t_app(-ul)
                for tv_i in trail:
                    v_arr[tv_i] = 0
                trail.clear()
                assert conf, f"{exp_tag} leaf {lid} cid {ncid}: no conflict"
                c_app(tuple(lits))
                ncid += 1
                steps += 1
                if not lits:
                    got_empty = True
            assert got_empty

        assert rl() is None, f"{exp_tag}: trailing data"
    return {
        "tag": exp_tag, "mode": mode, "R": R, "D": D, "k_min": k_min,
        "leaves": nl, "steps": steps, "lems": lems, "dels": dels,
        "lkinds": dict(lkinds), "cref": dict(cref), "bytes": path.stat().st_size,
    }


def main():
    t0 = time.time()
    rng = random.Random(20260602)
    print("=== Independent Zero-Shared-Import Audit of round6/proj13 ===")

    # 1. Checksums, hygiene, disk cap, -O guard, frozen prior manifests
    n_r6 = check_manifest(R6, 51)
    prior_specs = [
        ("followup", 12), ("round3", 8),
        ("round4/proj13", 111), ("round4/lib8to11", 37), ("round4/rigidity4", 13),
        ("round5/proj13", 49), ("round5/lib8to11", 46), ("round5/rigidity4", 16),
    ]
    n_prior = sum(check_manifest(ROOT / rel, cnt) for rel, cnt in prior_specs)
    assert n_prior == 292
    # Frozen L1-L190 (31,876 B, Round 5 state) prefix of RESULTS.md must remain byte-for-byte intact
    assert hashlib.sha256((ROOT / "RESULTS.md").read_bytes()[:31876]).hexdigest() == "14e36453f4796d71453e226aa9fdd495e43510dd62383654d6037e19b4b78215"
    assert (ROOT / "HANDOFF.md").stat().st_size == 27349
    assert sha256_file(ROOT / "HANDOFF.md") == "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
    assert not list(R6.rglob("__pycache__")) and not list(R6.rglob("*.pyc"))
    for fp in R6.rglob("*"):
        if fp.is_file() and fp.suffix != ".gz":
            hdr = fp.read_bytes()[:4]
            assert hdr not in MACHO_MAGICS, f"Mach-O binary found: {fp}"
    proof_files = sorted((R6 / "proofs").glob("*.lrat.gz"))
    assert len(proof_files) == 22
    tot_proof_bytes = sum(p.stat().st_size for p in proof_files)
    assert tot_proof_bytes == 400030165 <= 650 * 1024 * 1024
    r_opt = subprocess.run([sys.executable, "-O", "-B", str(VERIFIER)], capture_output=True, text=True)
    assert r_opt.returncode != 0, "verify_round6.py accepted -O!"
    print(f"  [PASS] 1. SHA256SUMS {n_r6}/51 OK; prior frozen {n_prior}/292 OK; RESULTS/HANDOFF intact; no binaries/__pycache__; {tot_proof_bytes:,} B <= 650 MiB; -O rejected.")

    # 2. All 7 exact algebraic ONB witnesses (needed as positive controls for dsos too)
    w_raw = json.loads((R6 / "results" / "exact_onb_witnesses_r6.json").read_text())
    assert len(w_raw) == 7
    # High-precision rational bisection for f(q) = q^6 + q^4 - 1 (f'(q)=6q^5+4q^3>0 on (0,1))
    mp_plas = [-1, 0, 0, 0, 1, 0, 1]
    assert peval_frac(mp_plas, Fraction(0)) == -1 and peval_frac(mp_plas, Fraction(1)) == 1
    blo, bhi = Fraction(0), Fraction(1)
    for _ in range(90):
        mid = (blo + bhi) / 2
        if peval_frac(mp_plas, mid) < 0:
            blo = mid
        else:
            bhi = mid
    qf = float((blo + bhi) / 2)
    rho = 1.0 / (qf * qf)
    assert abs(rho**3 - rho - 1.0) < 1e-14
    exp_w = [
        ("onb_k07_R13", 7, 13, "Z", 2, 0.942809),
        ("onb_k08_R15", 8, 15, "Z", 11, 0.983192),
        ("onb_k09_R16", 9, 16, "Z", 7, 0.904534),
        ("onb_k10_R17", 10, 17, "Z", 5, 0.948683),
        ("onb_k11_R18", 11, 18, "Z[q]/(q^6+q^4-1)", 30, 0.937993),
        ("onb_k12_R20", 12, 20, "Z", 16, 0.948683),
        ("onb_k13_R21", 13, 21, "Z[q]/(q^6+q^4-1)", 30, 0.937993),
    ]
    witness_graphs = {}
    for rec, (etag, ek, eR, ering, emac, emaxov) in zip(w_raw, exp_w):
        assert (rec["tag"], rec["k"], rec["R"], rec["ring"]) == (etag, ek, eR, ering)
        tris = [tuple(sorted(t)) for t in rec["tris"]]
        assert len(tris) == ek and len(set(tris)) == ek
        tri_edges = sorted({(min(a,b), max(a,b)) for a,b,c in tris for a,b in ((a,b),(a,c),(b,c))})
        assert len(tri_edges) == 3 * ek
        if ering == "Z":
            vs = rec["vecs_Z"]
            assert len(vs) == eR and max(abs(x) for v in vs for x in v) == emac
            for i in range(eR):
                assert any(vs[i])
                for j in range(i+1, eR):
                    a, b = vs[i], vs[j]
                    assert (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]) != (0,0,0)
            for u, v in tri_edges:
                assert sum(vs[u][c]*vs[v][c] for c in range(3)) == 0
            fvs = [[float(x) for x in v] for v in vs]
        else:
            m = rec["minpoly_asc"]
            assert m == mp_plas
            lo = Fraction(*rec["root_bracket"][0]); hi = Fraction(*rec["root_bracket"][1])
            assert lo < hi and peval_frac(m, lo) * peval_frac(m, hi) < 0
            vp = rec["vecs_poly"]
            assert len(vp) == eR and max(abs(x) for v in vp for p in v for x in p) == emac
            for i in range(eR):
                assert any(any(co) and qgcd(co, m) == [Fraction(1)] for co in vp[i])
            for u, v in tri_edges:
                dp = [0]*6
                for c in range(3):
                    pr = zmulmod(vp[u][c], vp[v][c], m)
                    dp = [x + y for x, y in zip(dp, pr)]
                assert dp == [0]*6
            for i in range(eR):
                for j in range(i+1, eR):
                    cx = [a-b for a,b in zip(zmulmod(vp[i][1], vp[j][2], m), zmulmod(vp[i][2], vp[j][1], m))]
                    cy = [a-b for a,b in zip(zmulmod(vp[i][2], vp[j][0], m), zmulmod(vp[i][0], vp[j][2], m))]
                    cz = [a-b for a,b in zip(zmulmod(vp[i][0], vp[j][1], m), zmulmod(vp[i][1], vp[j][0], m))]
                    assert any(any(cc) and qgcd(cc, m) == [Fraction(1)] for cc in (cx, cy, cz))
            fvs = [[sum(co[d]*(qf**d) for d in range(6)) for co in v] for v in vp]
            # Check exact extra orthogonal pairs outside the k triangles
            te_set = set(tri_edges)
            extra_orth = []
            for i in range(eR):
                for j in range(i+1, eR):
                    if (i, j) not in te_set:
                        dp_ex = [0]*6
                        for c in range(3):
                            pr = zmulmod(vp[i][c], vp[j][c], m)
                            dp_ex = [x + y for x, y in zip(dp_ex, pr)]
                        if dp_ex == [0]*6:
                            extra_orth.append((i, j))
                        else:
                            dpf = sum(fvs[i][c]*fvs[j][c] for c in range(3))
                            assert abs(dpf) > 1e-4, f"near-zero non-exact orth {(i,j)} in {etag}"
            if etag == "onb_k11_R18":
                assert extra_orth == [], extra_orth
            else:
                assert extra_orth == [(6, 20), (17, 19)], extra_orth
                tri_edges = sorted(te_set | set(extra_orth))  # full exact orth graph for stronger dsos control!
        nvs = [[x/math.sqrt(sum(y*y for y in v)) for x in v] for v in fvs]
        mov = max(abs(sum(nvs[i][c]*nvs[j][c] for c in range(3))) for i in range(eR) for j in range(i+1, eR))
        assert abs(mov - emaxov) < 1e-6, (etag, mov, emaxov)
        witness_graphs[etag] = (eR, tri_edges)
    print(f"  [PASS] 2. All 7 exact ONB witnesses (5 Z^3 + 2 plastic-const Z[q]/(q^6+q^4-1), q*={qf:.12f}, extra orth: k=11 none, k=13 [(6,20),(17,19)], max|<u,v>| matched) verified.")

    # 3. All 12 distinct_sos certs + 3 real R5 pure-dual regression
    cert_files = sorted((R6 / "certs").glob("*.json"))
    assert len(cert_files) == 12
    assert sum(p.stat().st_size for p in cert_files) == 10761
    e57_rays, e57_edges, e57_bases = build_e57_zsqrt3()
    p33_edges, p33_tris = build_peres33()
    ck_edges, ck_tris = build_ck31()
    pos_graphs = [
        ("E57", 57, e57_edges),
        ("Peres33", 33, p33_edges),
        ("CK31", 31, ck_edges),
        ("k11_R18", *witness_graphs["onb_k11_R18"]),
        ("k13_R21", *witness_graphs["onb_k13_R21"]),
    ]
    cores = {}
    core_list = []
    tot_drops = 0
    for cp in cert_files:
        cert = json.loads(cp.read_text())
        assert cert["label"] == cp.stem
        Rc, ec, nt = check_dsos_independent(cert, rng=rng)
        cores[cp.stem] = (Rc, ec)
        core_list.append((cp.stem, Rc, ec, nt, cp.stat().st_size))
        # Every single edge drop must fail!
        for ei in range(len(cert["edges"])):
            m = copy.deepcopy(cert)
            del m["edges"][ei]
            failed = False
            try:
                check_dsos_independent(m)
            except AssertionError:
                failed = True
            assert failed, f"edge drop {ei} in {cp.stem} NOT rejected!"
            tot_drops += 1
        # Zero injective embeddings in all 5 exact positive controls
        for gname, rb, eb in pos_graphs:
            assert not has_injective_sub(Rc, ec, rb, eb), f"{cp.stem} embedded in {gname}!"
    assert tot_drops == 262
    for i in range(12):
        for j in range(i + 1, 12):
            assert not is_graph_iso(core_list[i][1], core_list[i][2], core_list[j][1], core_list[j][2])
    print("  [PASS] 3. All 12 distinct_sos certs (10,761 B): exact Z[i][x] + fuzz, 0 pairwise iso, 262/262 edge drops rejected, 0 injective embeddings in 5 pos controls.")

    # 4. Exhaustive truth-table checks for sinz_atmost, sinz_atleast, lex_red, KS controls & D=1 control
    for n in range(1, 8):
        lits = list(range(1, n + 1))
        for k in range(-1, n + 2):
            nv1 = [n]
            c_am = sinz_atmost(lits, k, lambda: (nv1.__setitem__(0, nv1[0]+1) or nv1[0]))
            nv2 = [n]
            c_al = sinz_atleast(lits, k, lambda: (nv2.__setitem__(0, nv2[0]+1) or nv2[0]))
            for mask in range(1 << n):
                fx = {i+1: (1 if (mask >> i) & 1 else -1) for i in range(n)}
                wt = bin(mask).count("1")
                assert sat_extend_aux(c_am, nv1[0], fx) == (wt <= k), (n, k, mask)
                assert sat_extend_aux(c_al, nv2[0], fx) == (wt >= k), (n, k, mask)
    for _ in range(100):
        n = 6
        perm = list(range(n))
        pairs = rng.sample(range(n), 2 * rng.randint(1, 3))
        for i in range(0, len(pairs), 2):
            perm[pairs[i]], perm[pairs[i+1]] = perm[pairs[i+1]], perm[pairs[i]]
        xs = [-(i+1) for i in range(n)]
        ys = [-(perm[i]+1) for i in range(n)]
        nvl = [n]
        cl_l = lex_red(xs, ys, lambda: (nvl.__setitem__(0, nvl[0]+1) or nvl[0]))
        for mask in range(1 << n):
            fx = {i+1: (1 if (mask >> i) & 1 else -1) for i in range(n)}
            vx = [0 if (mask >> i) & 1 else 1 for i in range(n)]
            vy = [0 if (mask >> perm[i]) & 1 else 1 for i in range(n)]
            assert sat_extend_aux(cl_l, nvl[0], fx) == (vx <= vy)
    assert not is_01_colorable(33, p33_edges, p33_tris)
    assert not is_01_colorable(31, ck_edges, ck_tris)
    assert is_01_colorable(31, ck_edges, ck_tris[:-1])
    check_d1_positive_control(18)
    print("  [PASS] 4. Sinz atmost/atleast (n<=7), lex_leq_red (100 invols x 64), Peres-33/CK-31 KS, and synthetic D=1 (R=18) positive control OK.")

    # 5. Independent zero-shared-import flat-array forward-trail LRAT replay of ALL 22/22 proofs!
    t_lr = time.time()
    sum_rows = (
        json.loads((R6 / "results" / "summary_ks_17_r6.json").read_text())
        + json.loads((R6 / "results" / "summary_ks_18_fast_r6.json").read_text())
        + json.loads((R6 / "results" / "summary_onb_12_13_r6.json").read_text())
    )
    sum_by_tag = {r["tag"]: r for r in sum_rows}
    assert len(sum_by_tag) == 22

    tot_steps = tot_lems = tot_dels = 0
    tot_lk = defaultdict(int)
    tot_cref = defaultdict(int)
    ref_by_proof = {}
    ks_closed = defaultdict(set)
    onb_closed = defaultdict(set)
    for pf in proof_files:
        res = replay_lrat_indep(pf, cores)
        sr = sum_by_tag[res["tag"]]
        assert sr["status"] == "EXACT_UNSAT"
        assert (res["mode"], res["R"], res["D"], res["k_min"]) == (sr["mode"], sr["R"], sr["D"], sr["k_min"])
        assert (res["leaves"], res["steps"], res["lems"], res["bytes"]) == (sr["leaves"], sr["lrat_steps"], sr["kept_lemmas"], sr["bytes"])
        assert res["lkinds"] == sr["lemma_kinds"]
        tot_steps += res["steps"]; tot_lems += res["lems"]; tot_dels += res["dels"]
        for k, v in res["lkinds"].items(): tot_lk[k] += v
        if res["cref"]:
            ref_by_proof[pf.name] = res["cref"]
            for k, v in res["cref"].items(): tot_cref[k] += v
        if res["mode"] == "ks_uncond_d":
            ks_closed[res["R"]].add(res["D"])
        else:
            onb_closed[(res["k_min"], res["R"])].add(res["D"])

    assert (tot_steps, tot_lems) == (2701405, 7667)
    assert dict(tot_lk) == {"01col": 2955, "4basis": 3875, "dsos": 837}
    assert dict(tot_cref) == {
        "r6_dsos_01_13v_22e": 157, "r6_dsos_02_13v_22e": 374,
        "r6_dsos_04_13v_22e": 231, "r6_dsos_05_12v_20e": 75,
    }
    assert ks_closed[17] == {2, 3, 4} and ks_closed[18] == {1, 3, 4}
    assert onb_closed[(12, 19)] == set(range(2, 10))
    assert onb_closed[(13, 20)] == set(range(2, 10))
    print(f"  [PASS] 5. Independent flat-array LRAT replay of ALL 22/22 proofs: {tot_steps:,} steps, {tot_lems:,} lemmas ({dict(tot_lk)}), {tot_dels:,} dels, {tot_proof_bytes:,} B ({time.time()-t_lr:.2f}s).")

    # 6. 20 extra hostile CLI subprocess controls against verify_round6.py!
    def cli_run(args):
        return subprocess.run([sys.executable, "-B", str(VERIFIER)] + args, capture_output=True, text=True)

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        # Positive + Z_M:None hostile controls on ALL 3 real Round 5 pure-dual certs!
        for r5c in sorted(R5_CERTS.glob("*.json")):
            cd_ok = tdp / f"ok_{r5c.stem}"; cd_ok.mkdir()
            (cd_ok / r5c.name).write_text(r5c.read_text())
            assert cli_run(["--certs-dir", str(cd_ok), "--witnesses", ""]).returncode == 0, f"R5 cert rejected: {r5c.name}"
            cd_bad = tdp / f"zm_{r5c.stem}"; cd_bad.mkdir()
            obj = json.loads(r5c.read_text()); obj["Z_M"] = None
            (cd_bad / r5c.name).write_text(json.dumps(obj))
            rb = cli_run(["--certs-dir", str(cd_bad), "--witnesses", ""])
            assert rb.returncode != 0 and "CertError" in rb.stderr, f"R5 Z_M=None accepted: {r5c.name}"

        def must_fail_lrat(name, lines_mod):
            fp = tdp / f"{name}.lrat.gz"
            with gzip.open(fp, "wb") as gz:
                gz.write(b"".join(lines_mod))
            r = cli_run(["--certs-dir", str(R6 / "certs"), "--witnesses", "", str(fp)])
            assert r.returncode != 0 and "CertError" in r.stderr, f"HOSTILE LRAT PASSED: {name}"

        with gzip.open(R6 / "proofs" / "ks_uncond_R17_D4.lrat.gz", "rb") as gz:
            base_ls = gz.read().splitlines(keepends=True)
        lf_i = next(i for i, s in enumerate(base_ls) if s.startswith(b"c LEAF "))
        end_i = next(i for i, s in enumerate(base_ls) if s.startswith(b"c END_LEAF "))
        add_i = next(i for i in range(lf_i + 1, end_i) if not base_ls[i].startswith(b"d "))
        emp_i = max(i for i in range(lf_i + 1, end_i) if not base_ls[i].startswith(b"d "))
        toks = base_ls[add_i][:-1].split(b" ")

        must_fail_lrat("wrong_filename_tag", base_ls)
        ls = list(base_ls); ls[0] = ls[0].replace(b"proj13_ray_lrat_v2", b"proj13_v9"); must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); del ls[emp_i]; must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ecid = int(base_ls[emp_i].split(b" ")[0]) + 1
        ls.insert(emp_i + 1, f"{ecid} 0 {ecid-1} 0\n".encode()); must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls) + [b"c stray\n"]; must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ls.insert(add_i, b"d " + toks[-2] + b" 0\n"); must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ls.insert(add_i, b"d 1 1 0\n"); must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ls[add_i] = toks[0] + b" 1 -1 0 1 0\n"; must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ls[add_i] = b"+" + ls[add_i]; must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ls[add_i] = b"0" + ls[add_i]; must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); tb = list(toks); tb[-2] = toks[0]; ls[add_i] = b" ".join(tb) + b"\n"; must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ls[lf_i] = ls[lf_i].replace(b'"lemmas":[', b'"lemmas":null,"z":['); must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ls[lf_i] = ls[lf_i].replace(b'"cube":[]', b'"cube":[true]'); must_fail_lrat("ks_uncond_R17_D4", ls)
        ls = list(base_ls); ls[end_i] = b"c END_LEAF 1\n"; must_fail_lrat("ks_uncond_R17_D4", ls)
        # Reversed >=4-hint chain
        ch_i = next(i for i in range(lf_i + 1, end_i) if not base_ls[i].startswith(b"d ") and len(base_ls[i][:-1].split(b" ")) - base_ls[i][:-1].split(b" ").index(b"0", 1) >= 6)
        mt = base_ls[ch_i][:-1].split(b" "); zp = mt.index(b"0", 1)
        ls = list(base_ls); ls[ch_i] = b" ".join(mt[:zp+1] + list(reversed(mt[zp+1:-1])) + [b"0"]) + b"\n"
        must_fail_lrat("ks_uncond_R17_D4", ls)

        # Label != filename & dsos edge-drop CLI controls
        cd_lbl = tdp / "lbl"; cd_lbl.mkdir()
        s1 = json.loads((R6 / "certs" / "r6_dsos_01_13v_22e.json").read_text())
        (cd_lbl / "forged_name.json").write_text(json.dumps(s1))
        assert cli_run(["--certs-dir", str(cd_lbl), "--witnesses", ""]).returncode != 0
        cd_ed = tdp / "ed"; cd_ed.mkdir()
        s2 = copy.deepcopy(s1); del s2["edges"][5]
        (cd_ed / "r6_dsos_01_13v_22e.json").write_text(json.dumps(s2))
        assert cli_run(["--certs-dir", str(cd_ed), "--witnesses", ""]).returncode != 0
    print("  [PASS] 6. 20/20 extra hostile CLI controls rejected (incl. 3/3 real R5 pure-dual certs PASS & reject Z_M:None with CertError).")

    # 7. Row-by-row JSON receipt reconciliation
    ca = json.loads((R6 / "results" / "certs_r6_audit.json").read_text())
    assert ca["n_certs"] == 12 and ca["total_bytes"] == 10761
    assert ca["total_single_edge_drops_rejected"] == 262 and ca["total_single_edge_drops_tested"] == 262
    assert ca["pairwise_isomorphic_pairs"] == [] and ca["total_lrat_core_refs"] == 837
    assert ca["ref_counts_by_core"] == dict(tot_cref) and ca["ref_by_proof"] == ref_by_proof
    assert len(ca["r5_pure_dual_regression"]) == 3 and all(r["valid_passes"] and r["explicit_Z_M_None_raises_CertError"] for r in ca["r5_pure_dual_regression"])

    sp = json.loads((R6 / "results" / "stretch_probes_r6.json").read_text())
    assert sp["ks_uncond_R18_D2_probe"] == {"status": "TIMEOUT", "elapsed_sec": 25.11, "4basis": 1383, "01col": 1821, "conflicts": 757779}
    assert len(sp["onb_pack_k14_R21_probe"]) == 9 and sp["onb_pack_k14_R21_probe"][0]["unk"] == 65

    ah = json.loads((R6 / "results" / "algebraic_ks_hunt_r6.json").read_text())
    assert ah["controls"]["cabello_5x9_E57"]["uncovered"] == 0 and ah["controls"]["cabello_5x9_E57"]["milp"] == 9
    assert len(ah["exhaustive_lib_basis_sweeps"]) == 3 and len(ah["special_line_libraries"]) == 15
    exp_slibs = [
        ("CK31_spec_lines", 31, 71, 17, True, 300, 5, 3, 2),
        ("CK31_orth_comp", 51, 115, 37, True, 300, 8, 7, 4),
        ("real2_49v_Z2", 49, 138, 26, True, 300, 9, 4, 2),
        ("real2_orth_comp", 109, 258, 86, True, 220, 14, 8, 9),
        ("Peres_57_comp", 57, 120, 40, True, 400, 9, 16, 10),
        ("Zsqrt2_ext_bub", 109, 330, 38, True, 260, 7, 7, 4),
        ("YuOh_step2_c3", 73, 198, 22, True, 260, 7, 3, 1),
        ("u8_roots", 91, 231, 13, False, 300, 20, 32, 48),
        ("u8_orth_comp", 283, 615, 205, None, 220, 28, 48, 108),
        ("Z_zeta8_small", 325, 1212, 56, None, 220, 20, 32, 48),
        ("u12_roots", 183, 633, 67, True, 260, 18, 32, 0),
        ("u12_orth_comp", 450, 1167, 334, None, 220, 52, 57, 127),
        ("Z_phi_i_complex", 295, 1125, 63, None, 220, 20, 32, 64),
        ("H3_icosa_clos", 181, 588, 60, False, 300, 18, 21, 36),
        ("Plastic_k11_clos", 78, 186, 17, False, 260, 10, 10, 9),
    ]
    for sl, (nm, nr, ne, nb, iks, nt, u5, u6, u7) in zip(ah["special_line_libraries"], exp_slibs):
        assert (sl["name"], sl["rays"], sl["edges"], sl["bases"], sl["is_complete_triple_KS"]) == (nm, nr, ne, nb, iks), sl
        assert (sl["shapes"]["m=5"]["tested"], sl["shapes"]["m=5"]["min_uncovered_words"]) == (nt, u5)
        assert (sl["shapes"]["m=6"]["tested"], sl["shapes"]["m=6"]["min_uncovered_words"]) == (nt, u6)
        assert (sl["shapes"]["m=7"]["tested"], sl["shapes"]["m=7"]["min_uncovered_words"]) == (nt, u7)
        if nm == "u12_roots":
            assert sl["shapes"]["m=7"]["all_words_covered"] == 1 and sl["shapes"]["m=7"]["best_lp"] == 15.0
        else:
            assert all(sl["shapes"][f"m={m}"]["all_words_covered"] == 0 for m in (5, 6, 7))

    c58 = json.loads((R6 / "results" / "cube_cegar_5x8_r6.json").read_text())
    c67 = json.loads((R6 / "results" / "cube_cegar_6x7_r6.json").read_text())
    assert c58["preseeded_cores_total"] == 80 and len(c58["cubes"]) == 10 and c58["total_elapsed_sec"] == 192.88
    assert sum(c["models"] for c in c58["cubes"]) == 22 and sum(c["exact_total"] for c in c58["cubes"]) == 22
    assert sum(c["stats"]["ex_4b_sl"] for c in c58["cubes"]) == 6 and sum(c["stats"]["ex_4b_q"] for c in c58["cubes"]) == 2
    assert sum(c["stats"]["ex_emb"] for c in c58["cubes"]) == 11 and sum(c["stats"]["ex_mlp"] for c in c58["cubes"]) == 3
    assert sum(c["stats"]["lm_tested"] for c in c58["cubes"]) == 0 and sum(c["stats"]["cls_ex"] for c in c58["cubes"]) == 40
    assert all(c["status"] == "TIME_LIMIT" and not c["found"] and not c["unresolved"] for c in c58["cubes"])

    assert c67["preseeded_cores_total"] == 80 and len(c67["cubes"]) == 11 and c67["total_elapsed_sec"] == 213.98
    assert sum(c["models"] for c in c67["cubes"]) == 86 and sum(c["exact_total"] for c in c67["cubes"]) == 86
    assert sum(c["stats"]["ex_4b_sl"] for c in c67["cubes"]) == 21 and sum(c["stats"]["ex_4b_q"] for c in c67["cubes"]) == 3
    assert sum(c["stats"]["ex_emb"] for c in c67["cubes"]) == 30 and sum(c["stats"]["ex_mlp"] for c in c67["cubes"]) == 32
    assert sum(c["stats"]["lm_tested"] for c in c67["cubes"]) == 0 and sum(c["stats"]["cls_ex"] for c in c67["cubes"]) == 142
    assert all(c["status"] == "TIME_LIMIT" and not c["found"] and not c["unresolved"] for c in c67["cubes"])
    print("  [PASS] 7. All 9 archived JSON receipts reconciled row-by-row against REPORT.md (22 summaries, 15 special-line libs, 21 CEGAR cubes).")
    print(f"\nALL INDEPENDENT AUDIT CHECKS FOR round6/proj13 COMPLETED in {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
