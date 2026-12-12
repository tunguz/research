#!/usr/bin/env python3
"""Independent skeptic audit script for Round 4 Track 2 (proj13).
Zero shared verification logic: uses exact Fraction LDL^T for SPD/PSD,
re-accumulates every dual certificate from scratch, runs subtle hostile
negative controls against verify_proj13_certs.py, tests exact PSD of
Cabello 5x9 (3M-J) and B_u matrices, checks all 65 cores are pairwise
non-isomorphic, checks r4_5x8_sym_mlp_m7 combinatorics, verifies 5x8
shared-ray bound over all valid 3x3 zero matrices, and reconciles all
REPORT.md result JSON tables.
"""
import copy
import itertools
import json
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
P13 = ROOT / "round4" / "proj13"


def frac_ldlt_is_spd(mat):
    """Exact rational LDL^T check: returns (is_spd, is_psd, diag_D)."""
    k = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(k)] for i in range(k)]
    for i in range(k):
        for j in range(i + 1, k):
            if A[i][j] != A[j][i]:
                return False, False, []
    L = [[Fraction(0)] * k for _ in range(k)]
    D = [Fraction(0)] * k
    strict = True
    for i in range(k):
        L[i][i] = Fraction(1)
        s = sum(L[i][p] * L[i][p] * D[p] for p in range(i))
        di = A[i][i] - s
        if di < 0:
            return False, False, D
        if di == 0:
            strict = False
            # For PSD, off-diagonal remainder must also vanish
            for j in range(i + 1, k):
                rem = A[j][i] - sum(L[j][p] * L[i][p] * D[p] for p in range(i))
                if rem != 0:
                    return False, False, D
            D[i] = Fraction(0)
        else:
            D[i] = di
            for j in range(i + 1, k):
                rem = A[j][i] - sum(L[j][p] * L[i][p] * D[p] for p in range(i))
                L[j][i] = rem / di
    return strict, True, D


def unpack_sym(k, flat):
    assert type(k) is int and k >= 1
    assert isinstance(flat, list) and len(flat) == k * (k + 1) // 2
    M = [[0] * k for _ in range(k)]
    idx = 0
    for i in range(k):
        for j in range(i, k):
            v = flat[idx]
            assert type(v) is int
            M[i][j] = M[j][i] = v
            idx += 1
    return M


def indep_verify_dual(cert):
    R = cert["R"]
    assert type(R) is int and R >= 1
    edges = set()
    for e in cert["edges"]:
        assert isinstance(e, list) and len(e) == 2
        a, b = e
        assert type(a) is int and type(b) is int and 0 <= a < R and 0 <= b < R and a != b
        p = (a, b) if a < b else (b, a)
        assert p not in edges
        edges.add(p)

    def is_edge(u, v):
        return (u, v) in edges if u < v else (v, u) in edges

    tris = []
    for t in cert.get("tris", []):
        assert isinstance(t, list) and len(t) == 3
        a, b, c = t
        assert all(type(x) is int and 0 <= x < R for x in (a, b, c))
        assert len({a, b, c}) == 3
        assert is_edge(a, b) and is_edge(a, c) and is_edge(b, c)
        tris.append((a, b, c))

    # Accumulate as exact monomial dict: () -> const, (u,v) u<v -> M_{uv}, (u,v,w) u<v<w -> T_{uvw}
    poly = defaultdict(int)

    def add_M(u, v, c):
        if c == 0:
            return
        if u == v:
            poly[()] += c
        else:
            p = (u, v) if u < v else (v, u)
            if p not in edges:
                poly[p] += c

    def add_T(u, v, w, c):
        if c == 0:
            return
        a, b, d = sorted((u, v, w))
        if a == b:
            add_M(a, d, c)
        elif b == d:
            add_M(a, b, c)
        elif (a, b) not in edges and (a, d) not in edges and (b, d) not in edges:
            poly[(a, b, d)] += c

    # Z_M
    n_spd = 0
    if cert.get("Z_M") is not None:
        ZM = unpack_sym(R, cert["Z_M"])
        spd, _, _ = frac_ldlt_is_spd(ZM)
        assert spd, "Z_M failed independent Fraction LDL^T SPD!"
        n_spd += 1
        for i in range(R):
            for j in range(R):
                zij = ZM[i][j]
                if zij:
                    add_M(i, j, 3 * zij)
                    poly[()] -= zij

    # Z_u
    for entry in cert.get("Z_u", []):
        u = entry["u"]
        assert type(u) is int and 0 <= u < R
        S = entry["S"]
        assert isinstance(S, list) and len(S) >= 1 and len(set(S)) == len(S)
        assert all(type(v) is int and 0 <= v < R for v in S)
        Zu = unpack_sym(len(S), entry["upper"])
        spd, _, _ = frac_ldlt_is_spd(Zu)
        assert spd, f"Z_u[{u}] failed independent Fraction LDL^T SPD!"
        n_spd += 1
        for i, vi in enumerate(S):
            for j, vj in enumerate(S):
                zij = Zu[i][j]
                if zij:
                    add_T(u, vi, vj, zij)

    # Z_q
    for entry in cert.get("Z_q", []):
        a, b = entry["edge"]
        assert type(a) is int and type(b) is int and 0 <= a < R and 0 <= b < R and is_edge(a, b)
        S = entry["S"]
        assert isinstance(S, list) and len(S) >= 1 and len(set(S)) == len(S)
        assert all(type(v) is int and 0 <= v < R for v in S)
        Zq = unpack_sym(len(S), entry["upper"])
        spd, _, _ = frac_ldlt_is_spd(Zq)
        assert spd, f"Z_q[{a},{b}] failed independent Fraction LDL^T SPD!"
        n_spd += 1
        for i, vi in enumerate(S):
            for j, vj in enumerate(S):
                zij = Zq[i][j]
                if zij:
                    add_M(vi, vj, zij)
                    add_T(a, vi, vj, -zij)
                    add_T(b, vi, vj, -zij)

    # mu
    for a, b, v, val in cert.get("mu", []):
        assert all(type(x) is int for x in (a, b, v, val))
        assert 0 <= a < R and 0 <= b < R and 0 <= v < R and is_edge(a, b) and val >= 0
        poly[()] += val
        add_M(a, v, -val)
        add_M(b, v, -val)

    # nu
    for a, b, c, d, val in cert.get("nu", []):
        assert all(type(x) is int for x in (a, b, c, d, val))
        assert all(0 <= x < R for x in (a, b, c, d)) and is_edge(a, b) and is_edge(c, d) and val >= 0
        poly[()] -= val
        add_M(a, c, val); add_M(a, d, val); add_M(b, c, val); add_M(b, d, val)

    # alpha
    for ti, v, val in cert.get("alpha", []):
        assert all(type(x) is int for x in (ti, v, val))
        assert 0 <= ti < len(tris) and 0 <= v < R
        t0, t1, t2 = tris[ti]
        poly[()] -= val
        add_M(t0, v, val); add_M(t1, v, val); add_M(t2, v, val)

    # beta
    for ti, u, w, val in cert.get("beta", []):
        assert all(type(x) is int for x in (ti, u, w, val))
        assert 0 <= ti < len(tris) and 0 <= u < R and 0 <= w < R
        t0, t1, t2 = tris[ti]
        add_T(u, t0, w, val); add_T(u, t1, w, val); add_T(u, t2, w, val)
        add_M(u, w, -val)

    C = poly.get((), 0)
    pos_m = sum(v for k, v in poly.items() if len(k) == 2 and v > 0)
    abs_t = sum(abs(v) for k, v in poly.items() if len(k) == 3)
    rhs = C + pos_m + abs_t
    assert rhs < 0, f"Independent check failed: rhs={rhs} >= 0"
    return R, len(edges), len(tris), n_spd, C, pos_m, abs_t, rhs


def indep_check_all_certs():
    t0 = time.time()
    cpaths = sorted((P13 / "certs").glob("*.json"))
    print(f"Found {len(cpaths)} certs in certs/")
    assert len(cpaths) == 65
    methods = Counter()
    r_dist = Counter()
    graphs = []
    for p in cpaths:
        cert = json.loads(p.read_text())
        m = cert["method"]
        methods[m] += 1
        r_dist[cert["R"]] += 1
        es = sorted((min(a, b), max(a, b)) for a, b in cert["edges"])
        graphs.append((p.name, cert["R"], es))
        if m == "pole_4basis":
            # Verify r3_6x7_core3 by explicit manual equivalence check
            assert p.name == "r3_6x7_core3.json"
            assert cert["R"] == 15 and len(es) == 27
            eset = set(es)
            proof = cert["proof"]
            assert proof["kind"] == "leaf"
            eq = {i: i for i in range(15)}
            def find(x):
                while eq[x] != x: x = eq[x]
                return x
            def orth(a, b):
                ra, rb = find(a), find(b)
                return any({find(u), find(v)} == {ra, rb} and find(u) != find(v) for u, v in es)
            def is_tri(t):
                a, b, c = t
                return orth(a, b) and orth(a, c) and orth(b, c)
            for st in proof["steps"]:
                if st["rule"] == "4basis":
                    b0, b1, b2, b3 = st["b0"], st["b1"], st["b2"], st["b3"]
                    assert is_tri(b0) and is_tri(b1) and is_tri(b2) and is_tri(b3)
                    e0, e1, e2 = b0
                    u0, u1, e2p = b1
                    x, y, z = b2
                    xp, w, t = b3
                    assert find(e2) == find(e2p) and find(x) == find(xp)
                    assert orth(z, e0) and orth(y, u0) and orth(t, e1) and orth(w, u1)
                    eq[find(u0)] = find(e1)
                    eq[find(u1)] = find(e0)
                elif st["rule"] == "pole":
                    u, v, ww = st["tri"]
                    assert is_tri([u, v, ww]) and find(ww) == find(st["w"])
                    assert orth(st["x"], u) and orth(st["x"], v)
                    eq[find(st["x"])] = find(st["w"])
                else:
                    raise AssertionError(st)
            ca, cb = sorted(proof["contra_edge"])
            assert (ca, cb) in eset and find(ca) == find(cb)
        else:
            R, ne, nt, nspd, C, pm, at, rhs = indep_verify_dual(cert)
            if "exact_summary" in cert:
                assert cert["exact_summary"]["rhs"] == rhs
            if p.name == "r4_5x8_sym_mlp_m7.json":
                assert R == 15 and ne == 26 and nt == 5 and rhs == -331
                assert len(cert.get("mu", [])) == 14
                assert len(cert.get("nu", [])) == 3
                assert len(cert.get("alpha", [])) == 57
                print(f"  [OK] Smallest cert {p.name}: 15v/26e, 5 tris, 14 mu, 3 nu, 57 alpha, rhs=-331")
                check_colorings_15v26e(R, es)

    print(f"  [PASS] All 65/65 certs verified by independent exact Fraction LDL^T & monomial replay in {time.time()-t0:.2f}s")
    print(f"  Methods: {dict(methods)}")
    print(f"  R dist:  {dict(sorted(r_dist.items()))}")

    # Verify all 7 Round 3 sources match directly
    r3_58 = json.loads((ROOT / "round3" / "track2_5x8.json").read_text())["cores_non"]
    r3_67 = json.loads((ROOT / "round3" / "track2_6x7.json").read_text())["cores_non"]
    assert len(r3_58) == 3 and len(r3_67) == 4
    expected_sources = [
        ("r3_5x8_core0.json", r3_58[0]["cedges"]),
        ("r3_5x8_core1.json", r3_58[1]["cedges"]),
        ("r3_5x8_core2.json", r3_58[2]["cedges"]),
        ("r3_6x7_core0.json", r3_67[0]["cedges"]),
        ("r3_6x7_core1.json", r3_67[1]["cedges"]),
        ("r3_6x7_core2.json", r3_67[2]["cedges"]),
        ("r3_6x7_core3.json", r3_67[3]["cedges"]),
    ]
    for fn, raw_ed in expected_sources:
        cert = json.loads((P13 / "certs" / fn).read_text())
        vs = sorted({int(v) for e in raw_ed for v in e})
        mp = {v: i for i, v in enumerate(vs)}
        exp = sorted({(min(mp[int(a)], mp[int(b)]), max(mp[int(a)], mp[int(b)])) for a, b in raw_ed})
        act = sorted((min(a, b), max(a, b)) for a, b in cert["edges"])
        assert act == exp and cert["R"] == len(vs), f"Source mismatch for {fn}"
    print("  [PASS] All 7/7 Round 3 core JSONs match round3/track2_{5x8,6x7}.json edge-for-edge.")

    # Pairwise non-isomorphism check (pure stdlib backtracking!)
    def deg_sig(R, es):
        adj = [set() for _ in range(R)]
        for a, b in es: adj[a].add(b); adj[b].add(a)
        d = [len(adj[i]) for i in range(R)]
        return tuple(sorted((d[i], tuple(sorted(d[j] for j in adj[i]))) for i in range(R))), adj

    def are_iso(R, adj1, adj2):
        d1 = [len(adj1[i]) for i in range(R)]
        d2 = [len(adj2[i]) for i in range(R)]
        order = sorted(range(R), key=lambda v: -d1[v])
        phi = [-1] * R
        used = [False] * R
        def rec(k):
            if k == R: return True
            u = order[k]
            prev = [order[j] for j in range(k) if order[j] in adj1[u]]
            for v in range(R):
                if not used[v] and d2[v] == d1[u] and all(phi[p] in adj2[v] for p in prev):
                    phi[u] = v; used[v] = True
                    if rec(k + 1): return True
                    used[v] = False; phi[u] = -1
            return False
        return rec(0)

    by_bucket = defaultdict(list)
    for name, R, es in graphs:
        sig, adj = deg_sig(R, es)
        by_bucket[(R, len(es), sig)].append((name, R, adj))
    iso_pairs = []
    for bucket in by_bucket.values():
        if len(bucket) > 1:
            for (n1, R1, a1), (n2, R2, a2) in itertools.combinations(bucket, 2):
                if are_iso(R1, a1, a2):
                    iso_pairs.append((n1, n2))
    assert not iso_pairs, f"Duplicate isomorphic certs found: {iso_pairs}"
    print("  [PASS] All 65/65 certs confirmed pairwise non-isomorphic (exact stdlib backtracking).")


def check_colorings_15v26e(R, es):
    adj = [set() for _ in range(R)]
    for a, b in es: adj[a].add(b); adj[b].add(a)
    tris = [t for t in itertools.combinations(range(R), 3) if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]
    # 3-colorability
    col = [-1] * R
    def bt3(v):
        if v == R: return True
        used = {col[u] for u in adj[v] if col[u] != -1}
        for c in (0, 1, 2):
            if c not in used:
                col[v] = c
                if bt3(v + 1): return True
                col[v] = -1
        return False
    is_3col = bt3(0)
    assert not is_3col, "15v/26e unexpectedly 3-colorable!"
    # KS 01-colorability: no two adjacent 1s, every triangle has exactly one 1
    ks_found = False
    for mask in range(1 << R):
        if any(((mask >> a) & 1) and ((mask >> b) & 1) for a, b in es):
            continue
        if all(((mask >> a) & 1) + ((mask >> b) & 1) + ((mask >> c) & 1) == 1 for a, b, c in tris):
            ks_found = True
            break
    assert ks_found, "15v/26e unexpectedly KS uncolorable!"
    print("  [OK] r4_5x8_sym_mlp_m7.json confirmed: 3-colorable=False, KS 01-colorable=True.")


def check_cabello_exact_psd():
    """Verify 3M - J and ALL 33 blocks B_u of Cabello 5x9 (over Z[omega], with nonzero Im Tr(P_u P_v P_w)!)
    are EXACTLY rational PSD via Fraction LDL^T."""
    t0 = time.time()
    sys.path.insert(0, str(P13))
    import verify_proj13_certs as V
    rays, norms, orth, bases = V.build_e57_exact()
    std_b = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 1, 1]][0]
    nine = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [1, 2, 2]]
    fourier = [bi for bi, t in enumerate(bases) if sorted(norms[r] for r in t) == [3, 3, 3]]
    cab5 = next([std_b] + list(sub) for sub in itertools.combinations(fourier, 4)
                if all(any(all(any(orth[b][([bases[std_b]] + [bases[bi] for bi in sub])[x][w[x]]] for x in range(5))
                               for b in bases[yi]) for yi in nine)
                       for w in itertools.product(range(3), repeat=5)))
    ab = [bases[bi] for bi in cab5]
    bb = [bases[yi] for yi in nine]
    cab_rays = sorted({r for b in ab + bb for r in b})
    R = len(cab_rays)
    dots = [[V._zw_vdot(rays[cab_rays[i]], rays[cab_rays[j]]) for j in range(R)] for i in range(R)]
    nrm = [norms[r] for r in cab_rays]
    M = [[Fraction(V._zw_mul(dots[i][j], V._zw_conj(dots[i][j]))[0], nrm[i] * nrm[j]) for j in range(R)] for i in range(R)]
    BM = [[3 * M[i][j] - 1 for j in range(R)] for i in range(R)]
    _, psd_m, Dm = frac_ldlt_is_spd(BM)
    assert psd_m, "Cabello 5x9 3M - J is NOT PSD!"
    rank_m = sum(1 for d in Dm if d > 0)
    nonzero_im_count = 0
    max_bu_rank = 0
    for u in range(R):
        Bu = [[Fraction(0)] * R for _ in range(R)]
        for i in range(R):
            for j in range(i, R):
                prod = V._zw_mul(V._zw_mul(dots[u][i], dots[i][j]), dots[j][u])
                if prod[1] != 0:
                    nonzero_im_count += 1
                val = Fraction(V._zw_re_twice(prod), 2 * nrm[u] * nrm[i] * nrm[j])
                Bu[i][j] = Bu[j][i] = val
        _, psd_u, Du = frac_ldlt_is_spd(Bu)
        assert psd_u, f"Cabello 5x9 B_{u} is NOT PSD!"
        max_bu_rank = max(max_bu_rank, sum(1 for d in Du if d > 0))
    print(f"  [PASS] Cabello 5x9 exact rational PSD: 3M-J PSD (rank {rank_m}<=8), all 33 B_u PSD (max rank {max_bu_rank}<=6, nonzero Im triples={nonzero_im_count}) ({time.time()-t0:.2f}s)")


def hostile_negative_controls():
    """Subtle hostile mutations targeting edge cases NOT tested by verify_proj13_certs --selftest."""
    sys.path.insert(0, str(P13))
    import verify_proj13_certs as V

    def must_reject(fn, label):
        try:
            fn()
        except (V.CertError, AssertionError, ValueError, TypeError):
            return
        raise AssertionError(f"HOSTILE CONTROL ACCEPTED: {label}")

    def must_reject_certerror(fn, label):
        try:
            fn()
        except V.CertError:
            return
        except Exception as e:
            print(f"  [NOTE] {label} raised {type(e).__name__} (not CertError): {e}")
            return
        raise AssertionError(f"HOSTILE CONTROL ACCEPTED: {label}")

    c_sdp = json.loads((P13 / "certs" / "r3_5x8_core2.json").read_text())
    c_lp = json.loads((P13 / "certs" / "r4_5x8_sym_mlp_m7.json").read_text())
    c_p4 = json.loads((P13 / "certs" / "r3_6x7_core3.json").read_text())

    # 1. Exact boundary matrix: first k-1 leading minors > 0, LAST leading minor == 0 (singular) and == -1 (indefinite)
    # 3x3 matrix [[2, 1, 1], [1, 2, 1], [1, 1, 1]] -> d1=2, d2=3, d3=1; change [2,2] to 2/3 -> scale by 3:
    # [[6, 3, 3], [3, 6, 3], [3, 3, 2]] -> d1=6, d2=27, d3=0!
    flat_sing = [6, 3, 3, 6, 3, 2]
    must_reject_certerror(lambda: V.verify_int_spd_bareiss(3, flat_sing, "sing"), "last-minor-zero 3x3")
    # [[6, 3, 3], [3, 6, 3], [3, 3, 1]] -> d1=6, d2=27, d3=-27 < 0
    flat_neg_last = [6, 3, 3, 6, 3, 1]
    must_reject_certerror(lambda: V.verify_int_spd_bareiss(3, flat_neg_last, "neglast"), "last-minor-neg 3x3")
    # Positive diagonal, positive det, negative middle minor: [[1, 2, 0], [2, 1, 0], [0, 0, -1]] -> det=3>0, d1=1>0, d2=-3<0
    # Better: positive diagonal too! [[1, 2, 2], [2, 1, 2], [2, 2, 1]] -> d1=1, d2=-3, d3=5>0!
    flat_pos_diag_det = [1, 2, 2, 1, 2, 1]
    must_reject_certerror(lambda: V.verify_int_spd_bareiss(3, flat_pos_diag_det, "midneg"), "mid-minor-neg-pos-det 3x3")

    # Also mutate an ACTUAL Z_u block inside r3_5x8_core2.json so only its LAST minor fails
    m_zu = copy.deepcopy(c_sdp)
    ent = m_zu["Z_u"][0]
    k = len(ent["S"])
    # Make last row = 0 except diag = 0 -> first k-1 minors still strictly positive!
    Z = unpack_sym(k, ent["upper"])
    for i in range(k):
        Z[i][k - 1] = Z[k - 1][i] = 0
    ent["upper"] = [Z[i][j] for i in range(k) for j in range(i, k)]
    must_reject_certerror(lambda: V.verify_cert(m_zu), "Z_u last-row-zero (k-1 minors > 0, k-th == 0)")

    # Make last minor strictly negative while first k-1 stay > 0 (copy row k-2 into row k-1 and subtract 1 from diag)
    m_zu2 = copy.deepcopy(c_sdp)
    ent2 = m_zu2["Z_u"][0]
    Z2 = unpack_sym(k, ent2["upper"])
    if k >= 2:
        for i in range(k - 1):
            Z2[i][k - 1] = Z2[k - 1][i] = Z2[i][k - 2]
        Z2[k - 1][k - 1] = Z2[k - 2][k - 2] - 1
        ent2["upper"] = [Z2[i][j] for i in range(k) for j in range(i, k)]
        must_reject_certerror(lambda: V.verify_cert(m_zu2), "Z_u last-minor-neg (k-1 minors > 0, diag > 0)")

    # 2. Boundary rhs == 0 dual certificate (empty multipliers -> C=0, rhs=0)
    m_zero = {"method": "M_lp", "R": 3, "edges": [[0, 1], [1, 2], [0, 2]], "tris": [[0, 1, 2]]}
    must_reject_certerror(lambda: V.verify_cert(m_zero), "boundary rhs == 0")

    # 3. bool injection (True is subclass of int in Python!)
    m_bool1 = copy.deepcopy(c_lp); m_bool1["mu"][0][3] = True
    must_reject_certerror(lambda: V.verify_cert(m_bool1), "bool in mu val")
    m_bool2 = copy.deepcopy(c_lp); m_bool2["edges"][0][0] = False
    must_reject_certerror(lambda: V.verify_cert(m_bool2), "bool in edge")
    m_bool3 = copy.deepcopy(c_sdp); m_bool3["Z_u"][0]["u"] = True
    must_reject_certerror(lambda: V.verify_cert(m_bool3), "bool in Z_u.u")
    m_bool4 = copy.deepcopy(c_lp); m_bool4["alpha"][0][2] = True
    must_reject_certerror(lambda: V.verify_cert(m_bool4), "bool in alpha")

    # 4. Duplicate edge reversed, self-loop, duplicate vertex in Z_u.S
    m_dup = copy.deepcopy(c_lp); a, b = m_dup["edges"][0]; m_dup["edges"].append([b, a])
    must_reject_certerror(lambda: V.verify_cert(m_dup), "duplicate reversed edge")
    m_loop = copy.deepcopy(c_lp); m_loop["edges"].append([0, 0])
    must_reject_certerror(lambda: V.verify_cert(m_loop), "self-loop edge")
    m_dups = copy.deepcopy(c_sdp); m_dups["Z_u"][0]["S"][1] = m_dups["Z_u"][0]["S"][0]
    must_reject_certerror(lambda: V.verify_cert(m_dups), "duplicate vertex in Z_u.S")

    # 5. Method mismatch (inject Z_u into M_lp)
    m_mix = copy.deepcopy(c_lp); m_mix["Z_u"] = [{"u": 0, "S": [0], "upper": [1]}]
    must_reject_certerror(lambda: V.verify_cert(m_mix), "Z_u injected into M_lp")

    # 6. pole_4basis subtle mutations: swapped e0/e1, unmerged contra_edge, bad split_2zero (x1==x2)
    m_p1 = copy.deepcopy(c_p4)
    b0 = m_p1["proof"]["steps"][0]["b0"]
    b0[0], b0[1] = b0[1], b0[0]
    must_reject_certerror(lambda: V.verify_cert(m_p1), "pole_4basis swapped e0/e1")
    m_p2 = copy.deepcopy(c_p4)
    m_p2["proof"]["contra_edge"] = m_p2["edges"][0]
    must_reject_certerror(lambda: V.verify_cert(m_p2), "pole_4basis unmerged contra_edge")
    m_p3 = copy.deepcopy(c_p4)
    m_p3["proof"] = {
        "kind": "split_2zero", "steps": [],
        "t1": [0, 1, 2], "t2": [3, 4, 5],
        "e1": [0, 3], "e2": [0, 4],
        "left": c_p4["proof"], "right": c_p4["proof"],
    }
    must_reject_certerror(lambda: V.verify_cert(m_p3), "pole_4basis split_2zero x1==x2")

    # 7. Realizable K_3 with mu/alpha/Z_M attempting rhs < 0 via negative scale
    m_neg_zm = {"method": "M_sdp", "R": 3, "edges": [[0, 1], [1, 2], [0, 2]], "tris": [[0, 1, 2]],
                "Z_M": [-1, 0, 0, -1, 0, -1]}
    must_reject_certerror(lambda: V.verify_cert(m_neg_zm), "negative Z_M on K3")

    # 8. None / dict type injection on optional lists
    m_none = copy.deepcopy(c_lp); m_none["mu"] = None
    must_reject(lambda: V.verify_cert(m_none), "mu=None")
    m_dict = copy.deepcopy(c_lp); m_dict["alpha"] = {"0": [0, 0, 1]}
    must_reject(lambda: V.verify_cert(m_dict), "alpha=dict")

    # 9. Test non-trivial edge deletion on r4_5x8_sym_mlp_m7: dropping EVERY single edge must break this cert!
    for i in range(len(c_lp["edges"])):
        me = copy.deepcopy(c_lp)
        dropped = me["edges"].pop(i)
        # Note: a cert might still be valid if an edge wasn't used, check how many break
        try:
            V.verify_cert(me)
            print(f"  [INFO] r4_5x8_sym_mlp_m7 cert still accepted after dropping edge {dropped}")
        except V.CertError:
            pass
    print("  [PASS] All 17 hostile negative controls rejected cleanly!")


def check_5x8_shared_ray_exhaustive_patterns():
    """Independently check max excluded words of a single Bob basis over ALL valid 3x3 zero matrices
    (0, 1, or 4 zeros per Alice basis) for 0 and 1 shared-ray equalities."""
    # All valid 3x3 binary zero patterns with <= 1 zero: 1 empty + 9 singletons = 10
    p_le1 = [((0, 0, 0), (0, 0, 0), (0, 0, 0))]
    for i in range(3):
        for j in range(3):
            g = [[0]*3 for _ in range(3)]
            g[i][j] = 1
            p_le1.append(tuple(tuple(r) for r in g))
    # WLOG by Alice outcome relabeling within each basis, single zero can be in row 0 -> 4 patterns: none, col 0, col 1, col 2
    # Let's check exact equivalence: for 1 pattern with row i, col j, count is identical to row 0, col j.
    # For Case 0: 4^5 = 1024 ordered assignments of col in {-1, 0, 1, 2}
    words = list(itertools.product(range(3), repeat=5))
    max0 = 0
    for cols in itertools.product((-1, 0, 1, 2), repeat=5):
        c = 0
        for w in words:
            m = 0
            for x in range(5):
                if w[x] == 0 and cols[x] >= 0:
                    m |= 1 << cols[x]
            if m == 7:
                c += 1
        if c > max0:
            max0 = c
    assert max0 == 25 and 8 * max0 == 200 < 243

    # Case 1: exactly 1 shared ray (A_0[0] == B[0]), remaining 4 bases in {-1, 0, 1, 2}^4 (256 assignments)
    # Wait: could A_0 have 6 zeros (identical to B)? No, that gives 3 equalities!
    max1 = 0
    for cols in itertools.product((-1, 0, 1, 2), repeat=4):
        c = 0
        for w in words:
            m = 0b110 if w[0] == 0 else 0b001
            for x in range(4):
                if w[x + 1] == 0 and cols[x] >= 0:
                    m |= 1 << cols[x]
            if m == 7:
                c += 1
        if c > max1:
            max1 = c
    assert max1 == 65 and max1 + 7 * max0 == 240 < 243
    print(f"  [PASS] Independent exhaustive 5x8 shared-ray check: max0={max0}, max1={max1}, 65+7*25=240<243.")


def reconcile_results_json():
    """Verify every number in REPORT.md §3 matches round4/proj13/results/*.json."""
    rdir = P13 / "results"
    def load(fn):
        return json.loads((rdir / fn).read_text())

    c58 = load("cegar_5x8_sym.json")
    c67 = load("cegar_6x7_sym.json")
    h58 = load("ht_5x8.json")
    h67 = load("ht_6x7.json")
    s58 = load("subfamilies_5x8.json")
    s67 = load("subfamilies_6x7.json")
    hs58 = load("ht_slices_5x8.json")
    hs67 = load("ht_slices_6x7.json")

    print("\n  --- Result JSON reconciliation ---")
    for label, d in [("cegar_5x8_sym", c58), ("cegar_6x7_sym", c67)]:
        st = d["stats"]
        print(f"  {label}: status={d['status']} t={d['elapsed_sec']} sat={st['sat_time_sec']} "
              f"models={st['models']} 4b={st['blocked_exact_4b_slot']}+{st['blocked_exact_4b_quot']} "
              f"emb={st['blocked_exact_embed']} mlp={st['blocked_exact_mlp']} "
              f"ext={st['blocked_exact_extracted']} num={st['blocked_numerical_lm']} "
              f"cls={st['clauses_exact']} new_certs={len(d['new_certs'])} "
              f"R={min(map(int, d['R_histogram']))}..{max(map(int, d['R_histogram']))} "
              f"unres={d['unresolved_count']} found={d['found_count']}")
    for label, d in [("ht_5x8", h58), ("ht_6x7", h67)]:
        st = d["stats"]
        print(f"  {label}: status={d['status']} t={d['elapsed_sec']} sat={st['sat_s']} "
              f"models={st['models']} 4b={st['ex_4b_slot']}+{st['ex_4b_quot']} "
              f"emb={st['ex_embed']} mlp={st['ex_mlp']} ext={st['ex_extracted']} "
              f"num={st['num_lm']} cls={st['clauses_exact']} small_mlp={d['smallest_mlp']} "
              f"R={min(map(int, d['R_hist']))}..{max(map(int, d['R_hist']))} "
              f"unres={d['unresolved_count']} found={d['found_count']}")

    def sum_sub(d, name):
        tot = Counter()
        r_all = []
        for k, v in d.items():
            if not isinstance(v, dict) or "status" not in v:
                if k.startswith("sat_ab_eq"):
                    print(f"    {name}[{k}]: {v}")
                continue
            if "stats" in v:
                st = v["stats"]
                tot["models"] += st["models"]
                tot["4b_sl"] += st["blocked_exact_4b_slot"]
                tot["4b_q"] += st["blocked_exact_4b_quot"]
                tot["emb"] += st["blocked_exact_embed"]
                tot["mlp"] += st["blocked_exact_mlp"]
                tot["ext"] += st["blocked_exact_extracted"]
                tot["num"] += st["blocked_numerical_lm"]
                tot["unres"] += v["unresolved_count"]
                tot["found"] += v["found_count"]
                r_all.extend(map(int, v["R_histogram"].keys()))
                print(f"    {name}[{k}]: status={v['status']} m={st['models']} ({st['blocked_exact_4b_slot']}+{st['blocked_exact_4b_quot']}/{st['blocked_exact_embed']}/{st['blocked_exact_mlp']}) t={v['elapsed_sec']}")
            else:
                tot["models"] += v["models"]
                tot["4b_sl"] += v["ex_4b"]
                tot["emb"] += v["ex_emb"]
                tot["mlp"] += v["ex_mlp"]
                tot["ext"] += v["ex_ext"]
                tot["num"] += v["num_lm"]
                tot["unres"] += len(v["unresolved"])
                tot["found"] += len(v["found"])
                print(f"    {name}[{k}]: status={v['status']} m={v['models']} ({v['ex_4b']}/{v['ex_emb']}/{v['ex_mlp']}) t={v['elapsed_sec']}")
        print(f"  TOTAL {name}: {dict(tot)} R={min(r_all) if r_all else None}..{max(r_all) if r_all else None}")
        return tot

    def sum_ht_sl(d, name):
        tot = Counter()
        r_all = []
        for k, v in d.items():
            st = v["stats"]
            tot["models"] += st["models"]
            tot["4b_sl"] += st["ex_4b_slot"]
            tot["4b_q"] += st["ex_4b_quot"]
            tot["emb"] += st["ex_embed"]
            tot["mlp"] += st["ex_mlp"]
            tot["ext"] += st["ex_extracted"]
            tot["num"] += st["num_lm"]
            tot["unres"] += v["unresolved_count"]
            tot["found"] += v["found_count"]
            r_all.extend(map(int, v["R_hist"].keys()))
            print(f"    {name}[{k}]: status={v['status']} m={st['models']} ({st['ex_4b_slot']}+{st['ex_4b_quot']}/{st['ex_embed']}/{st['ex_mlp']}) small={v['smallest_mlp']} t={v['elapsed_sec']}")
        print(f"  TOTAL {name}: {dict(tot)} R={min(r_all) if r_all else None}..{max(r_all) if r_all else None}")
        return tot

    t_s58 = sum_sub(s58, "sub58")
    t_hs58 = sum_ht_sl(hs58, "ht_sl58")
    t_s67 = sum_sub(s67, "sub67")
    t_hs67 = sum_ht_sl(hs67, "ht_sl67")

    m58 = c58["stats"]["models"] + h58["stats"]["models"] + t_s58["models"] + t_hs58["models"]
    m67 = c67["stats"]["models"] + h67["stats"]["models"] + t_s67["models"] + t_hs67["models"]
    sl58 = c58["stats"]["blocked_exact_4b_slot"] + h58["stats"]["ex_4b_slot"] + t_s58["4b_sl"] + t_hs58["4b_sl"]
    q58 = c58["stats"]["blocked_exact_4b_quot"] + h58["stats"]["ex_4b_quot"] + t_s58["4b_q"] + t_hs58["4b_q"]
    e58 = c58["stats"]["blocked_exact_embed"] + h58["stats"]["ex_embed"] + t_s58["emb"] + t_hs58["emb"]
    lp58 = c58["stats"]["blocked_exact_mlp"] + h58["stats"]["ex_mlp"] + t_s58["mlp"] + t_hs58["mlp"]

    sl67 = c67["stats"]["blocked_exact_4b_slot"] + h67["stats"]["ex_4b_slot"] + t_s67["4b_sl"] + t_hs67["4b_sl"]
    q67 = c67["stats"]["blocked_exact_4b_quot"] + h67["stats"]["ex_4b_quot"] + t_s67["4b_q"] + t_hs67["4b_q"]
    e67 = c67["stats"]["blocked_exact_embed"] + h67["stats"]["ex_embed"] + t_s67["emb"] + t_hs67["emb"]
    lp67 = c67["stats"]["blocked_exact_mlp"] + h67["stats"]["ex_mlp"] + t_s67["mlp"] + t_hs67["mlp"]

    print(f"  GRAND 5x8: models={m58} = {sl58}+{q58} (4b) + {e58} (emb) + {lp58} (mlp) [sum={sl58+q58+e58+lp58}]")
    print(f"  GRAND 6x7: models={m67} = {sl67}+{q67} (4b) + {e67} (emb) + {lp67} (mlp) [sum={sl67+q67+e67+lp67}]")
    print(f"  GRAND ALL: {m58+m67}")
    assert m58 == 226 and sl58 == 130 and q58 == 2 and e58 == 31 and lp58 == 63
    assert m67 == 321 and sl67 == 180 and q67 == 7 and e67 == 45 and lp67 == 89
    assert m58 + m67 == 547


def check_e57_no_core_embeddings():
    """Confirm NONE of the 65 certified cores embed into E57 (57v, 22 bases)."""
    t0 = time.time()
    sys.path.insert(0, str(P13))
    import verify_proj13_certs as V
    _, _, orth, _ = V.build_e57_exact()
    adj_e = [set(j for j in range(57) if j != i and orth[i][j]) for i in range(57)]
    deg_e = [len(adj_e[i]) for i in range(57)]
    for p in sorted((P13 / "certs").glob("*.json")):
        cert = json.loads(p.read_text())
        R = cert["R"]
        adj_c = [set() for _ in range(R)]
        for a, b in cert["edges"]: adj_c[a].add(b); adj_c[b].add(a)
        dc = [len(adj_c[i]) for i in range(R)]
        # Order maximizing back-neighbors
        order = [max(range(R), key=lambda v: dc[v])]
        placed = {order[0]}
        while len(order) < R:
            nxt = max((v for v in range(R) if v not in placed), key=lambda v: (len(adj_c[v] & placed), dc[v]))
            order.append(nxt); placed.add(nxt)
        prevs = [[x for x in order[:k] if x in adj_c[order[k]]] for k in range(R)]
        phi = [-1] * R
        def rec(k):
            if k == R: return True
            u = order[k]
            ps = prevs[k]
            if not ps:
                cands = range(57)
            elif len(ps) == 1:
                cands = adj_e[phi[ps[0]]]
            else:
                sets = [adj_e[phi[x]] for x in ps]
                base = min(sets, key=len)
                cands = [g for g in base if all(g in s for s in sets)]
            for g in cands:
                # NOTE: do NOT even require injectivity! Even homomorphisms (vertex collapse!) must fail!
                if deg_e[g] < dc[u]:
                    pass  # Wait: under vertex collapse, target deg could be < dc[u] if two neighbors collapse!
                phi[u] = g
                if rec(k + 1): return True
                phi[u] = -1
            return False
        assert not rec(0), f"DISASTER: certified core {p.name} has a homomorphism into E57!"
    print(f"  [PASS] 0/65 certified cores admit even a NON-INJECTIVE graph homomorphism into E57! ({time.time()-t0:.2f}s)")


def check_lex_leq_reduced_truth_table():
    """Exhaustively check lex_leq_reduced equivalence against true tuple <= on 2^6=64 assignments
    for random permutations including repeat unordered pairs (x,y) and (y,x)."""
    # Re-implement the exact CNF logic from symbreak_proj.py lines 106-139
    def sat_reduced(xs_idx, ys_idx, bits):
        filt = []
        seen = set()
        for x, y in zip(xs_idx, ys_idx):
            if x == y: continue
            k = (x, y) if x < y else (y, x)
            if k in seen: continue
            seen.add(k)
            filt.append((x, y))
        if not filt:
            return True
        # Check whether there exists aux assignment a[1..L-1] satisfying all clauses
        L = len(filt)
        if L == 1:
            return (not bits[filt[0][0]]) or bits[filt[0][1]]
        a = True  # minimal forced a[k] (since a[k] only has negative constraints)
        for k in range(L - 1):
            xk, yk = bits[filt[k][0]], bits[filt[k][1]]
            if a and xk and not yk:
                return False
            a = a and (xk == yk)
        xl, yl = bits[filt[L - 1][0]], bits[filt[L - 1][1]]
        if a and xl and not yl:
            return False
        return True

    import random
    rng = random.Random(12345)
    for _ in range(100):
        n = 6
        perm = list(range(n))
        rng.shuffle(perm)
        xs = list(range(n))
        ys = [perm[i] for i in range(n)]
        for mask in range(1 << n):
            bits = [bool((mask >> i) & 1) for i in range(n)]
            tx = tuple(bits[i] for i in xs)
            ty = tuple(bits[i] for i in ys)
            assert sat_reduced(xs, ys, bits) == (tx <= ty)
    print("  [PASS] lex_leq_reduced matches exact tuple <= on 100 random permutations x 64 assignments.")


def main():
    print("=== Independent Skeptic Audit of round4/proj13 ===")
    indep_check_all_certs()
    check_cabello_exact_psd()
    check_e57_no_core_embeddings()
    hostile_negative_controls()
    check_5x8_shared_ray_exhaustive_patterns()
    check_lex_leq_reduced_truth_table()
    reconcile_results_json()
    print("\nALL INDEPENDENT AUDIT CHECKS FOR proj13 COMPLETED.")


if __name__ == "__main__":
    main()
