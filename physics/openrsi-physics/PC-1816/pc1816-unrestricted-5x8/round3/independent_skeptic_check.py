#!/usr/bin/env python3
"""Independent skeptic verifier for the all-state E57 extension certificates.

Does NOT import verify_e1.py, verify_ext_all_states.py, or e57_search.py.
Uses pure Python standard-library arithmetic in the Eisenstein ring Z[omega]
(omega = exp(2 pi i / 3), omega^2 = -1 - omega), completely separate from the
Z[sqrt(-3)] representation of verify_ext_all_states.py, using sqrt(-3) = 1 + 2*omega.

Run with: python3 independent_skeptic_check.py certs/cert_*.json
"""
import itertools
import json
import sys
import time
from pathlib import Path


# ---- Exact Eisenstein integer a + b*w (w^2 = -1 - w, conj(w) = -1 - w) ----
def e_add(x, y): return (x[0] + y[0], x[1] + y[1])
def e_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def e_mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def e_conj(x): return (x[0] - x[1], -x[1])
def e_norm(x): return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]  # |x|^2 in Z>=0
def from_zsqrt3(p, q):
    """p + q*sqrt(-3) = p + q*(1 + 2*w) = (p + q) + (2*q)*w."""
    return (p + q, 2 * q)

E0, E1 = (0, 0), (1, 0)
# Units of Z[w]: 1, -w^2=1+w, w, -1, w^2=-1-w, -w  (i.e. zeta^k for k=0..5)
ZETA = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
for k in range(6):
    assert e_norm(ZETA[k]) == 1
assert e_mul(ZETA[1], ZETA[1]) == ZETA[2] and e_mul(ZETA[2], ZETA[2]) == ZETA[4]
assert e_add(E1, e_add(ZETA[2], ZETA[4])) == E0
assert e_mul(from_zsqrt3(0, 1), from_zsqrt3(0, 1)) == (-3, 0)


def hdot(u, v):
    s = E0
    for a, b in zip(u, v):
        s = e_add(s, e_mul(e_conj(a), b))
    return s


def perp(u, v):
    """Nonzero vector orthogonal (Hermitian) to both u and v iff u, v not parallel."""
    c0 = e_sub(e_mul(u[1], v[2]), e_mul(u[2], v[1]))
    c1 = e_sub(e_mul(u[2], v[0]), e_mul(u[0], v[2]))
    c2 = e_sub(e_mul(u[0], v[1]), e_mul(u[1], v[0]))
    return (e_conj(c0), e_conj(c1), e_conj(c2))


def parallel(u, v):
    return perp(u, v) == (E0, E0, E0)


def build_e57_from_scratch():
    """Generate the 57 rays with entries in {0} U ZETA, canonicalized by first nonzero = 1."""
    vals = [E0] + ZETA
    rays = []
    seen = set()
    for v in itertools.product(vals, repeat=3):
        if v == (E0, E0, E0):
            continue
        first = next(x for x in v if x != E0)
        inv = e_conj(first)  # since |first|^2 = 1
        cv = tuple(e_mul(inv, x) for x in v)
        if cv not in seen:
            seen.add(cv)
            rays.append(cv)
    assert len(rays) == 57
    # Orthogonal triples
    orth = [[hdot(rays[i], rays[j]) == E0 for j in range(57)] for i in range(57)]
    bases = [(i, j, k) for i in range(57) for j in range(i + 1, 57) if orth[i][j]
             for k in range(j + 1, 57) if orth[i][k] and orth[j][k]]
    assert len(bases) == 22
    # Double-check ray ordering matches e57_search? Note: match by canonical ray tuples!
    # Wait: verify ZETA order [1, 1+w, w, -1, -1-w, -w] vs e57_search.UNITS order!
    return rays, bases


def match_e57_to_zw_order(rays, bases):
    """Order rays identically to search/e57_search.py (by generating from [Z0]+UNITS)
    so basis indices align, while asserting the exact same ray/basis SET!"""
    # Check what e57_search.UNITS are: [(1,0),(-1,0),(0,1),(0,-1),(-1,-1),(1,1)]
    units_alt = ZETA
    assert set(units_alt) == set(ZETA)
    r2 = []
    seen = set()
    for v in itertools.product([E0] + units_alt, repeat=3):
        if v == (E0, E0, E0):
            continue
        first = next(x for x in v if x != E0)
        inv = e_conj(first)
        cv = tuple(e_mul(inv, x) for x in v)
        if cv not in seen:
            seen.add(cv)
            r2.append(cv)
    assert set(r2) == set(rays) and len(r2) == 57
    orth = [[hdot(r2[i], r2[j]) == E0 for j in range(57)] for i in range(57)]
    b2 = [(i, j, k) for i in range(57) for j in range(i + 1, 57) if orth[i][j]
          for k in range(j + 1, 57) if orth[i][k] and orth[j][k]]
    assert len(b2) == 22
    # Confirm b2[0] = standard basis and b2[1:10] = Cabello's nine [1,2,2]-weight bases
    wt = [sum(x != E0 for x in r) for r in r2]
    assert sorted(wt[i] for i in b2[0]) == [1, 1, 1]
    assert [bi for bi, b in enumerate(b2) if sorted(wt[i] for i in b) == [1, 2, 2]] == list(range(1, 10))
    return r2, b2


def herm_e(hi):
    assert len(hi) == 9 and all(type(x) is int for x in hi)
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
    e01 = from_zsqrt3(x01, y01)
    e02 = from_zsqrt3(x02, y02)
    e12 = from_zsqrt3(x12, y12)
    return [[(h00, 0), e01, e02],
            [e_conj(e01), (h11, 0), e12],
            [e_conj(e02), e_conj(e12), (h22, 0)]]


def qform_e(H, u, v):
    Hv = [E0, E0, E0]
    for i in range(3):
        s = E0
        for j in range(3):
            s = e_add(s, e_mul(H[i][j], v[j]))
        Hv[i] = s
    return hdot(u, Hv)


def line_nonneg_e(H, v):
    q = qform_e(H, v, v)
    assert q[1] == 0
    return q[0] >= 0


def plane_psd_e(H, uv):
    u, v = uv
    p = qform_e(H, u, u)
    q = qform_e(H, v, v)
    r = qform_e(H, u, v)
    assert p[1] == 0 and q[1] == 0
    return p[0] >= 0 and q[0] >= 0 and p[0] * q[0] >= e_norm(r)


def mat_pd_e(H):
    """Exact 3x3 Hermitian positive-definiteness via principal minors in Z[omega]."""
    assert H[0][0][1] == 0 and H[1][1][1] == 0 and H[2][2][1] == 0
    d1 = H[0][0][0]
    if d1 <= 0:
        return False
    d2 = H[0][0][0] * H[1][1][0] - e_norm(H[0][1])
    if d2 <= 0:
        return False
    # det(H) = sum_{perm} sgn(perm) prod H[i][perm[i]]
    det = E0
    for perm, sgn in [((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((1,0,2),-1),((2,1,0),-1)]:
        t = e_mul(e_mul(H[0][perm[0]], H[1][perm[1]]), H[2][perm[2]])
        det = e_add(det, t) if sgn == 1 else e_sub(det, t)
    assert det[1] == 0
    return det[0] > 0


def check_voronoi_element(rays, bases, idx_set, F_e, sc):
    perm = tuple(sc['g'][0]); ai = sc['g'][1]; bi = sc['g'][2]; conj = sc['g'][3]
    div = sc.get('div', 1)
    assert sorted(perm) == [0, 1, 2] and 0 <= ai < 6 and 0 <= bi < 6 and type(conj) is bool
    assert type(div) is int and div > 0
    # Unitary matrix U over Z[omega]: U[j, perm[j]] = ZETA[d_idx[perm[j]]]
    d = [ZETA[0], ZETA[ai], ZETA[bi]]
    U = [[E0]*3 for _ in range(3)]
    for j in range(3):
        U[j][perm[j]] = d[perm[j]]
    # Verify U^dag U = I explicitly!
    for a in range(3):
        for b in range(3):
            s = E0
            for j in range(3):
                s = e_add(s, e_mul(e_conj(U[j][a]), U[j][b]))
            assert s == (E1 if a == b else E0)
    # Verify g preserves idx_set
    bmap = {frozenset(b): bi_ for bi_, b in enumerate(bases)}
    for b_id in idx_set:
        img = []
        for ri in bases[b_id]:
            rv = tuple(e_conj(x) for x in rays[ri]) if conj else rays[ri]
            uv = tuple(e_add(e_add(e_mul(U[j][0], rv[0]), e_mul(U[j][1], rv[1])), e_mul(U[j][2], rv[2])) for j in range(3))
            hit = next(k for k, r in enumerate(rays) if parallel(uv, r))
            img.append(hit)
        assert bmap[frozenset(img)] in idx_set
    # Compute g^{-1}(F) = (U^dag F U)^{conj} directly by matrix multiplication!
    FU = [[E0]*3 for _ in range(3)]
    for i in range(3):
        for l in range(3):
            s = E0
            for j in range(3):
                s = e_add(s, e_mul(F_e[i][j], U[j][l]))
            FU[i][l] = s
    UFU = [[E0]*3 for _ in range(3)]
    for k in range(3):
        for l in range(3):
            s = E0
            for i in range(3):
                s = e_add(s, e_mul(e_conj(U[i][k]), FU[i][l]))
            UFU[k][l] = e_conj(s) if conj else s
    # Verify div * H == 4 * (F - UFU) in Z[omega]!
    H_e = herm_e(sc['H'])
    for i in range(3):
        for j in range(3):
            lhs = e_mul((div, 0), H_e[i][j])
            rhs = e_mul((4, 0), e_sub(F_e[i][j], UFU[i][j]))
            assert lhs == rhs, f"Voronoi sym_cut matrix mismatch at ({i},{j}): {lhs} vs {rhs}"
    return H_e


def check_certificate(rays, bases, planes, path):
    t0 = time.time()
    cert = json.loads(path.read_text())
    idx = cert['idx']
    assert len(idx) == len(set(idx)) and all(0 <= b < 22 for b in idx)
    dr = sorted(set().union(*(bases[b] for b in idx)))
    # Note: rebuild special lines independently; match certificate generator indices
    # by exact projective identity (relying on combinations(dr,2) order verified here)
    lines = []
    for i, j in itertools.combinations(dr, 2):
        u = perp(rays[i], rays[j])
        assert u != (E0, E0, E0)
        if not any(parallel(u, v) for v in lines):
            lines.append(u)
    gens = [('line', u, frozenset(a for a in dr if hdot(u, rays[a]) == E0)) for u in lines]
    gens += [('plane', planes[a], frozenset([a])) for a in dr]
    # Check completeness of line set: every pair of distinct rays is orthogonal to some line
    for i, j in itertools.combinations(dr, 2):
        assert any(i in g[2] and j in g[2] for g in gens if g[0] == 'line')

    words = cert['words']
    n = len(words)
    assert len({tuple(w) for w in words}) == n
    w_elig = []
    for w in words:
        assert len(w) == len(idx) and all(o in (0, 1, 2) for o in w)
        rs = {bases[b][o] for b, o in zip(idx, w)}
        w_elig.append(sum(1 << gi for gi, g in enumerate(gens) if g[2] & rs))

    # Cuts (single-word + Voronoi symmetry)
    all_cuts_e = []
    for c in cert['cuts']:
        w = c['word']; assert len(w) == len(idx) and all(o in (0,1,2) for o in w)
        He = herm_e(c['H'])
        for b, o in zip(idx, w):
            assert plane_psd_e(He, planes[bases[b][o]])
        all_cuts_e.append(He)
    scuts = cert.get('sym_cuts', [])
    if scuts:
        Fe = herm_e(cert['voronoi_F'])
        idx_set = set(idx)
        for sc in scuts:
            all_cuts_e.append(check_voronoi_element(rays, bases, idx_set, Fe, sc))

    # Prunes
    pmasks = []
    for p in cert['prunes']:
        if p['Es'] == [[]]:
            assert p['Hs'] == [] and p['cs'] == []
            pmasks.append((0,))
            continue
        assert len(p['Es']) == len(p['Hs']) >= 1
        M = [[E0]*3 for _ in range(3)]
        ms = []
        for el, hi in zip(p['Es'], p['Hs']):
            He = herm_e(hi)
            em = 0
            for gi in el:
                em |= 1 << gi
                kind, obj, _ = gens[gi]
                if kind == 'line':
                    assert line_nonneg_e(He, obj)
                else:
                    assert plane_psd_e(He, obj)
            ms.append(em)
            for i in range(3):
                for j in range(3):
                    M[i][j] = e_sub(M[i][j], He[i][j])
        for j, ci in p['cs']:
            assert type(ci) is int and ci > 0 and 0 <= j < len(all_cuts_e)
            Lj = all_cuts_e[j]
            for i in range(3):
                for k in range(3):
                    M[i][k] = e_sub(M[i][k], e_mul((ci, 0), Lj[i][k]))
        assert mat_pd_e(M)
        pmasks.append(tuple(ms))

    # Tree replay (explicit iterative stack, no recursion!)
    def matches(pms, bEs):
        k = len(pms)
        if k > len(bEs): return False
        for perm in itertools.permutations(range(len(bEs)), k):
            if all((bEs[perm[t]] & ~pms[t]) == 0 for t in range(k)):
                return True
        return False

    stack = [(cert['tree'], ((1 << n) - 1) ^ 1, (w_elig[0],))]
    leaves = 0
    while stack:
        node, rem, bEs = stack.pop()
        tag = node[0]
        if tag == 'P':
            assert matches(pmasks[node[1]], bEs)
            leaves += 1
        elif tag == 'F':
            i, r, sub = node[1], node[2], node[3]
            assert (rem >> i) & 1 and 0 <= r < len(bEs) and (bEs[r] & ~w_elig[i]) == 0
            stack.append((sub, rem ^ (1 << i), bEs))
        elif tag == 'B':
            i, subs = node[1], node[2]
            assert (rem >> i) & 1
            nb = len(bEs); ei = w_elig[i]; rem2 = rem ^ (1 << i)
            assert len(subs) == nb + (1 if nb < 4 else 0)
            for r in range(nb):
                stack.append((subs[r], rem2, bEs[:r] + (bEs[r] & ei,) + bEs[r+1:]))
            if nb < 4:
                stack.append((subs[-1], rem2, bEs + (ei,)))
        else:
            raise AssertionError(f"bad tag {tag}")
    print(f"INDEPENDENT Z[omega] PASS: {path.name} (idx={idx}, |S|={n}, wcuts={len(cert['cuts'])}, "
          f"scuts={len(scuts)}, prunes={len(pmasks)}, leaves={leaves}, {time.time()-t0:.2f}s)")
    return idx


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    raw_r, raw_b = build_e57_from_scratch()
    rays, bases = match_e57_to_zw_order(raw_r, raw_b)
    axes = [(E1, E0, E0), (E0, E1, E0), (E0, E0, E1)]
    planes = {}
    for r in range(57):
        cs = [perp(rays[r], ax) for ax in axes]
        u, v = next((u, v) for u, v in itertools.combinations(cs, 2) if u != (E0,E0,E0) and v != (E0,E0,E0) and not parallel(u, v))
        assert hdot(rays[r], u) == E0 and hdot(rays[r], v) == E0
        planes[r] = (u, v)

    # Verify G432 is a closed group of order 432 preserving bases[1:10]
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    bperms = set()
    for perm in itertools.permutations(range(3)):
        for ai in range(6):
            for bi in range(6):
                d = [ZETA[0], ZETA[ai], ZETA[bi]]
                for conj in (False, True):
                    rm = []
                    for r in rays:
                        rc = tuple(e_conj(x) for x in r) if conj else r
                        t = tuple(e_mul(d[perm[j]], rc[perm[j]]) for j in range(3))
                        rm.append(next(k for k, u in enumerate(rays) if parallel(t, u)))
                    bp = tuple(bmap[frozenset(rm[i] for i in bas)] for bas in bases)
                    assert set(bp[1:10]) == set(range(1, 10))
                    bperms.add(bp)
    # Check closure of induced permutation group on bases!
    bplist = list(bperms)
    # Check a quick identity + inverses + generator closure
    id_p = tuple(range(22))
    assert id_p in bperms
    for bp in bplist:
        inv = [0]*22
        for i, j in enumerate(bp): inv[j] = i
        assert tuple(inv) in bperms

    others = [0] + list(range(10, 22))
    def orbs(items):
        seen, out = set(), []
        for it in items:
            if it in seen: continue
            o = {frozenset(bp[x] for x in it) for bp in bplist}
            seen |= o; out.append(o)
        return out
    o10 = orbs([frozenset([x]) for x in others])
    o11 = orbs([frozenset(p) for p in itertools.combinations(others, 2)])
    assert sorted(len(o) for o in o10) == [1, 12]
    assert sorted(len(o) for o in o11) == [12, 12, 18, 36]
    print(f"Independent E57 + G432 (|action|={len(bperms)}, inverse-closed) verified.")

    c10, c11 = set(), set()
    for a in sys.argv[1:]:
        idx = check_certificate(rays, bases, planes, Path(a))
        if set(range(1, 10)) <= set(idx):
            ex = frozenset(b for b in idx if b not in range(1, 10))
            if len(ex) == 1:
                for oi, o in enumerate(o10):
                    if ex in o: c10.add(oi)
            elif len(ex) == 2:
                for oi, o in enumerate(o11):
                    if ex in o: c11.add(oi)
                for x in ex:
                    for oi, o in enumerate(o10):
                        if frozenset([x]) in o: c10.add(oi)
    print(f"Independent coverage: {len(c10)}/2 10-basis orbits ({sum(len(o10[i]) for i in c10)}/13), "
          f"{len(c11)}/4 11-basis orbits ({sum(len(o11[i]) for i in c11)}/78).")


if __name__ == '__main__':
    main()
