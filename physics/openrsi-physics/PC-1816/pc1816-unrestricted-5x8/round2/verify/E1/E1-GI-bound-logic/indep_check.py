#!/usr/bin/env python3
"""Independent exact re-derivation (skeptic, logic lens) of the E1 G = I bounds.

Written from scratch; shares no code with verify_e1.py / verify_e1_alt.py.
Differences on purpose:
  * arithmetic in Z[zeta], zeta = exp(i pi/3), pairs (a, b) = a + b zeta,
    zeta^2 = zeta - 1  (data x + y sqrt(-3) -> (x - y) + 2y zeta);
  * a^perp is spanned by the OTHER TWO RAYS OF a's BASIS (no cross products);
  * the common perpendicular of rays a (basis x) and a' (basis x' != x) is
    (a'^dag b2) b1 - (a'^dag b1) b2 with b1, b2 the other rays of basis x;
    same-basis pairs give the third ray; lines are deduplicated with the
    Cauchy-Schwarz equality |u^dag u'|^2 = |u|^2 |u'|^2;
  * the pair graph is NOT read from the certificate: every one of the
    C(n,2) test pairs is tested against the whole certificate pool, the
    compatibility graph is what remains, and heavy minimal cliques are
    enumerated by my own recursion; no rank shortcut (every target needs a
    matrix certificate).
Logic: one Bob POVM excluding a word set T at G = I forces I in
cone(E(T)); a matrix H with Tr H < 0 that is >= 0 on all eligible lines and
PSD on all eligible planes separates.  E is antitone in T.
"""
import itertools
import json
import os
import sys
import time

D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
OUT = os.path.dirname(os.path.abspath(__file__))

# ---- Z[zeta] -----------------------------------------------------------
def zm(p, q):
    a, b = p
    c, d = q
    return (a * c - b * d, a * d + b * c + b * d)

def za(p, q):
    return (p[0] + q[0], p[1] + q[1])

def zs(p, q):
    return (p[0] - q[0], p[1] - q[1])

def zc(p):
    return (p[0] + p[1], -p[1])

def zreal(p):
    assert p[1] == 0, p
    return p[0]

def znorm(p):            # |a + b zeta|^2 = a^2 + ab + b^2
    return p[0] * p[0] + p[0] * p[1] + p[1] * p[1]

Z = (0, 0)
ZETA = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
assert all(zm(ZETA[k], ZETA[1]) == ZETA[(k + 1) % 6] for k in range(6))

def ip(u, v):            # u^dag v
    s = Z
    for x, y in zip(u, v):
        s = za(s, zm(zc(x), y))
    return s

def sc(c, v):
    return tuple(zm(c, x) for x in v)

def vsub(u, v):
    return tuple(zs(x, y) for x, y in zip(u, v))

def from_sqrtm3(x, y):   # x + y sqrt(-3), sqrt(-3) = 2 zeta - 1
    return (x - y, 2 * y)

def herm(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    H = [[(h00, 0), from_sqrtm3(x01, y01), from_sqrtm3(x02, y02)],
         [None, (h11, 0), from_sqrtm3(x12, y12)],
         [None, None, (h22, 0)]]
    for i in range(3):
        for j in range(i):
            H[i][j] = zc(H[j][i])
    return H

def form(H, u, v):
    Hv = []
    for i in range(3):
        s = Z
        for j in range(3):
            s = za(s, zm(H[i][j], v[j]))
        Hv.append(s)
    return ip(u, Hv)

# ---- configuration -------------------------------------------------------
def build(bases):
    rays = [[tuple(ZETA[k % 6] for k in r) for r in B] for B in bases]
    m = len(rays)
    for x in range(m):
        for o in range(3):
            assert zreal(ip(rays[x][o], rays[x][o])) == 3
        for o1, o2 in itertools.combinations(range(3), 2):
            assert ip(rays[x][o1], rays[x][o2]) == Z
    lab = [(x, o) for x in range(m) for o in range(3)]
    R = {(x, o): rays[x][o] for x, o in lab}
    crossorth = [(p, q) for p, q in itertools.combinations(lab, 2) if p[0] != q[0] and ip(R[p], R[q]) == Z]
    lines = []
    for p, q in itertools.combinations(lab, 2):
        if p[0] == q[0]:
            r = [o for o in range(3) if o not in (p[1], q[1])][0]
            u = R[(p[0], r)]
        else:
            b1, b2 = [R[(p[0], o)] for o in range(3) if o != p[1]]
            a2 = R[q]
            u = vsub(sc(ip(a2, b2), b1), sc(ip(a2, b1), b2))
        assert ip(u, R[p]) == Z and ip(u, R[q]) == Z
        nu = zreal(ip(u, u))
        assert nu > 0
        dup = False
        for v in lines:
            if znorm(ip(u, v)) == nu * zreal(ip(v, v)):
                dup = True
                break
        if not dup:
            lines.append(u)
    gens = []
    for u in lines:
        inc = frozenset(l for l in lab if ip(u, R[l]) == Z)
        assert len(inc) >= 2
        gens.append(('L', u, inc))
    for l in lab:
        B = [R[(l[0], o)] for o in range(3) if o != l[1]]
        gens.append(('P', B, frozenset([l])))
    return rays, lab, gens, crossorth

def ok_mask(H, gens):
    ok = 0
    for g, (kind, v, inc) in enumerate(gens):
        if kind == 'L':
            good = zreal(form(H, v, v)) >= 0
        else:
            k11 = zreal(form(H, v[0], v[0]))
            k22 = zreal(form(H, v[1], v[1]))
            k12 = form(H, v[0], v[1])
            good = k11 >= 0 and k22 >= 0 and k11 * k22 - znorm(k12) >= 0
        if good:
            ok |= 1 << g
    return ok

def eligible(words, gens):
    """E(T): lines whose incidence set meets every word; planes whose ray is in every word."""
    E = 0
    for g, (kind, v, inc) in enumerate(gens):
        if kind == 'L':
            if all(any((x, w[x]) in inc for x in range(len(w))) for w in words):
                E |= 1 << g
        else:
            (x, o), = tuple(inc)
            if all(w[x] == o for w in words):
                E |= 1 << g
    return E

def covered(E, oks):
    return any(E & ~o == 0 for o in oks)

# ---- checks --------------------------------------------------------------
def pairwise_check(d, gens):
    S = [tuple(w) for w in d['test_set']]
    assert len(set(S)) == len(S)
    oks = []
    for h in d['certs']:
        assert sum(h[:3]) < 0
        oks.append(ok_mask(herm(h), gens))
    n = len(S)
    bad = []
    for i, j in itertools.combinations(range(n), 2):
        if not covered(eligible([S[i], S[j]], gens), oks):
            bad.append((i, j))
    return S, oks, bad

def weighted_check(d, gens):
    t0 = time.time()
    S, oks, compat = pairwise_check(d, gens)
    n = len(S)
    wts = [int(x) for x in d['weights']]
    U = int(d['U'])
    assert all(x > 0 for x in wts)
    listed = set(tuple(p) for p in d['incompatible_pairs'])
    mine = set(itertools.combinations(range(n), 2)) - set(compat)
    nb = [set() for _ in range(n)]
    for i, j in compat:
        nb[i].add(j)
        nb[j].add(i)
    # enumerate ALL cliques of the compatibility graph (vertex sets ordered increasingly)
    allcl = []
    def rec(C, cand):
        allcl.append(C)
        for v in sorted(cand):
            rec(C + [v], {u for u in cand if u > v and u in nb[v]})
    rec([], set(range(n)))
    maxw = max(sum(wts[v] for v in C) for C in allcl)
    heavy_all = [C for C in allcl if sum(wts[v] for v in C) > U]
    heavy_min = [C for C in heavy_all if all(sum(wts[v] for v in C) - wts[u] <= U for u in C)]
    uncert = [C for C in heavy_min if not covered(eligible([S[v] for v in C], gens), oks)]
    # every heavy clique contains a heavy minimal one (sanity)
    hm = [frozenset(C) for C in heavy_min]
    assert all(any(K <= frozenset(C) for K in hm) for C in heavy_all)
    res = {'n_test': n, 'total_weight': sum(wts), 'U': U,
           'pairs_certified_by_pool': len(mine), 'pairs_listed_in_cert': len(listed),
           'listed_subset_of_mine': listed <= mine, 'n_compatible_pairs': len(compat),
           'n_cliques_all': len(allcl), 'max_clique_weight': maxw,
           'n_heavy_cliques': len(heavy_all), 'n_heavy_minimal': len(heavy_min),
           'heavy_minimal_sizes': sorted(set(len(C) for C in heavy_min)),
           'uncertified_heavy_minimal': len(uncert),
           'verified': len(uncert) == 0, 'bound': '%d/%d' % (sum(wts), U), 'time_s': round(time.time() - t0, 1)}
    return res

def unit_pair_check(d, gens):
    t0 = time.time()
    S, oks, compat = pairwise_check(d, gens)
    U = int(d['U']) if 'U' in d else int(d['k']) - 1
    w = d.get('weights', [1] * len(S))
    return {'n_test': len(S), 'U': U, 'unit_weights': all(int(x) == 1 for x in w),
            'pairs': len(S) * (len(S) - 1) // 2, 'uncertified_pairs': len(compat),
            'verified_pairwise_not_jointly_excludable': len(compat) == 0 and U == 1,
            'time_s': round(time.time() - t0, 1)}

def main():
    res = {}
    d = json.load(open(os.path.join(D, 'cert_P435.json')))
    rays, lab, gens, crossorth = build(d['bases'])
    nL = sum(1 for g in gens if g[0] == 'L')
    hist = {}
    for g in gens:
        if g[0] == 'L':
            hist[len(g[2])] = hist.get(len(g[2]), 0) + 1
    res['generators'] = {'lines': nL, 'planes': len(gens) - nL, 'line_incidence_hist': hist,
                         'cross_setting_orthogonal_pairs': len(crossorth)}
    print(res['generators'], flush=True)
    for f in ['cert_P435.json', 'cert_P42.json']:
        d = json.load(open(os.path.join(D, f)))
        r = weighted_check(d, gens)
        res[f] = r
        print(f, r, flush=True)
    for f in ['cert_I41.json', 'cert_I36.json']:
        d = json.load(open(os.path.join(D, f)))
        r = unit_pair_check(d, gens)
        res[f] = r
        print(f, r, flush=True)
    json.dump(res, open(os.path.join(OUT, 'indep_check.json'), 'w'), indent=1)

if __name__ == '__main__':
    main()
