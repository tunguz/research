#!/usr/bin/env python3
"""Standalone EXACT checker (standard library only, no floating point) for the
E57 six-basis orbit [10,11,12,14,16,19] of PC-1816 round two (claim N3).
Rebuilds the E57 library (search/library_sweep.py order) exactly in Z[w],
w = exp(2 pi i/3), and checks exact_certs.json:
 (a) every one of the 729 words is excludable at G = I:
     I = sum_k c_k v_k v_k^dag/|v_k|^2, c_k >= 0, v_k orthogonal to a ray of the word
     => I/3 in W;
 (b) 18 Hermitian H_w (entries in Q(w)), tr H_w = 0, H_w PSD on a^perp for every
     ray a of w (so tr(H_w G) >= 0 on K(w)), sum c_w H_w = 0 with c_w > 0,
     rank{H_w} = 8  =>  W subset of {I/3};  with (a): W = {I/3};
 (c) a 21-word clique, pairwise not co-excludable at G = I (separating H:
     tr H < 0, v^dag H v >= 0 on every special line hitting both words, H PSD on
     a^perp for every common ray) => every Bob setting at I excludes at most one
     clique word => at least 21 Bob settings.
Conclusion (model: fixed projective Alice bases, any state, any Bob POVMs):
every pseudo-telepathy game with these six Alice bases needs >= 21 Bob settings,
at every shared state.  Usage: verify_exact_n3.py [exact_certs.json] [--mutate]"""
import itertools, json, os, sys
from fractions import Fraction as Fr

def mul(x, y): a, b = x; c, d = y; return (a*c - b*d, a*d + b*c - b*d)
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def sub(x, y): return (x[0]-y[0], x[1]-y[1])
def cj(x): a, b = x; return (a - b, -b)
Z0 = (Fr(0), Fr(0)); ONE = (Fr(1), Fr(0))
def inner(a, v):
    s = Z0
    for ai, vi in zip(a, v): s = add(s, mul(cj(ai), vi))
    return s
def parallel(u, v):
    return all(sub(mul(u[i], v[j]), mul(u[j], v[i])) == Z0 for i, j in ((0,1),(0,2),(1,2)))
def cross_cj(a, b):
    c = [sub(mul(a[1],b[2]), mul(a[2],b[1])), sub(mul(a[2],b[0]), mul(a[0],b[2])), sub(mul(a[0],b[1]), mul(a[1],b[0]))]
    return [cj(t) for t in c]
def isz(v): return all(t == Z0 for t in v)
def q(s): return (Fr(s[0]), Fr(s[1]))
def norm2(v):
    s = Fr(0)
    for t in v: s += mul(t, cj(t))[0]
    return s
def hform(H, u, v):
    s = Z0
    for i in range(3):
        for j in range(3): s = add(s, mul(mul(cj(u[i]), H[i][j]), v[j]))
    return s
def perp_basis(a):
    cands = []
    for k in range(3):
        e = [Z0]*3; e[k] = ONE
        c = cross_cj(a, e)
        if not isz(c): cands.append(c)
    b1 = cands[0]; b2 = next(c for c in cands[1:] if not parallel(b1, c))
    return b1, b2
def psd_on_perp(H, a):
    b1, b2 = perp_basis(a)
    c11 = hform(H, b1, b1); c22 = hform(H, b2, b2); c12 = hform(H, b1, b2)
    assert c11[1] == 0 and c22[1] == 0
    return c11[0] >= 0 and c22[0] >= 0 and c11[0]*c22[0] - mul(c12, cj(c12))[0] >= 0
def is_herm(H): return all(H[i][j] == cj(H[j][i]) for i in range(3) for j in range(3))

def e57_library():
    W6 = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
    vals = [(0,0)] + W6                       # 0, z^0..z^5 with z = exp(2 pi i/6)
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = [(Fr(a), Fr(b)) for a, b in v]
        if isz(v): continue
        if not any(parallel(v, r) for r in rays): rays.append(v)
    n = len(rays); bases = []
    orth = [[inner(rays[i], rays[j]) == Z0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if not orth[i][j]: continue
            for k in range(j+1, n):
                if orth[i][k] and orth[j][k]: bases.append((i, j, k))
    return rays, bases

def main():
    path = next((a for a in sys.argv[1:] if not a.startswith('--')), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exact_certs.json'))
    cert = json.load(open(path))
    if '--mutate' in sys.argv:          # self-test: corrupt one entry of each kind; every check must then fail
        cert['decomp']['0'][0]['c'] = str(Fr(cert['decomp']['0'][0]['c']) + Fr(1, 7))
        k = sorted(cert['faces'])[0]; cert['faces'][k]['c'] = str(Fr(cert['faces'][k]['c']) * 2)
        H = cert['pairs'][0]['H']; H[0][0] = [str(Fr(H[0][0][0]) + 50), '0']
    rays, bases = e57_library()
    assert len(rays) == 57 and len(bases) == 22, (len(rays), len(bases))
    idx = cert['idx']
    alice = [[rays[i] for i in bases[b]] for b in idx]
    m = len(alice)
    slots = [(x, o) for x in range(m) for o in range(3)]
    srays = [alice[x][o] for x, o in slots]
    words = list(itertools.product(range(3), repeat=m))
    assert len({tuple(map(tuple, r)) for r in srays}) == 18 and all(not parallel(a, b) for a, b in itertools.combinations(srays, 2))
    lines = []
    for a, b in itertools.combinations(srays, 2):
        c = cross_cj(a, b)
        if not any(parallel(c, l) for l in lines): lines.append(c)
    hits = [{s for s, a in enumerate(srays) if inner(a, l) == Z0} for l in lines]
    def word_slots(w): return {3*x + o for x, o in enumerate(words[w])}
    res = {'n_lines': len(lines)}
    # (a)
    ok_a = True
    for w in range(len(words)):
        terms = cert['decomp'][str(w)]
        M = [[Z0]*3 for _ in range(3)]
        ws = [srays[s] for s in word_slots(w)]
        for t in terms:
            v = [q(z) for z in t['v']]; c = Fr(t['c'])
            if c < 0 or not any(inner(a, v) == Z0 for a in ws): ok_a = False; break
            n2 = norm2(v)
            for i in range(3):
                for j in range(3):
                    z = mul(v[i], cj(v[j])); M[i][j] = add(M[i][j], (c*z[0]/n2, c*z[1]/n2))
        if not all(M[i][j] == (ONE if i == j else Z0) for i in range(3) for j in range(3)): ok_a = False
        if not ok_a: res['a_fail_word'] = w; break
    res['a_I_in_every_K(w)'] = ok_a
    # (b)
    ok_b = True
    Hs, cs = [], []
    for ws_, f in cert['faces'].items():
        w = int(ws_)
        H = [[q(z) for z in row] for row in f['H']]; c = Fr(f['c'])
        if not is_herm(H) or H[0][0][0] + H[1][1][0] + H[2][2][0] != 0 or c <= 0: ok_b = False; break
        if not all(psd_on_perp(H, srays[s]) for s in word_slots(w)): ok_b = False; break
        Hs.append(H); cs.append(c)
    if ok_b:
        S = [[Z0]*3 for _ in range(3)]
        for H, c in zip(Hs, cs):
            for i in range(3):
                for j in range(3): S[i][j] = add(S[i][j], (c*H[i][j][0], c*H[i][j][1]))
        ok_b = all(S[i][j] == Z0 for i in range(3) for j in range(3))
        vecs = [[H[0][0][0], H[1][1][0], H[0][1][0], H[0][1][1], H[0][2][0], H[0][2][1], H[1][2][0], H[1][2][1]] for H in Hs]
        Mx = [list(v) for v in vecs]; rk = 0
        for col in range(8):
            p = next((i for i in range(rk, len(Mx)) if Mx[i][col] != 0), None)
            if p is None: continue
            Mx[rk], Mx[p] = Mx[p], Mx[rk]
            for i in range(len(Mx)):
                if i != rk and Mx[i][col] != 0:
                    fct = Mx[i][col] / Mx[rk][col]; Mx[i] = [a - fct*b for a, b in zip(Mx[i], Mx[rk])]
            rk += 1
        res['b_rank'] = rk
        ok_b = ok_b and rk == 8 and len(Hs) == 18
    res['b_W_subset_I3'] = ok_b
    # (c)
    clique = cert['clique']
    need = {tuple(sorted(p)) for p in itertools.combinations(clique, 2)}
    have = {}
    for p in cert['pairs']: have[tuple(sorted(p['pair']))] = p['H']
    ok_c = need <= set(have) and len(set(clique)) == len(clique)
    for pr in sorted(need):
        if not ok_c: break
        w1, w2 = pr
        s1, s2 = word_slots(w1), word_slots(w2)
        Ls = [l for l, h in zip(lines, hits) if (h & s1) and (h & s2)]
        common = s1 & s2
        H = have[pr]
        if H is None:
            ok_c = (not Ls and not common); continue
        H = [[q(z) for z in row] for row in H]
        if not is_herm(H) or H[0][0][0] + H[1][1][0] + H[2][2][0] >= 0: ok_c = False; break
        if not all(hform(H, l, l)[0] >= 0 for l in Ls): ok_c = False; break
        if not all(psd_on_perp(H, srays[s]) for s in common): ok_c = False; break
    res['c_clique_size'] = len(clique); res['c_pairwise_not_coexcludable'] = ok_c
    res['conclusion'] = ('W = {I/3} and >= %d Bob settings needed at every state' % len(clique)) if (ok_a and ok_b and ok_c) else 'NOT ESTABLISHED'
    print(json.dumps(res))
    return res

if __name__ == '__main__':
    main()
