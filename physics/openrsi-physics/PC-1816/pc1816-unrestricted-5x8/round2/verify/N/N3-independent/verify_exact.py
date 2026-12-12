#!/usr/bin/env python3
"""STANDALONE exact re-check (verifier N3), standard library only, no floats.
E57 orbit [10,11,12,14,16,19], steered rays = library vectors, G = I.
Rebuilds the E57 library (entries in {0} u 6th roots of unity, dedup up to
phase, itertools.product order over [0, w^0..w^5]; bases = orthogonal triples
in lexicographic order) in Q(sqrt(-3)) (pairs (p, q) = p + q i sqrt3) and checks
  (A) I/3 in W: every one of the 729 words has I = sum_k c_k u_k u_k^dag/|u_k|^2,
      c_k >= 0, every u_k orthogonal to some ray of the word
      [words_at_I.json, hard_words_exact.json];
  (B) W subset {I/3}: for the 18 hard words, traceless Y_w with Y_w PSD on
      a^perp for all six rays a of w (so tr(Y_w G) >= 0 on K(w)); the Y_w have
      rank 8 and sum_w c_w Y_w = 0 with all c_w > 0  [w_exact.json];
  (C) the 21 weight-1 words are pairwise not co-excludable at I: separating
      Y with v^dag Y v >= 0 on every perp(a, b) (a in w, b in w'), Y PSD on
      a^perp for shared rays, tr Y < 0  [pair_exact.json];
  (D) the master-LP vertex (master_exact.json) over the track's columns is
      >= 0, covers every word with weight >= 1 and sums to 87/2 (column
      feasibility itself was checked exactly inline by primal_exact.py).
Usage: verify_exact.py   (reads files in this folder)"""
import itertools
import json
import os
from fractions import Fraction as Fr

D = os.path.dirname(os.path.abspath(__file__))
Z = (Fr(0), Fr(0))
H = Fr(1, 2)
R6 = [(Fr(1), Fr(0)), (H, H), (-H, H), (Fr(-1), Fr(0)), (-H, -H), (H, -H)]


def ad(a, b): return (a[0] + b[0], a[1] + b[1])
def sb(a, b): return (a[0] - b[0], a[1] - b[1])
def ml(a, b): return (a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def cj(a): return (a[0], -a[1])
def z0(a): return a[0] == 0 and a[1] == 0


def ip(a, v):
    s = Z
    for x, y in zip(a, v):
        s = ad(s, ml(cj(x), y))
    return s


def cr(a, b):
    return (sb(ml(a[1], b[2]), ml(a[2], b[1])), sb(ml(a[2], b[0]), ml(a[0], b[2])), sb(ml(a[0], b[1]), ml(a[1], b[0])))


def par(a, b): return all(z0(c) for c in cr(a, b))
def perp(a, b): return tuple(cj(c) for c in cr(a, b))
def pv(v): return tuple((Fr(p), Fr(q)) for p, q in v)


def rays():
    vals = [None] + list(range(6))
    out = []
    for t in itertools.product(vals, repeat=3):
        if all(e is None for e in t):
            continue
        v = tuple(Z if e is None else R6[e] for e in t)
        if not any(par(v, r) for r in out):
            out.append(v)
    return out


RAYS = rays()
n = len(RAYS)
O = [[z0(ip(RAYS[i], RAYS[j])) for j in range(n)] for i in range(n)]
BASES = [(i, j, k) for i in range(n) for j in range(i + 1, n) if O[i][j] for k in range(j + 1, n) if O[i][k] and O[j][k]]
IDX = [10, 11, 12, 14, 16, 19]
AL = [[RAYS[i] for i in BASES[b]] for b in IDX]
WORDS = list(itertools.product(range(3), repeat=6))
assert len(RAYS) == 57 and len(BASES) == 22


def word_rays(w): return [AL[x][w[x]] for x in range(6)]


def proj_sum(vs, cs):
    """sum c u u^dag / |u|^2 as a 3x3 matrix of Q(sqrt-3) pairs"""
    M = [[Z] * 3 for _ in range(3)]
    for u, c in zip(vs, cs):
        n2 = sum(ml(x, cj(x))[0] for x in u)
        for i in range(3):
            for j in range(3):
                e = ml(u[i], cj(u[j]))
                M[i][j] = ad(M[i][j], (e[0] * c / n2, e[1] * c / n2))
    return M


def is_I(M):
    return all(M[i][j] == ((Fr(1) if i == j else Fr(0)), Fr(0)) for i in range(3) for j in range(3))


def quad(Y, u, v):
    s = Z
    for i in range(3):
        for j in range(3):
            s = ad(s, ml(ml(cj(u[i]), Y[i][j]), v[j]))
    return s


def perp_basis(a):
    E = [tuple((Fr(1), Fr(0)) if i == j else Z for i in range(3)) for j in range(3)]
    c = [perp(a, e) for e in E]
    c = [x for x in c if not all(z0(y) for y in x)]
    for b1, b2 in itertools.combinations(c, 2):
        if not par(b1, b2):
            return b1, b2


def psd_on(Y, a):
    b1, b2 = perp_basis(a)
    m11, m22, m12 = quad(Y, b1, b1), quad(Y, b2, b2), quad(Y, b1, b2)
    assert m11[1] == 0 and m22[1] == 0
    return m11[0] >= 0 and m22[0] >= 0 and m11[0] * m22[0] - (m12[0] ** 2 + 3 * m12[1] ** 2) >= 0


def Ymat(t):
    y1, y2, p01, q01, p02, q02, p12, q12 = [Fr(x) for x in t]
    return [[(y1, Fr(0)), (p01, q01), (p02, q02)], [(p01, -q01), (y2, Fr(0)), (p12, q12)],
            [(p02, -q02), (p12, -q12), (-y1 - y2, Fr(0))]]


def rank(rows):
    M = [list(r) for r in rows]
    rk, ncol = 0, len(M[0])
    for c in range(ncol):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk


out = {}
# (A)
cert = {}
for rec in json.load(open(os.path.join(D, 'words_at_I.json')))['others']:
    if rec['exact_line_decomposition']:
        cert[tuple(rec['word'])] = (rec['vectors_unnormalized'], rec['coeffs_of_normalized_projectors'])
for k, rec in json.load(open(os.path.join(D, 'hard_words_exact.json')))['words'].items():
    if rec['exact_decomposition']:
        cert[tuple(int(x) for x in k.strip('()').split(','))] = (rec['vectors_unnormalized'], rec['coeffs_of_normalized_projectors'])
okA = len(cert) == 729
for w in WORDS:
    if w not in cert:
        okA = False
        continue
    vs = [pv(v) for v in cert[w][0]]
    cs = [Fr(c) for c in cert[w][1]]
    r = word_rays(w)
    okA = okA and all(c >= 0 for c in cs) and all(any(z0(ip(a, u)) for a in r) for u in vs) and is_I(proj_sum(vs, cs))
out['A_I3_in_W'] = okA
# (B)
we = json.load(open(os.path.join(D, 'w_exact.json')))
Ys, words_order = [], []
okB = True
for k, rec in we['words'].items():
    w = tuple(int(x) for x in k.strip('()').split(','))
    for f in rec['functionals']:
        Y = Ymat(f)
        okB = okB and all(psd_on(Y, a) for a in word_rays(w))
        Ys.append([Fr(x) for x in f])
        words_order.append(w)
cs = [Fr(c) for c in we['positive_combination']]
assert len(cs) == len(Ys) == 18
okB = okB and all(c > 0 for c in cs) and all(sum(c * y[i] for c, y in zip(cs, Ys)) == 0 for i in range(8))
okB = okB and rank(Ys) == 8
out['B_W_subset_I3'] = okB
# (C)
pe = json.load(open(os.path.join(D, 'pair_exact.json')))
okC = pe['n_words'] == 21 and len(pe['pairs']) == 210
seen = set()
for p in pe['pairs']:
    w1, w2 = tuple(p['pair'][0]), tuple(p['pair'][1])
    seen.add(frozenset([w1, w2]))
    Y = [[(Fr(e[0]), Fr(e[1])) for e in row] for row in p['Y']]
    okC = okC and all(Y[i][j] == cj(Y[j][i]) for i in range(3) for j in range(3))
    tr = Y[0][0][0] + Y[1][1][0] + Y[2][2][0]
    r1, r2 = word_rays(w1), word_rays(w2)
    good = tr < 0
    for a in r1:
        for b in r2:
            if par(a, b):
                good = good and psd_on(Y, a)
            else:
                q = quad(Y, perp(a, b), perp(a, b))
                good = good and q[1] == 0 and q[0] >= 0
    okC = okC and good
words21 = set(tuple(w) for w in pe['words'])
okC = okC and len(words21) == 21 and len(seen) == 210
out['C_21_pairwise_incompatible'] = okC
# (D)
inp = json.load(open(os.path.join(D, 'input_unresolved_cg2.json')))
assert [tuple(w) for w in inp['words']] == WORDS
cols = [int(h, 16) for h in inp['final_columns_hex']]
me = json.load(open(os.path.join(D, 'master_exact.json')))
X = {j: Fr(v) for j, v in me['x']}
okD = all(v >= 0 for v in X.values()) and sum(X.values()) == Fr(87, 2)
okD = okD and all(sum(v for j, v in X.items() if (cols[j] >> i) & 1) >= 1 for i in range(729))
out['D_master_vertex_valid_sum_87_2'] = okD
out['all'] = all(out.values())
json.dump(out, open(os.path.join(D, 'verify_exact.json'), 'w'), indent=1)
print(json.dumps(out))
