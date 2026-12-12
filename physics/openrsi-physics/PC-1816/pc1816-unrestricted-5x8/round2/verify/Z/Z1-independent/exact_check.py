#!/usr/bin/env python3
"""Independent EXACT re-check of claim Z1 (track Z, target eis21_24:Z6c_13_o6).

Written from scratch for the adversarial verification; it imports nothing from
round2/phasecopy and uses only the Python standard library.

Arithmetic: the field Q(omega), omega = exp(2 pi i/3), elements stored as pairs
(p, q) of Fractions meaning p + q*omega  (omega^2 = -1 - omega,
conj(p + q omega) = (p - q) - q omega).  [The track uses a + b*sqrt(-3).]

Mathematics re-derived for this check (steered convention; the configuration
vectors are taken as the steered rays a, as in round one's evaluator):
  * a Bob setting excluding a word set T at marginal G <=> G is a sum of
    rank-one v v^dag with every v orthogonal (v^dag a = 0) to at least one
    ray of every word of T.  For T = {w1, w2} the admissible v form the union
    of a^perp (a in w1 parallel to some b in w2) and the lines
    conj(a x b) (a in w1, b in w2 not parallel).  For T = {w} it is the union
    of the planes a^perp, a in w.
  * Separator H (Hermitian) nonnegative on these sets => tr(H G) >= 0 for
    every G at which T is excludable by one setting.
PSD-on-plane test used here (different from the track's projector minors):
take an explicit basis {c1, c2} of a^perp, c_k = conj(a x e_k), and test the
2x2 Gram matrix [c_i^dag H c_j] (diagonals >= 0 and det >= 0).
Positive definiteness: exact LDL^dag pivots > 0 AND characteristic-polynomial
coefficients c1, c2, c3 > 0 (both must agree).

Usage: python3 -B exact_check.py  (paths are fixed below; writes exact_check.json)
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))          # pc1816-unrestricted-5x8
PC = os.path.join(ROOT, 'round2', 'phasecopy')
CERTS = {
    'pairsW': os.path.join(PC, 'certs', 'pairsW_target.json'),
    'pairsI': os.path.join(PC, 'certs', 'pairsI_target.json'),
    'pointsG': os.path.join(PC, 'certs', 'pointsG_target.json'),
}
SEEDS = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'seeds_eis21.json')
CFG = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'cfg_eis.json')
TARGET = 'eis21_24:Z6c_13_o6'

# ---------------------------------------------------------------- Q(omega)
ZERO = (Fr(0), Fr(0))
ONE = (Fr(1), Fr(0))
OMEGA = (Fr(0), Fr(1))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def neg(x):
    return (-x[0], -x[1])


def mul(x, y):
    p1, q1 = x
    p2, q2 = y
    return (p1 * p2 - q1 * q2, p1 * q2 + q1 * p2 - q1 * q2)


def cj(x):
    return (x[0] - x[1], -x[1])


def isz(x):
    return x[0] == 0 and x[1] == 0


def real(x):
    if x[1] != 0:
        raise ValueError('expected a real element, got %r' % (x,))
    return x[0]


def divr(x, d):
    return (x[0] / d, x[1] / d)


def to_c(x):
    return complex(float(x[0]) - float(x[1]) / 2, float(x[1]) * 3 ** 0.5 / 2)


def parse(e):
    return (Fr(str(e[0])), Fr(str(e[1])))


def parse_mat(M):
    A = [[parse(e) for e in row] for row in M]
    assert len(A) == 3 and all(len(r) == 3 for r in A)
    return A


def dot(x, y):            # x^dag y
    s = ZERO
    for a, b in zip(x, y):
        s = add(s, mul(cj(a), b))
    return s


def cross(a, b):          # bilinear cross product
    return [sub(mul(a[1], b[2]), mul(a[2], b[1])),
            sub(mul(a[2], b[0]), mul(a[0], b[2])),
            sub(mul(a[0], b[1]), mul(a[1], b[0]))]


def vcj(v):
    return [cj(t) for t in v]


def parallel(a, b):
    return all(isz(t) for t in cross(a, b))


def quad(H, v):           # v^dag H v
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(cj(v[i]), H[i][j]), v[j]))
    return s


def form(H, u, v):        # u^dag H v
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(cj(u[i]), H[i][j]), v[j]))
    return s


def hermitian(H):
    return all(H[i][j] == cj(H[j][i]) for i in range(3) for j in range(3))


E = [[ONE if i == k else ZERO for i in range(3)] for k in range(3)]


def perp_basis(a):
    """two independent vectors spanning a^perp = {v : v^dag a = 0}."""
    cands = [vcj(cross(a, E[k])) for k in range(3)]
    for i, j in itertools.combinations(range(3), 2):
        if not parallel(cands[i], cands[j]) and not all(isz(t) for t in cands[i]) and not all(isz(t) for t in cands[j]):
            c1, c2 = cands[i], cands[j]
            assert isz(dot(c1, a)) and isz(dot(c2, a))
            return c1, c2
    raise ValueError('degenerate ray')


def psd_on_plane(H, a):
    c1, c2 = perp_basis(a)
    m11 = real(form(H, c1, c1))
    m22 = real(form(H, c2, c2))
    m12 = form(H, c1, c2)
    det = m11 * m22 - real(mul(m12, cj(m12)))
    return m11 >= 0 and m22 >= 0 and det >= 0, (m11, m22, det)


def charpoly(M):
    c1 = add(add(M[0][0], M[1][1]), M[2][2])
    m2 = ZERO
    for i, j in ((0, 1), (0, 2), (1, 2)):
        m2 = add(m2, sub(mul(M[i][i], M[j][j]), mul(M[i][j], M[j][i])))
    det = sub(add(mul(M[0][0], sub(mul(M[1][1], M[2][2]), mul(M[1][2], M[2][1]))),
                  mul(M[0][2], sub(mul(M[1][0], M[2][1]), mul(M[1][1], M[2][0])))),
              mul(M[0][1], sub(mul(M[1][0], M[2][2]), mul(M[1][2], M[2][0]))))
    return real(c1), real(m2), real(det)


def ldl_pivots(M):
    d1 = real(M[0][0])
    if d1 <= 0:
        return [d1]
    S11 = sub(M[1][1], divr(mul(M[1][0], M[0][1]), d1))
    S12 = sub(M[1][2], divr(mul(M[1][0], M[0][2]), d1))
    S21 = sub(M[2][1], divr(mul(M[2][0], M[0][1]), d1))
    S22 = sub(M[2][2], divr(mul(M[2][0], M[0][2]), d1))
    d2 = real(S11)
    if d2 <= 0:
        return [d1, d2]
    d3 = real(sub(S22, divr(mul(S21, S12), d2)))
    return [d1, d2, d3]


def posdef(M):
    assert hermitian(M)
    piv = ldl_pivots(M)
    a = len(piv) == 3 and all(p > 0 for p in piv)
    c = charpoly(M)
    b = all(x > 0 for x in c)
    if a != b:
        raise RuntimeError('PD criteria disagree')
    return a, piv, c


def psd(M):
    assert hermitian(M)
    c = charpoly(M)
    return all(x >= 0 for x in c), c


def trace_prod(H, G):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(H[i][j], G[j][i]))
    return real(s)


def msum(Ms):
    S = [[ZERO] * 3 for _ in range(3)]
    for M in Ms:
        S = [[add(S[i][j], M[i][j]) for j in range(3)] for i in range(3)]
    return S


def mneg(M):
    return [[neg(M[i][j]) for j in range(3)] for i in range(3)]


# ---------------------------------------------------------------- configuration
def zpow(k):
    z = add(ONE, OMEGA)          # 1 + omega = exp(i pi/3)
    r = ONE
    for _ in range(k % 6):
        r = mul(r, z)
    return r


def build_config(cols, gen):
    a, b = gen
    elems = []
    for k in range(6):
        e = ((k * a) % 6, (k * b) % 6)
        if e not in elems:
            elems.append(e)
    elems.sort()
    bases = [[list(E[k]) for k in range(3)]]
    for e1, e2 in elems:
        d = [ONE, zpow(e1), zpow(e2)]
        bases.append([[mul(d[i], c[i]) for i in range(3)] for c in cols])
    # distinctness of bases as ray sets (exact)
    distinct = []
    for B in bases:
        if not any(all(any(parallel(u, v) for v in C) for u in B) for C in distinct):
            distinct.append(B)
    return bases, distinct, elems


def check_bases(bases):
    out = {}
    for x, B in enumerate(bases):
        n = [real(dot(v, v)) for v in B]
        orth = all(isz(dot(B[i], B[j])) for i in range(3) for j in range(3) if i != j)
        out[x] = (orth, n)
    return out


def float_prop(ex, fl, tol=1e-9):
    ce = [to_c(t) for t in ex]
    ip = sum(f.conjugate() * e for f, e in zip(fl, ce))
    nf = sum(abs(f) ** 2 for f in fl) ** 0.5
    ne = sum(abs(e) ** 2 for e in ce) ** 0.5
    return abs(abs(ip) - nf * ne) <= tol * nf * ne


# ---------------------------------------------------------------- separators
class Checker:
    def __init__(self, bases):
        self.bases = bases
        self.cache_line = {}

    def ray(self, x, o):
        return self.bases[x][o]

    def word_rays(self, w):
        assert len(w) == len(self.bases) and all(o in (0, 1, 2) for o in w), w
        return [(x, o) for x, o in enumerate(w)]

    def line(self, r1, r2):
        key = (r1, r2)
        if key not in self.cache_line:
            a, b = self.ray(*r1), self.ray(*r2)
            if parallel(a, b):
                self.cache_line[key] = None
            else:
                self.cache_line[key] = vcj(cross(a, b))
        return self.cache_line[key]

    def pair_ok(self, H, w1, w2):
        """H >= 0 on every generator of C({w1, w2}); returns (ok, min line value, n_lines, n_planes)."""
        if not hermitian(H):
            return False, 'not hermitian', 0, 0
        mn = None
        nl = npl = 0
        for r1 in self.word_rays(w1):
            for r2 in self.word_rays(w2):
                v = self.line(r1, r2)
                if v is None:
                    ok, _ = psd_on_plane(H, self.ray(*r1))
                    npl += 1
                    if not ok:
                        return False, 'plane', nl, npl
                else:
                    val = real(quad(H, v))
                    nl += 1
                    mn = val if mn is None or val < mn else mn
                    if val < 0:
                        return False, 'line', nl, npl
        return True, mn, nl, npl

    def word_ok(self, H, w):
        if not hermitian(H):
            return False
        for r in self.word_rays(w):
            ok, _ = psd_on_plane(H, self.ray(*r))
            if not ok:
                return False
        return True


def find_pair(pairs, u, v):
    hits = [c for c in pairs if (tuple(c['pair'][0]), tuple(c['pair'][1])) in ((u, v), (v, u))]
    return hits


def check_anticlique_W(chk, cert, log):
    words = [tuple(w) for w in cert['words']]
    res = {'n_words': len(words), 'distinct': len(set(words)) == len(words), 'pairs': []}
    allok = res['distinct']
    for u, v in itertools.combinations(words, 2):
        hits = find_pair(cert['pairs'], u, v)
        if not hits:
            res['pairs'].append({'pair': [u, v], 'ok': False, 'why': 'missing'})
            allok = False
            continue
        c = hits[0]
        Hp = parse_mat(c['H_pair'])
        okp, mn, nl, npl = chk.pair_ok(Hp, list(c['pair'][0]), list(c['pair'][1]))
        Ws = [tuple(w) for w in c.get('words', [])]
        Hs = [parse_mat(H) for H in c.get('H', [])]
        okn = len(Ws) == len(Hs)
        okw = okn and all(chk.word_ok(H, list(w)) for w, H in zip(Ws, Hs))
        M = mneg(msum([Hp] + Hs))
        okd, piv, cp = posdef(M)
        ok = okp and okw and okd
        allok = allok and ok
        res['pairs'].append({'pair': [u, v], 'ok': ok, 'pair_sep_ok': okp, 'n_lines': nl, 'n_planes': npl,
                             'n_word_mats': len(Hs), 'counts_match': okn, 'word_mats_ok': okw, 'neg_sum_PD': okd,
                             'pivots_float': [float(p) for p in piv], 'charpoly_float': [float(x) for x in cp],
                             'min_line_value_float': None if mn is None else float(mn)})
        log('  pairW %s-%s: %s (sep %s, %d word mats ok=%s, PD=%s, pivots %s)' % (
            u, v, 'OK' if ok else 'FAIL', okp, len(Hs), okw, okd, ['%.3g' % float(p) for p in piv]))
    res['ok'] = allok
    return res


def check_anticlique_G(chk, words, pairs, G, log, tag):
    words = [tuple(w) for w in words]
    ok_all = len(set(words)) == len(words)
    vals = []
    for u, v in itertools.combinations(words, 2):
        hits = find_pair(pairs, u, v)
        if not hits:
            log('  %s: missing pair %s %s' % (tag, u, v))
            return False, vals
        c = hits[0]
        if c.get('H'):
            log('  %s: unexpected word matrices' % tag)
            return False, vals
        Hp = parse_mat(c['H_pair'])
        okp, mn, nl, npl = chk.pair_ok(Hp, list(c['pair'][0]), list(c['pair'][1]))
        t = trace_prod(Hp, G)
        vals.append(float(t))
        if not (okp and t < 0):
            log('  %s: pair %s %s FAILED (sep %s, tr(HG) = %s)' % (tag, u, v, okp, t))
            ok_all = False
    return ok_all, vals


def main():
    t0 = time.time()
    logf = open(os.path.join(HERE, 'exact_check.log'), 'w')

    def log(s):
        print(s, flush=True)
        logf.write(s + '\n')
        logf.flush()

    seeds = json.load(open(SEEDS))
    cfg = {c['name']: c for c in json.load(open(CFG))}
    out = {'target': TARGET}
    certs = {k: json.load(open(p)) for k, p in CERTS.items()}
    # all three certs must describe the same configuration
    ref = certs['pairsW']
    for k, c in certs.items():
        for f in ('seed', 'gen', 'm', 'seed_columns_Zomega'):
            assert c[f] == ref[f], (k, f)
    cols = [[(Fr(p), Fr(q)) for p, q in col] for col in ref['seed_columns_Zomega']]
    # seed identification against the float seed matrix (columns)
    S = seeds[ref['seed']]
    Of = [[complex(*z) for z in row] for row in S['matrix']]
    seed_ok = all(float_prop(cols[j], [Of[i][j] for i in range(3)]) for j in range(3))
    log('seed %d columns proportional to float seed columns: %s' % (ref['seed'], seed_ok))
    bases, distinct, elems = build_config(cols, ref['gen'])
    log('subgroup elements %s; %d bases, %d distinct' % (elems, len(bases), len(distinct)))
    cb = check_bases(bases)
    orth_ok = all(v[0] for v in cb.values())
    norms = sorted({str(n) for v in cb.values() for n in v[1]})
    log('orthogonality within bases: %s; squared norms %s' % (orth_ok, norms))
    # match against round one's float configuration of the target
    al = cfg[TARGET]['alice']
    match = len(al) == len(bases) and all(
        float_prop(bases[x][o], [complex(*z) for z in al[x][o]]) for x in range(len(bases)) for o in range(3))
    log('exact configuration matches round-one cfg_eis.json %s ray-by-ray: %s' % (TARGET, match))
    # rays pairwise non-parallel across settings?
    coinc = [(x, o, y, p) for x, y in itertools.combinations(range(len(bases)), 2) for o in range(3) for p in range(3)
             if parallel(bases[x][o], bases[y][p])]
    log('coincident rays across settings: %s' % coinc)
    out['config'] = {'seed': ref['seed'], 'gen': ref['gen'], 'elements': elems, 'n_bases': len(bases),
                     'n_distinct': len(distinct), 'orthogonal': orth_ok, 'sq_norms': norms,
                     'seed_float_match': seed_ok, 'cfg_eis_match': match, 'coincident_rays': coinc}
    chk = Checker(bases)

    # ---- pairsW
    log('== pairsW (every state)')
    rW = check_anticlique_W(chk, certs['pairsW'], log)
    log('pairsW: %d words, all 28 pairs certified: %s' % (rW['n_words'], rW['ok']))
    out['pairsW'] = rW

    # ---- pairsI
    log('== pairsI (G = I/3)')
    I3 = [[(Fr(1, 3), Fr(0)) if i == j else ZERO for j in range(3)] for i in range(3)]
    cI = certs['pairsI']
    okI, valsI = check_anticlique_G(chk, cI['words'], cI['pairs'], I3, log, 'pairsI')
    log('pairsI: %d words, all pairs certified at I/3: %s (max tr(H)/3 = %.4g)' % (len(cI['words']), okI, max(valsI)))
    out['pairsI'] = {'n_words': len(cI['words']), 'ok': okI, 'max_trHG': max(valsI)}

    # ---- pointsG
    log('== pointsG')
    pts = []
    Gseen = {}
    for P in certs['pointsG']['points']:
        G = parse_mat(P['G'])
        herm = hermitian(G)
        trG = real(add(add(G[0][0], G[1][1]), G[2][2]))
        okpsd, cp = psd(G)
        okpd, _, _ = posdef(G)
        key = json.dumps(P['G'])
        dup = Gseen.get(key)
        Gseen.setdefault(key, P['label'])
        rec = {'label': P['label'], 'hermitian': herm, 'trace': str(trG), 'psd': okpsd, 'pd': okpd,
               'duplicate_of': dup, 'claimed_lb': P.get('lower_bound_settings'),
               'is_I3': G == I3}
        if P.get('lower_bound_settings') is not None:
            ok, vals = check_anticlique_G(chk, P['words'], P['pairs'], G, log, P['label'])
            rec.update({'n_words': len(P['words']), 'certified': ok and herm and trG == 1 and okpsd,
                        'max_trHG': max(vals) if vals else None,
                        'consistent_with_claim': len(P['words']) == P['lower_bound_settings']})
        else:
            rec.update({'n_words': 0, 'certified': False})
        pts.append(rec)
        log('  point %-18s herm %s tr %s psd %s pd %s dup %s I/3 %s -> certified %s (%s words)' % (
            P['label'], herm, trG, okpsd, okpd, dup, rec['is_I3'], rec['certified'], rec['n_words']))
    ncert = sum(r['certified'] for r in pts)
    ndist = len({json.dumps(P['G']) for P, r in zip(certs['pointsG']['points'], pts) if r['certified']})
    nI3 = sum(1 for r in pts if r['certified'] and r['is_I3'])
    log('pointsG: %d points, %d certified (each >= its word count), %d distinct certified matrices, %d of them equal I/3' % (
        len(pts), ncert, ndist, nI3))
    out['pointsG'] = {'points': pts, 'n_points': len(pts), 'n_certified': ncert, 'n_distinct_certified': ndist,
                      'n_certified_equal_I3': nI3,
                      'min_words_certified': min(r['n_words'] for r in pts if r['certified'])}
    out['time_s'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'exact_check.json'), 'w'), indent=1, default=str)
    log('done in %.1f s' % out['time_s'])


if __name__ == '__main__':
    main()
