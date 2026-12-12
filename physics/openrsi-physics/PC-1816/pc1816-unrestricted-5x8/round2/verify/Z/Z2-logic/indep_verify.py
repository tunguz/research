#!/usr/bin/env python3
"""Independent EXACT re-check (skeptic Z2, logic lens) of the pairW anticlique
certificates for classes 152, 157, 098 of track Z.  Shares no code with the
track: own arithmetic in Q(omega) in the basis (1, omega), omega^2 = -1 - omega;
own configuration rebuild; own PSD tests (2x2 compression onto an explicit
basis of a^perp instead of 3x3 minors of Q H Q; characteristic-polynomial
coefficients instead of Sylvester leading minors).

Mathematical content re-derived here (steered convention, rays a):
  * one Bob setting excludes words w1 and w2 at marginal G  ==>
      G in K(w1,w2) = sum_{a in w1, b in w2} PSD(a^perp cap b^perp)
    (each nonzero effect annihilates a ray of w1 and a ray of w2; F a = 0 for
    F >= 0 with a^dag F a = 0, so range(F) is inside a^perp cap b^perp, which is
    the plane a^perp if a ~ b and the line spanned by v with a^dag v = b^dag v = 0
    otherwise);
  * word w excludable at G  ==>  G in K(w) = sum_{a in w} PSD(a^perp);
  * H_pair >= 0 on K(w1,w2), H_j >= 0 on K(w_j), -(H_pair + sum H_j) > 0
    ==> no nonzero G >= 0 lies in K(w1,w2) and in every K(w_j).
A perfect game needs G in K(w) for EVERY word, so each Bob setting excludes at
most one word of a pairwise-certified set: #Bob settings >= #words.

Also checks: the exact configuration matches the floats of the named
configuration in attack/povm/families/data/cfg_eis.json (as a set of bases,
each a set of rays; directly or after global complex conjugation), and the
other members of each class are exact monomial images of the representative.
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

PC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CERTS = {
    152: PC + '/round2/phasecopy/certs/pairsW_c152.json',
    157: PC + '/round2/phasecopy/certs/pairsW_c157.json',
    98: PC + '/round2/phasecopy/certs/pairsW_c098.json',
}
CFG = PC + '/attack/povm/families/data/cfg_eis.json'
SEEDS = PC + '/attack/povm/families/data/seeds_eis21.json'


class E:
    """p + q*omega, omega = exp(2 pi i/3), omega^2 = -1 - omega."""
    __slots__ = ('p', 'q')

    def __init__(self, p, q=0):
        self.p = Fr(p)
        self.q = Fr(q)

    def __add__(s, o):
        return E(s.p + o.p, s.q + o.q)

    def __sub__(s, o):
        return E(s.p - o.p, s.q - o.q)

    def __neg__(s):
        return E(-s.p, -s.q)

    def __mul__(s, o):
        return E(s.p * o.p - s.q * o.q, s.p * o.q + s.q * o.p - s.q * o.q)

    def conj(s):
        # conj(omega) = omega^2 = -1 - omega
        return E(s.p - s.q, -s.q)

    def iszero(s):
        return s.p == 0 and s.q == 0

    def __eq__(s, o):
        return s.p == o.p and s.q == o.q

    def re(s):
        if s.q != 0:
            raise ValueError('not real: %s' % (s,))
        return s.p

    def c(s):
        return complex(float(s.p) - float(s.q) / 2, float(s.q) * (3 ** 0.5) / 2)

    def __repr__(s):
        return '(%s + %s w)' % (s.p, s.q)


ZERO, ONE = E(0), E(1)
W = E(0, 1)
# z = exp(i pi/3) = -omega^2 = 1 + omega ; powers computed by multiplication
Z = E(1, 1)
ZPOW = [ONE]
for _ in range(5):
    ZPOW.append(ZPOW[-1] * Z)
assert (ZPOW[-1] * Z) == ONE and not any(ZPOW[k] == ONE for k in range(1, 6))
assert ZPOW[2] == W


def parse(z):
    return E(Fr(z[0]), Fr(z[1]))


def pmat(H):
    return [[parse(z) for z in row] for row in H]


def herm(H):
    return all(H[i][j] == H[j][i].conj() for i in range(3) for j in range(3))


def hdot(x, y):
    s = ZERO
    for a, b in zip(x, y):
        s = s + a.conj() * b
    return s


def form(H, x, y):
    """x^dag H y"""
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = s + x[i].conj() * H[i][j] * y[j]
    return s


def parallel(a, b):
    return all((a[i] * b[j] - a[j] * b[i]).iszero() for i in range(3) for j in range(3))


def perp_basis(a):
    """two linearly independent vectors spanning a^perp = {v: a^dag v = 0}"""
    k = next(i for i in range(3) if not a[i].iszero())
    out = []
    for i in range(3):
        if i == k:
            continue
        v = [ZERO] * 3
        v[i] = a[k].conj()
        v[k] = -a[i].conj()
        out.append(v)
    for v in out:
        assert hdot(a, v).iszero()
    return out


def psd2(C):
    """2x2 Hermitian PSD test"""
    c00, c11 = C[0][0].re(), C[1][1].re()
    det = (C[0][0] * C[1][1] - C[0][1] * C[1][0]).re()
    return c00 >= 0 and c11 >= 0 and det >= 0


def psd_on_plane(H, a):
    P = perp_basis(a)
    C = [[form(H, P[i], P[j]) for j in range(2)] for i in range(2)]
    return psd2(C)


def line(a, b):
    """v spanning a^perp cap b^perp (a, b not parallel)"""
    ca = [t.conj() for t in a]
    cb = [t.conj() for t in b]
    v = [ca[1] * cb[2] - ca[2] * cb[1], ca[2] * cb[0] - ca[0] * cb[2], ca[0] * cb[1] - ca[1] * cb[0]]
    assert not all(t.iszero() for t in v)
    assert hdot(a, v).iszero() and hdot(b, v).iszero()
    return v


def charpoly_pd(S):
    """S Hermitian 3x3: PD iff tr, sum of principal 2-minors, det all > 0"""
    assert herm(S)
    c1 = (S[0][0] + S[1][1] + S[2][2]).re()
    c2 = ZERO
    for i, j in ((0, 1), (0, 2), (1, 2)):
        c2 = c2 + S[i][i] * S[j][j] - S[i][j] * S[j][i]
    c2 = c2.re()
    d = (S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1])
         - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0])
         + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0])).re()
    return c1 > 0 and c2 > 0 and d > 0, (c1, c2, d)


def build_config(cols_pq, gen):
    """standard basis, then diag(1, z^e1, z^e2) O over the cyclic subgroup
    <(a, b)> of Z6 x Z6, distinct bases only (as sets of rays)."""
    O = [[parse(t) for t in col] for col in cols_pq]       # O[j] = column j
    for j in range(3):
        assert not hdot(O[j], O[j]).iszero()
        for k in range(j + 1, 3):
            assert hdot(O[j], O[k]).iszero()
    a, b = gen
    sub = []
    e = (0, 0)
    while True:
        if e not in sub:
            sub.append(e)
        e = ((e[0] + a) % 6, (e[1] + b) % 6)
        if e == (0, 0):
            break
    sub.sort()
    std = [[ONE if i == k else ZERO for i in range(3)] for k in range(3)]
    cand = [std] + [[[ONE * c[0], ZPOW[e1] * c[1], ZPOW[e2] * c[2]] for c in O] for (e1, e2) in sub]
    bases = []
    for B in cand:
        dup = False
        for C in bases:
            if all(any(parallel(u, v) for v in C) for u in B):
                dup = True
                break
        if not dup:
            bases.append(B)
    for B in bases:
        for i in range(3):
            for j in range(i + 1, 3):
                assert hdot(B[i], B[j]).iszero()
    return bases, sub


def float_match(bases, alice, conj=False, tol=1e-9):
    """each exact basis matches a distinct float basis as a set of rays"""
    import cmath  # noqa
    fb = []
    for B in alice:
        vs = []
        for v in B:
            z = [complex(*t) for t in v]
            if conj:
                z = [t.conjugate() for t in z]
            vs.append(z)
        fb.append(vs)

    def same(u, v):
        ip = sum(x.conjugate() * y for x, y in zip(u, v))
        nu = sum(abs(x) ** 2 for x in u) ** 0.5
        nv = sum(abs(x) ** 2 for x in v) ** 0.5
        return abs(abs(ip) - nu * nv) < tol * nu * nv

    # distinct float bases
    fd = []
    for B in fb:
        if not any(all(any(same(u, v) for v in C) for u in B) for C in fd):
            fd.append(B)
    if len(fd) != len(bases):
        return False, len(fd)
    used = set()
    for B in bases:
        Bc = [[t.c() for t in u] for u in B]
        hit = None
        for k, C in enumerate(fd):
            if k in used:
                continue
            if all(any(same(u, v) for v in C) for u in Bc):
                hit = k
                break
        if hit is None:
            return False, len(fd)
        used.add(hit)
    return True, len(fd)


def word_rays(bases, w):
    assert len(w) == len(bases), 'word length'
    assert all(o in (0, 1, 2) for o in w), 'word entry'
    return [bases[x][o] for x, o in enumerate(w)]


def pair_ok(bases, w1, w2, H):
    """H >= 0 on K(w1, w2); returns (ok, n_planes, n_lines)"""
    R1, R2 = word_rays(bases, w1), word_rays(bases, w2)
    npl = nli = 0
    for a in R1:
        for b in R2:
            if parallel(a, b):
                npl += 1
                if not psd_on_plane(H, a):
                    return False, npl, nli
            else:
                nli += 1
                v = line(a, b)
                if form(H, v, v).re() < 0:
                    return False, npl, nli
    return True, npl, nli


def word_ok(bases, w, H):
    return all(psd_on_plane(H, a) for a in word_rays(bases, w))


def main():
    cfg = {c['name']: c for c in json.load(open(CFG))}
    seeds = json.load(open(SEEDS))
    classes = json.load(open(PC + '/round2/phasecopy/data/z6c_classes.json'))
    report = {}
    allok = True
    for cl, path in CERTS.items():
        cert = json.load(open(path))
        rec = {'file': path, 'name': cert['name'], 'kind': cert['kind']}
        assert cert['kind'] == 'pairW'
        bases, sub = build_config(cert['seed_columns_Zomega'], cert['gen'])
        rec['m'] = len(bases)
        rec['subgroup'] = sub
        assert len(bases) == cert['m'] == 7
        # identification of the seed: exact columns vs float seed matrix
        S = seeds[cert['seed']]
        Of = [[complex(*z) for z in row] for row in S['matrix']]
        for j, col in enumerate(cert['seed_columns_Zomega']):
            ce = [parse(t).c() for t in col]
            cf = [Of[i][j] for i in range(3)]
            ip = sum(x.conjugate() * y for x, y in zip(cf, ce))
            nf = sum(abs(x) ** 2 for x in cf) ** 0.5
            ne = sum(abs(x) ** 2 for x in ce) ** 0.5
            assert abs(abs(ip) - nf * ne) < 1e-9 * nf * ne, 'seed column'
        # match against the stored float configuration of the named config
        cname = cert['name'] + '_o6'
        cls = classes[cl]
        assert cls['rep'] == cname, (cls['rep'], cname)
        okd, nfd = float_match(bases, cfg[cname]['alice'])
        okc, _ = float_match(bases, cfg[cname]['alice'], conj=True)
        rec['float_match_direct'] = okd
        rec['float_match_conj'] = okc
        rec['n_float_distinct_bases'] = nfd
        # other class members: exact rebuild from same seed and their generator,
        # and float match of the class map (numerically)
        mem = {}
        for nm in cls['members']:
            ab = nm.split(':')[1].split('_')[1]
            g2 = (int(ab[0]), int(ab[1]))
            b2, _ = build_config(cert['seed_columns_Zomega'], g2)
            okm, _ = float_match(b2, cfg[nm]['alice'])
            mp = cls['maps'][nm]
            # exact monomial check: member bases = P diag(phases) applied to rep bases
            exact_equiv = None
            if mp == 'identity':
                exact_equiv = (g2 == tuple(cert['gen']))
            else:
                # phases given as floats (radians) -> sixth roots of unity
                import math
                ks = []
                for ph in mp['phases']:
                    k = round(ph / (math.pi / 3)) % 6
                    assert abs(((ph / (math.pi / 3)) - round(ph / (math.pi / 3)))) < 1e-9
                    ks.append(k)
                perm = mp['perm']
                assert not mp['conj']

                def apply(u):
                    # try both conventions for the permutation
                    return u
                found = False
                for conv in ('new_i=old_perm[i]', 'new_perm[i]=old_i'):
                    img = []
                    for B in bases:
                        Bi = []
                        for u in B:
                            v = [None] * 3
                            for i in range(3):
                                if conv == 'new_i=old_perm[i]':
                                    v[i] = ZPOW[ks[i]] * u[perm[i]]
                                else:
                                    v[perm[i]] = ZPOW[ks[i]] * u[i]
                            Bi.append(v)
                        img.append(Bi)
                    ok_all = len(img) == len(b2) and all(
                        any(all(any(parallel(u, v) for v in C) for u in B) for C in b2) for B in img)
                    if ok_all:
                        found = conv
                        break
                exact_equiv = found
            mem[nm] = {'gen': g2, 'm': len(b2), 'float_match': okm, 'exact_monomial_equiv_to_rep': exact_equiv}
        rec['members'] = mem
        # anticlique
        words = [tuple(w) for w in cert['words']]
        assert len(set(words)) == len(words), 'duplicate words'
        for w in words:
            word_rays(bases, w)
        pairs = {}
        for c in cert['pairs']:
            key = frozenset([tuple(c['pair'][0]), tuple(c['pair'][1])])
            assert len(key) == 2
            pairs.setdefault(key, []).append(c)
        n_ok = 0
        details = []
        for u, v in itertools.combinations(words, 2):
            cs = pairs.get(frozenset([u, v]), [])
            if not cs:
                details.append({'pair': [u, v], 'ok': False, 'why': 'missing'})
                continue
            c = cs[0]
            Hp = pmat(c['H_pair'])
            assert herm(Hp), 'H_pair not Hermitian'
            okp, npl, nli = pair_ok(bases, c['pair'][0], c['pair'][1], Hp)
            Hs = [pmat(H) for H in c['H']]
            ws = [tuple(w) for w in c['words']]
            assert len(Hs) == len(ws), 'H/words length mismatch'
            okw = True
            for w, H in zip(ws, Hs):
                assert herm(H)
                if not word_ok(bases, w, H):
                    okw = False
                    break
            Ssum = [[ZERO] * 3 for _ in range(3)]
            for M in [Hp] + Hs:
                Ssum = [[Ssum[i][j] - M[i][j] for j in range(3)] for i in range(3)]
            okpd, coeffs = charpoly_pd(Ssum)
            ok = okp and okw and okpd
            n_ok += ok
            details.append({'pair': [list(u), list(v)], 'ok': ok, 'pair_planes': npl, 'pair_lines': nli,
                            'n_word_matrices': len(Hs), 'pd_coeffs_float': [float(x) for x in coeffs],
                            'word_in_anticlique': [w in words for w in ws].count(True)})
        rec['n_words'] = len(words)
        rec['n_pairs_needed'] = len(words) * (len(words) - 1) // 2
        rec['n_pairs_ok'] = n_ok
        rec['lower_bound'] = len(words) if n_ok == rec['n_pairs_needed'] else None
        rec['claimed_bound'] = cert['lower_bound_settings']
        rec['min_pd_coeff'] = min(min(d['pd_coeffs_float']) for d in details if 'pd_coeffs_float' in d)
        rec['pairs'] = details
        ok_all = (rec['lower_bound'] == rec['claimed_bound'] and (okd or okc)
                  and all(m['float_match'] and m['exact_monomial_equiv_to_rep'] for m in mem.values()))
        rec['ALL_OK'] = ok_all
        allok &= ok_all
        print('class %3d %-18s m=%d words=%d pairs ok %d/%d bound %s (claimed %d) float match direct=%s conj=%s '
              'members=%s min PD coeff %.3g  -> %s' % (
                  cl, cert['name'], len(bases), len(words), n_ok, rec['n_pairs_needed'], rec['lower_bound'],
                  cert['lower_bound_settings'], okd, okc,
                  {k: (m['float_match'], m['exact_monomial_equiv_to_rep']) for k, m in mem.items()},
                  rec['min_pd_coeff'], 'OK' if ok_all else 'FAIL'), flush=True)
        report[str(cl)] = rec
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'indep_verify.json')
    json.dump(report, open(out, 'w'), indent=1, default=str)
    print('ALL OK' if allok else 'SOME FAILURE')
    return allok


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
