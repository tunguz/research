#!/usr/bin/env python3
"""Independent exact re-check of claim Z2 (track Z, round two).

Claim: classes 152 (eis21_23:Z6c_13_o6), 157 (eis21_23:Z6c_25_o6) and 98
(eis19_16:Z6c_15_o6) need >= 9, >= 8, >= 8 Bob settings at every state.

Written from scratch; it shares no code with the track (it only READS the
track's certificate JSON files, the seed file and the stored float
configurations).

Arithmetic: Q(omega) in the omega-basis, x + y*omega with omega^2 = -1 - omega
(the track uses the basis a + b*sqrt(-3)).  All tests are exact (Fractions).

Mathematical content re-checked (steered convention; the conjugation
convention does not matter because complex conjugation of the whole
configuration preserves every statement):
  * word w excludable at G  <=>  G in sum_{a in w} PSD(a-perp).
    A Hermitian H_j that is >= 0 on a-perp for every ray a of w_j therefore has
    tr(H_j G) >= 0 whenever w_j is excludable at G.
  * one Bob setting excludes both w1 and w2 at G <=> G is a sum of rank-one
    terms v v^dag with v orthogonal to a ray a of w1 and a ray b of w2:
    v ~ conj(a) x conj(b) if a, b are different rays, v in a-perp if a = b.
    A Hermitian H_pair with v^dag H v >= 0 on all those lines and H >= 0 on
    a-perp for common rays has tr(H_pair G) >= 0 on that cone.
  * if N = -(H_pair + sum_j H_j) is positive definite then tr((H_pair +
    sum H_j) G) < 0 for every PSD G != 0: so wherever all w_j are excludable
    (in particular at the marginal of any perfect strategy) the pair is not
    jointly excludable.
Methods (deliberately different from the track's checker):
  * PSD on a-perp: explicit basis {v1, v2} of a-perp, 2x2 compression
    B^dag H B, test diagonal >= 0 and determinant >= 0.
  * pair lines: v = conj(a) x conj(b), with a^dag v = b^dag v = 0 asserted.
  * same ray: |a^dag b|^2 == |a|^2 |b|^2 (Cauchy-Schwarz equality),
    cross-checked against v == 0.
  * positive definiteness: elementary symmetric functions e1, e2, e3 of the
    eigenvalues (trace, sum of principal 2x2 minors, determinant) all > 0.
  * len(H) == len(words) is enforced for every pair certificate.
"""
import cmath
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CERTDIR = os.path.join(ROOT, 'round2', 'phasecopy', 'certs')
SEEDS = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'seeds_eis21.json')
CFG = os.path.join(ROOT, 'attack', 'povm', 'families', 'data', 'cfg_eis.json')
OUT = os.path.dirname(os.path.abspath(__file__))

OMEGA_C = complex(-0.5, math.sqrt(3) / 2)


class Q:
    """x + y*omega, omega^2 = -1 - omega."""
    __slots__ = ('x', 'y')

    def __init__(self, x, y=0):
        self.x = x if isinstance(x, Fr) else Fr(x)
        self.y = y if isinstance(y, Fr) else Fr(y)

    def __add__(self, o):
        return Q(self.x + o.x, self.y + o.y)

    def __sub__(self, o):
        return Q(self.x - o.x, self.y - o.y)

    def __neg__(self):
        return Q(-self.x, -self.y)

    def __mul__(self, o):
        yy = self.y * o.y
        return Q(self.x * o.x - yy, self.x * o.y + self.y * o.x - yy)

    def cj(self):
        # conj(omega) = omega^2 = -1 - omega
        return Q(self.x - self.y, -self.y)

    def iszero(self):
        return self.x == 0 and self.y == 0

    def __eq__(self, o):
        return self.x == o.x and self.y == o.y

    def re(self):
        if self.y != 0:
            raise ValueError('not real: %s + %s w' % (self.x, self.y))
        return self.x

    def c(self):
        return float(self.x) + float(self.y) * OMEGA_C


ZERO = Q(0)
ONE = Q(1)


def parse(z):
    return Q(Fr(z[0]), Fr(z[1]))


def parse_mat(H):
    M = [[parse(z) for z in row] for row in H]
    assert len(M) == 3 and all(len(r) == 3 for r in M)
    return M


def ip(u, v):
    """u^dag v"""
    s = ZERO
    for a, b in zip(u, v):
        s = s + a.cj() * b
    return s


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def same_ray(u, v):
    lhs = ip(u, v)
    lhs = (lhs * lhs.cj()).re()
    r = (ip(u, u).re() * ip(v, v).re())
    return lhs == r


def is_herm(H):
    return all(H[i][j] == H[j][i].cj() for i in range(3) for j in range(3))


def quad(H, v):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = s + v[i].cj() * H[i][j] * v[j]
    return s.re()


def perp_basis(a):
    """two linearly independent vectors v with a^dag v = 0"""
    ca = [t.cj() for t in a]
    if not a[0].iszero():
        v1 = [-ca[1], ca[0], ZERO]
        v2 = [-ca[2], ZERO, ca[0]]
    else:
        v1 = [ONE, ZERO, ZERO]
        v2 = [ZERO, -ca[2], ca[1]]
    for v in (v1, v2):
        assert ip(a, v).iszero()
    assert not all(t.iszero() for t in cross(v1, v2))
    return v1, v2


def psd_on_perp(H, a):
    v1, v2 = perp_basis(a)
    m11 = quad(H, v1)
    m22 = quad(H, v2)
    m12 = ZERO
    for i in range(3):
        for j in range(3):
            m12 = m12 + v1[i].cj() * H[i][j] * v2[j]
    det = m11 * m22 - (m12 * m12.cj()).re()
    return m11 >= 0 and m22 >= 0 and det >= 0


def posdef(N):
    assert is_herm(N)
    e1 = N[0][0].re() + N[1][1].re() + N[2][2].re()
    e2 = Fr(0)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        e2 += N[i][i].re() * N[j][j].re() - (N[i][j] * N[j][i]).re()
    d = (N[0][0] * (N[1][1] * N[2][2] - N[1][2] * N[2][1])
         - N[0][1] * (N[1][0] * N[2][2] - N[1][2] * N[2][0])
         + N[0][2] * (N[1][0] * N[2][1] - N[1][1] * N[2][0])).re()
    return e1 > 0 and e2 > 0 and d > 0, (e1, e2, d)


# ---------------------------------------------------------------- configuration
def zpow(k):
    z = Q(1, 1)  # 1 + omega = exp(i pi/3)
    r = ONE
    for _ in range(k % 6):
        r = r * z
    return r


def build_config(cols, gen):
    """standard basis, then diag(1, z^e1, z^e2) O for (e1, e2) in the cyclic
    subgroup generated by gen (sorted), repeated bases dropped."""
    a, b = gen
    elems = sorted({((k * a) % 6, (k * b) % 6) for k in range(6)})
    bases = [[[ONE if i == k else ZERO for i in range(3)] for k in range(3)]]
    for e1, e2 in elems:
        d = [ONE, zpow(e1), zpow(e2)]
        bases.append([[d[i] * c[i] for i in range(3)] for c in cols])
    out = []
    for B in bases:
        dup = False
        for C in out:
            if all(any(same_ray(u, v) for v in C) for u in B):
                dup = True
                break
        if not dup:
            out.append(B)
    for B in out:
        for i in range(3):
            assert not ip(B[i], B[i]).iszero()
            for j in range(i + 1, 3):
                assert ip(B[i], B[j]).iszero(), 'basis not orthogonal'
    return out


def to_float_basis(B, conj=False):
    out = []
    for u in B:
        v = [t.c() for t in u]
        if conj:
            v = [x.conjugate() for x in v]
        n = math.sqrt(sum(abs(x) ** 2 for x in v))
        out.append([x / n for x in v])
    return out


def float_cfg(entry):
    out = []
    for B in entry['alice']:
        bb = []
        for u in B:
            v = [complex(*z) for z in u]
            n = math.sqrt(sum(abs(x) ** 2 for x in v))
            bb.append([x / n for x in v])
        out.append(bb)
    return out


def ray_match(u, v, tol=1e-9):
    s = sum(x.conjugate() * y for x, y in zip(u, v))
    return abs(abs(s) - 1) < tol


def basis_match(B, C):
    return all(any(ray_match(u, v) for v in C) for u in B) and all(any(ray_match(v, u) for u in B) for v in C)


def config_match(fA, fB):
    """bijection between bases of two float configurations (as ray sets)"""
    if len(fA) != len(fB):
        return False, None
    perm = []
    used = set()
    for B in fA:
        hit = [k for k, C in enumerate(fB) if k not in used and basis_match(B, C)]
        if len(hit) != 1:
            return False, None
        perm.append(hit[0])
        used.add(hit[0])
    return True, perm


# ---------------------------------------------------------------- certificates
def rays(bases, w):
    assert len(w) == len(bases), 'word length'
    assert all(o in (0, 1, 2) for o in w), 'word entry'
    return [bases[x][o] for x, o in enumerate(w)]


def word_matrix_ok(bases, w, H):
    if not is_herm(H):
        return False
    return all(psd_on_perp(H, a) for a in rays(bases, w))


def pair_matrix_ok(bases, w1, w2, H, stats):
    if not is_herm(H):
        return False
    for a in rays(bases, w1):
        for b in rays(bases, w2):
            v = cross([t.cj() for t in a], [t.cj() for t in b])
            vz = all(t.iszero() for t in v)
            sr = same_ray(a, b)
            assert vz == sr, 'same-ray tests disagree'
            if sr:
                stats['common'] += 1
                if not psd_on_perp(H, a):
                    return False
            else:
                assert ip(a, v).iszero() and ip(b, v).iszero()
                stats['lines'] += 1
                if quad(H, v) < 0:
                    return False
    return True


def check_pair_cert(bases, c, stats):
    w1, w2 = c['pair']
    Hp = parse_mat(c['H_pair'])
    words = c.get('words', [])
    Hs = [parse_mat(H) for H in c.get('H', [])]
    if len(words) != len(Hs):
        return False, 'len(words) != len(H)'
    if not pair_matrix_ok(bases, w1, w2, Hp, stats):
        return False, 'pair matrix fails'
    for w, H in zip(words, Hs):
        if not word_matrix_ok(bases, w, H):
            return False, 'word matrix fails for %s' % (w,)
    N = [[ZERO] * 3 for _ in range(3)]
    for M in [Hp] + Hs:
        N = [[N[i][j] - M[i][j] for j in range(3)] for i in range(3)]
    ok, es = posdef(N)
    if not ok:
        return False, 'N not positive definite %s' % (es,)
    return True, 'min(e1,e2,e3) = %.3e' % float(min(es))


def main():
    t0 = time.time()
    seeds = json.load(open(SEEDS))
    cfgs = {e['name']: e for e in json.load(open(CFG))}
    jobs = [('c152', 'pairsW_c152.json', 'eis21_23:Z6c_13_o6', 9, ['eis21_23:Z6c_23_o6']),
            ('c157', 'pairsW_c157.json', 'eis21_23:Z6c_25_o6', 8, ['eis21_23:Z6c_31_o6']),
            ('c098', 'pairsW_c098.json', 'eis19_16:Z6c_15_o6', 8, [])]
    results = {}
    for tag, fn, cname, claimed, others in jobs:
        res = {'cert_file': os.path.join(CERTDIR, fn), 'config': cname, 'claimed_bound': claimed}
        cert = json.load(open(os.path.join(CERTDIR, fn)))
        assert cert['kind'] == 'pairW'
        cols = [[Q(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
        # (1) seed identification (both orientations reported)
        S = seeds[cert['seed']]['matrix']
        Sf = [[complex(*z) for z in row] for row in S]
        def colmatch(orient):
            ok = True
            for j, col in enumerate(cols):
                ce = [t.c() for t in col]
                cf = [Sf[i][j] for i in range(3)] if orient == 'col' else [Sf[j][i] for i in range(3)]
                s = sum(x.conjugate() * y for x, y in zip(cf, ce))
                nf = math.sqrt(sum(abs(x) ** 2 for x in cf)); ne = math.sqrt(sum(abs(x) ** 2 for x in ce))
                ok = ok and abs(abs(s) - nf * ne) < 1e-9 * nf * ne
            return ok
        res['seed_index'] = cert['seed']
        res['seed_columns_match_float_seed_columns'] = colmatch('col')
        res['seed_columns_match_float_seed_rows'] = colmatch('row')
        # (2) exact configuration, then identification with the stored float configuration
        bases = build_config(cols, tuple(cert['gen']))
        res['m_exact'] = len(bases)
        res['m_cert'] = cert['m']
        assert len(bases) == cert['m'] == 7
        fstored = float_cfg(cfgs[cname])
        ok_plain, perm = config_match([to_float_basis(B) for B in bases], fstored)
        ok_conj, permc = config_match([to_float_basis(B, conj=True) for B in bases], fstored)
        res['exact_equals_stored_config'] = ok_plain
        res['exact_conj_equals_stored_config'] = ok_conj
        res['basis_perm_to_stored'] = perm
        # distinct rays overall (shared rays between bases?)
        allr = [u for B in bases for u in B]
        nshared = sum(1 for u, v in itertools.combinations(allr, 2) if same_ray(u, v))
        res['n_equal_ray_pairs_across_bases'] = nshared
        # (3) certificates
        words = [tuple(w) for w in cert['words']]
        assert len(set(words)) == len(words), 'repeated word'
        for w in words:
            rays(bases, w)
        table = {}
        for c in cert['pairs']:
            k = frozenset([tuple(c['pair'][0]), tuple(c['pair'][1])])
            table.setdefault(k, []).append(c)
        stats = {'common': 0, 'lines': 0}
        pair_res = []
        all_ok = True
        for u, v in itertools.combinations(words, 2):
            cands = table.get(frozenset([u, v]), [])
            if not cands:
                pair_res.append({'pair': [u, v], 'ok': False, 'why': 'missing'})
                all_ok = False
                continue
            okp, why = False, 'no candidate'
            for c in cands:
                okp, why = check_pair_cert(bases, c, stats)
                if okp:
                    break
            pair_res.append({'pair': [list(u), list(v)], 'ok': okp, 'why': why, 'n_word_matrices': len(cands[0].get('H', []))})
            all_ok = all_ok and okp
        res['n_words'] = len(words)
        res['n_pairs_needed'] = len(words) * (len(words) - 1) // 2
        res['n_pairs_ok'] = sum(1 for p in pair_res if p['ok'])
        res['all_pairs_ok'] = all_ok
        res['certified_bound_every_state'] = len(words) if all_ok else None
        res['claimed_bound_matches'] = (all_ok and len(words) == claimed and cert.get('lower_bound_settings') == claimed)
        res['stats'] = stats
        res['pairs'] = pair_res
        # (4) other members of the class: monomial-unitary equivalence (numerical search, exact check)
        res['class_members'] = {}
        for oname in others:
            fo = float_cfg(cfgs[oname])
            found = None
            for conj in (False, True):
                for p in itertools.permutations(range(3)):
                    for ph in itertools.product(range(6), repeat=2):
                        d = [ONE, zpow(ph[0]), zpow(ph[1])]
                        img = []
                        for B in bases:
                            nb = []
                            for u in B:
                                uu = [t.cj() for t in u] if conj else u
                                # (U u)_i = d_i * u_{p[i]}
                                nb.append([d[i] * uu[p[i]] for i in range(3)])
                            img.append(nb)
                        okm, pm = config_match([to_float_basis(B) for B in img], fo)
                        if okm:
                            found = {'perm': list(p), 'phase_exponents_z': [0, ph[0], ph[1]], 'conj': conj,
                                     'basis_perm': pm}
                            break
                    if found:
                        break
                if found:
                    break
            res['class_members'][oname] = found if found else 'NO monomial map with 6th-root phases found'
        results[tag] = res
        print('%s %s: words=%d pairs ok %d/%d, exact==stored %s (conj %s), m=%d, shared-ray pairs=%d, members %s, %.1fs' % (
            tag, cname, len(words), res['n_pairs_ok'], res['n_pairs_needed'], ok_plain, ok_conj, len(bases), nshared,
            {k: (v if isinstance(v, str) else 'map found') for k, v in res['class_members'].items()}, time.time() - t0), flush=True)
        for p in pair_res:
            if not p['ok']:
                print('   FAIL', p, flush=True)
    json.dump(results, open(os.path.join(OUT, 'indep_check_results.json'), 'w'), indent=1, default=str)
    print('total %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
