#!/usr/bin/env python3
"""Independent EXACT re-check of claim Z4 (pairsI anticlique certificates at
G = I/3) for the PC-1816 round-two track Z.  Standard library only; shares no
code with phasecopy/verify_certs.py.

Arithmetic: Q(w), w = exp(2 pi i/3), elements p + q w (p, q Fractions),
w^2 = -1 - w, conj(p + q w) = (p - q) - q w.   (verify_certs.py uses a + b s,
s = sqrt(-3): a different representation.)

Checks, per pairsI file:
  (a) exact seed columns (from the cert) are orthogonal and proportional to the
      float seed columns of attack/povm/families/data/seeds_eis21.json;
  (b) the configuration std + diag(1, z^e1, z^e2) O, (e1, e2) in <(a, b)>,
      z = e^{i pi/3} = 1 + w, rebuilt exactly; distinct bases counted;
  (c) the rebuilt configuration equals (as a set of bases, rays up to phase,
      tolerance 1e-9) the stored float configuration of the same name in
      cfg_eis.json (direct, or complex-conjugated);
  (d) every pair of anticlique words carries a separator H: Hermitian,
      v^dag H v >= 0 for v = conj(a x b) (a in w1, b in w2, a, b not parallel),
      H >= 0 on a^perp for parallel (common) rays, tested on an explicit
      2-dimensional basis of a^perp (2x2 compression: diagonals and det >= 0),
      tr H < 0;  words distinct and valid.
Per class: every member's stored monomial map (member = diag(e^{i d}) P rep)
is checked EXACTLY (phases multiples of pi/3), so the bound at I/3 transfers.
4-MUB class: exact mutual unbiasedness.
"""
import itertools
import json
import math
import os
import sys
from fractions import Fraction as Fr

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
PC = os.path.join(ROOT, 'round2', 'phasecopy')
DATA = os.path.join(ROOT, 'attack', 'povm', 'families', 'data')
OUT = os.path.dirname(os.path.abspath(__file__))


class E:
    __slots__ = ('p', 'q')

    def __init__(self, p, q=0):
        self.p = Fr(p)
        self.q = Fr(q)

    def __add__(self, o):
        return E(self.p + o.p, self.q + o.q)

    def __sub__(self, o):
        return E(self.p - o.p, self.q - o.q)

    def __neg__(self):
        return E(-self.p, -self.q)

    def __mul__(self, o):
        return E(self.p * o.p - self.q * o.q, self.p * o.q + self.q * o.p - self.q * o.q)

    def cj(self):
        return E(self.p - self.q, -self.q)

    def nz(self):
        return self.p != 0 or self.q != 0

    def eq(self, o):
        return self.p == o.p and self.q == o.q

    def re(self):
        if self.q != 0:
            raise ValueError('not real')
        return self.p

    def cx(self):
        return complex(float(self.p) - float(self.q) / 2, float(self.q) * math.sqrt(3) / 2)


ZERO, ONE = E(0), E(1)
Z = E(1, 1)  # e^{i pi/3}
ZPOW = [ONE]
for _ in range(5):
    ZPOW.append(ZPOW[-1] * Z)
assert (ZPOW[-1] * Z).eq(ONE)


def ip(x, y):  # <x, y> = sum conj(x_i) y_i
    s = ZERO
    for a, b in zip(x, y):
        s = s + a.cj() * b
    return s


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def parallel(a, b):
    return not any(t.nz() for t in cross(a, b))


def quad(H, v):  # v^dag H v
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = s + v[i].cj() * H[i][j] * v[j]
    return s


def perp_basis(a):
    cands = []
    for i in range(3):
        e = [ONE if k == i else ZERO for k in range(3)]
        v = [t.cj() for t in cross(a, e)]
        if any(t.nz() for t in v):
            cands.append(v)
    for u, v in itertools.combinations(cands, 2):
        if not parallel(u, v):
            assert not ip(a, u).nz() and not ip(a, v).nz()
            return u, v
    raise AssertionError('no basis of a-perp')


def psd_on_plane(H, a):
    u, v = perp_basis(a)
    m00 = quad(H, u).re()
    m11 = quad(H, v).re()
    m01 = ZERO
    for i in range(3):
        for j in range(3):
            m01 = m01 + u[i].cj() * H[i][j] * v[j]
    det = Fr(m00 * m11) - (m01 * m01.cj()).re()
    return m00 >= 0 and m11 >= 0 and det >= 0


def parse_mat(H):
    return [[E(Fr(z[0]), Fr(z[1])) for z in row] for row in H]


def hermitian(H):
    return all(H[i][j].eq(H[j][i].cj()) for i in range(3) for j in range(3))


def build(seed_cols, a, b):
    bases = [[[ONE if i == k else ZERO for i in range(3)] for k in range(3)]]
    elems = sorted({((k * a) % 6, (k * b) % 6) for k in range(6)})
    for e1, e2 in elems:
        d = [ONE, ZPOW[e1], ZPOW[e2]]
        bases.append([[d[i] * c[i] for i in range(3)] for c in seed_cols])
    out = []
    for B in bases:
        if not any(all(any(parallel(u, v) for v in C) for u in B) for C in out):
            out.append(B)
    return out


def same_basis_exact(B, C):
    return all(any(parallel(u, v) for v in C) for u in B)


def same_config_exact(A, B):
    if len(A) != len(B):
        return False
    used = [False] * len(B)
    for X in A:
        hit = False
        for j, Y in enumerate(B):
            if not used[j] and same_basis_exact(X, Y):
                used[j] = hit = True
                break
        if not hit:
            return False
    return True


def cnorm(v):
    n = math.sqrt(sum(abs(x) ** 2 for x in v))
    return [x / n for x in v]


def same_config_float(A, B, tol=1e-9):
    def sr(u, v):
        return abs(abs(sum(x.conjugate() * y for x, y in zip(u, v))) - 1) < tol
    if len(A) != len(B):
        return False
    used = [False] * len(B)
    for X in A:
        hit = False
        for j, Y in enumerate(B):
            if not used[j] and all(any(sr(u, v) for v in Y) for u in X):
                used[j] = hit = True
                break
        if not hit:
            return False
    return True


def float_distinct(al, tol=1e-9):
    out = []
    for B in al:
        B = [cnorm(v) for v in B]
        if not any(all(any(abs(abs(sum(x.conjugate() * y for x, y in zip(u, v))) - 1) < tol for v in C) for u in B) for C in out):
            out.append(B)
    return out


def check_pairI(bases, w1, w2, H):
    if not hermitian(H):
        return False, 'not hermitian'
    R1 = [bases[x][o] for x, o in enumerate(w1)]
    R2 = [bases[x][o] for x, o in enumerate(w2)]
    nlines = nplanes = 0
    minval = None
    for a in R1:
        for b in R2:
            if parallel(a, b):
                nplanes += 1
                if not psd_on_plane(H, a):
                    return False, 'plane'
            else:
                nlines += 1
                v = [t.cj() for t in cross(a, b)]
                assert not ip(a, v).nz() and not ip(b, v).nz()
                val = quad(H, v).re()
                if val < 0:
                    return False, 'line'
                minval = val if minval is None else min(minval, val)
    t = (H[0][0] + H[1][1] + H[2][2]).re()
    if not t < 0:
        return False, 'trace'
    return True, {'lines': nlines, 'planes': nplanes, 'trace': float(t)}


def main():
    seeds = json.load(open(os.path.join(DATA, 'seeds_eis21.json')))
    cfg = {c['name']: c for c in json.load(open(os.path.join(DATA, 'cfg_eis.json')))}
    classes = json.load(open(os.path.join(PC, 'data', 'z6c_classes.json')))
    by_rep = {c['rep']: c for c in classes}
    files = sorted(f for f in os.listdir(os.path.join(PC, 'certs')) if f.startswith('pairsI_'))
    report = {'files': {}, 'all_ok': True}
    for fn in files:
        cert = json.load(open(os.path.join(PC, 'certs', fn)))
        rec = {'name': cert['name'], 'm_claimed': cert['m'], 'lb_claimed': cert['lower_bound_settings']}
        si = cert['seed']
        a, b = cert['gen']
        # (a) seed columns
        cols = [[E(Fr(p), Fr(q)) for p, q in c] for c in cert['seed_columns_Zomega']]
        O = [[complex(*z) for z in row] for row in seeds[si]['matrix']]
        ok_seed = True
        for j in range(3):
            ce = cnorm([t.cx() for t in cols[j]])
            cf = cnorm([O[i][j] for i in range(3)])
            ov = abs(sum(x.conjugate() * y for x, y in zip(cf, ce)))
            ok_seed &= abs(ov - 1) < 1e-12
            for k in range(j + 1, 3):
                ok_seed &= not ip(cols[j], cols[k]).nz()
        rec['seed_ok'] = ok_seed
        # name consistency
        sname, var = cert['name'].split(':')
        rec['name_consistent'] = (int(sname.split('_')[1]) == si and seeds[si]['k'] == int(sname[3:].split('_')[0])
                                  and var == 'Z6c_%d%d' % (a, b))
        # (b) exact configuration
        bases = build(cols, a, b)
        rec['m_rebuilt'] = len(bases)
        for B in bases:
            for i in range(3):
                for j in range(i + 1, 3):
                    assert not ip(B[i], B[j]).nz()
        # (c) compare with cfg_eis.json
        order = len({((k * a) % 6, (k * b) % 6) for k in range(6)})
        full = cert['name'] + '_o%d' % order
        rec['cfg_name'] = full
        stored = float_distinct([[[complex(*z) for z in v] for v in B] for B in cfg[full]['alice']])
        mine = [[cnorm([t.cx() for t in v]) for v in B] for B in bases]
        rec['matches_cfg_direct'] = same_config_float(mine, stored)
        rec['matches_cfg_conj'] = same_config_float([[[x.conjugate() for x in v] for v in B] for B in mine], stored)
        # (d) anticlique
        words = [tuple(w) for w in cert['words']]
        valid = all(len(w) == len(bases) and all(o in (0, 1, 2) for o in w) for w in words)
        distinct = len(set(words)) == len(words)
        pairs = {}
        for c in cert['pairs']:
            pairs[(tuple(c['pair'][0]), tuple(c['pair'][1]))] = c
        npair_ok = 0
        fails = []
        stats = []
        for u, v in itertools.combinations(words, 2):
            c = pairs.get((u, v)) or pairs.get((v, u))
            if c is None:
                fails.append([list(u), list(v), 'missing'])
                continue
            if c.get('H') or c.get('words'):
                fails.append([list(u), list(v), 'extra word matrices in pairI'])
                continue
            ok, info = check_pairI(bases, list(c['pair'][0]), list(c['pair'][1]), parse_mat(c['H_pair']))
            if ok:
                npair_ok += 1
                stats.append(info)
            else:
                fails.append([list(u), list(v), info])
        r = len(words)
        rec.update({'words': r, 'words_valid': valid, 'words_distinct': distinct,
                    'pairs_needed': r * (r - 1) // 2, 'pairs_ok': npair_ok, 'fails': fails,
                    'max_planes_in_a_pair': max((s['planes'] for s in stats), default=0),
                    'pairs_with_common_rays': sum(1 for s in stats if s['planes'] > 0)})
        ok_all = (ok_seed and rec['name_consistent'] and len(bases) == cert['m'] and (rec['matches_cfg_direct'] or rec['matches_cfg_conj'])
                  and valid and distinct and npair_ok == r * (r - 1) // 2 and r == cert['lower_bound_settings'])
        # class members: exact monomial maps
        cl = by_rep.get(full)
        rec['class'] = cl['class'] if cl else None
        mem = {}
        if cl:
            for mname, mp in cl['maps'].items():
                s2, v2 = mname.split(':')
                assert int(s2.split('_')[1]) == si
                g = v2.split('_')[1]
                Mb = build(cols, int(g[0]), int(g[1]))
                if mp == 'identity':
                    mem[mname] = same_config_exact(Mb, bases)
                    continue
                P = mp['perm']
                ks = []
                for ph in mp['phases']:
                    k = ph / (math.pi / 3)
                    assert abs(k - round(k)) < 1e-9
                    ks.append(int(round(k)) % 6)
                def T(vv):
                    w = [vv[P[i]] for i in range(3)]
                    if mp['conj']:
                        w = [t.cj() for t in w]
                    return [ZPOW[ks[i]] * w[i] for i in range(3)]
                img = [[T(v) for v in B] for B in bases]
                mem[mname] = same_config_exact(img, Mb)
        rec['members_exact_equiv'] = mem
        rec['all_members_ok'] = all(mem.values()) if mem else None
        ok_all = ok_all and bool(mem) and all(mem.values())
        if cert['m'] == 4:
            # mutual unbiasedness, exact: |<u,v>|^2 = |u|^2 |v|^2 / 3 across bases
            mub = True
            for X, Y in itertools.combinations(bases, 2):
                for u in X:
                    for v in Y:
                        lhs = (ip(u, v) * ip(v, u)).re() * 3
                        rhs = ip(u, u).re() * ip(v, v).re()
                        mub &= (lhs == rhs)
            rec['complete_MUB_set'] = mub and len(bases) == 4
            ok_all = ok_all and rec['complete_MUB_set']
        rec['ok'] = ok_all
        report['all_ok'] &= ok_all
        report['files'][fn] = rec
        print(fn, cert['name'], 'm', len(bases), 'words', r, 'pairs %d/%d' % (npair_ok, r * (r - 1) // 2),
              'cfg', rec['matches_cfg_direct'], rec['matches_cfg_conj'], 'members', mem and all(mem.values()),
              'common-ray pairs', rec['pairs_with_common_rays'], 'OK' if ok_all else 'FAIL', flush=True)
    json.dump(report, open(os.path.join(OUT, 'z4_check.json'), 'w'), indent=1)
    print('ALL OK' if report['all_ok'] else 'SOME FAILED')


if __name__ == '__main__':
    main()
