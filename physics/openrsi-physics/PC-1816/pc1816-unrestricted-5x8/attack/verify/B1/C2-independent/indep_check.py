#!/usr/bin/env python3
"""Independent exact re-check of the P4 core certificates (claim C2).

Written from scratch (does not import or copy the track's checker).  Polynomial arithmetic uses
sympy's sparse polynomial rings over QQ; complex polynomials are (re, im) pairs of real polys in
the nine real coordinates d0 d1 d2 a01 b01 a02 b02 a12 b12 of a Hermitian matrix
X = [[d0, a01+i b01, a02+i b02], [., d1, a12+i b12], [., ., d2]].

Statement checked (relaxation of the steered-basis model): no Hermitian PD K and nonzero vectors
s_{x,i} in C^3 with s_{x,i}^* K s_{x,j} = 0 (i != j) and u^* v = 0 for every core edge (u, v).
(In the model s = Lambda conj(phi), K = G^-1, so these hold; normalisation is irrelevant.)

Coordinates: S = [s_{R,0} s_{R,1} s_{R,2}] for the reference setting R, S^* K S = I.  With
N := S^-1 K S = S^* K^2 S (Hermitian PD), a^* K^m b = a_vec^* N^(m-1) b_vec and K^n v has
coordinates N^n v_vec.  Mode B: X = N.  Mode A: X = N^-1.  Every Hermitian PD X arises.

usage: python indep_check.py CERT_DIR CORES_JSON TAG [out.json]
"""
import glob
import json
import os
import sys
import time
from fractions import Fraction

from sympy import QQ
from sympy.polys.rings import ring

RING, d0, d1, d2, a01, b01, a02, b02, a12, b12 = ring('d0 d1 d2 a01 b01 a02 b02 a12 b12', QQ)
GENS = [d0, d1, d2, a01, b01, a02, b02, a12, b12]
Z = RING(0)
O = RING(1)


class Cp:
    """complex polynomial re + i im (re, im real polys)"""
    __slots__ = ('re', 'im')

    def __init__(self, re, im=None):
        self.re = re
        self.im = Z if im is None else im

    def __add__(self, o):
        return Cp(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return Cp(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return Cp(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return Cp(self.re, -self.im)

    def rmul(self, p):
        return Cp(self.re * p, self.im * p)

    def eq(self, o):
        return self.re == o.re and self.im == o.im

    def is_zero(self):
        return self.re == 0 and self.im == 0


C0 = Cp(Z)
C1 = Cp(O)
Xm = [[Cp(d0), Cp(a01, b01), Cp(a02, b02)],
      [Cp(a01, -b01), Cp(d1), Cp(a12, b12)],
      [Cp(a02, -b02), Cp(a12, -b12), Cp(d2)]]


def mmul(A, B):
    return [[A[r][0] * B[0][c] + A[r][1] * B[1][c] + A[r][2] * B[2][c] for c in range(3)] for r in range(3)]


def mvec(A, v):
    return [A[r][0] * v[0] + A[r][1] * v[1] + A[r][2] * v[2] for r in range(3)]


def ident():
    return [[C1 if r == c else C0 for c in range(3)] for r in range(3)]


def det2(A, r1, r2, c1, c2):
    return A[r1][c1] * A[r2][c2] - A[r1][c2] * A[r2][c1]


# adjugate: adj[i][j] = (-1)^(i+j) * minor(j, i)
ADJ = [[None] * 3 for _ in range(3)]
for i in range(3):
    for j in range(3):
        rows = [r for r in range(3) if r != j]
        cols = [c for c in range(3) if c != i]
        mnr = det2(Xm, rows[0], rows[1], cols[0], cols[1])
        ADJ[i][j] = mnr if (i + j) % 2 == 0 else C0 - mnr
DET = Xm[0][0] * ADJ[0][0] + Xm[0][1] * ADJ[1][0] + Xm[0][2] * ADJ[2][0]
# self-test X * adj(X) = det * I and adj(X) * X = det * I
for P_ in (mmul(Xm, ADJ), mmul(ADJ, Xm)):
    for r in range(3):
        for c in range(3):
            assert P_[r][c].eq(DET if r == c else C0), 'adjugate self-test failed'
assert DET.im == 0
X2 = mmul(Xm, Xm)
A2 = mmul(ADJ, ADJ)


def realpart(c, name):
    assert c.im == 0, f'atom {name} not real'
    return c.re


# Strictly positive atoms for Hermitian PD X (justification):
#  d_i = X_ii > 0; m_ij principal 2x2 minors of X > 0; det X > 0 (Sylvester);
#  q_i = (X^2)_ii = sum_k |X_ik|^2 > 0; n_ij principal minors of X^2 (PD) > 0;
#  p_i = (adj(X)^2)_ii > 0 since adj(X) = det(X) X^-1 is PD so adj(X)^2 is PD.
STRICT = {}
for i in range(3):
    STRICT[f'd{i}'] = realpart(Xm[i][i], f'd{i}')
    STRICT[f'q{i}'] = realpart(X2[i][i], f'q{i}')
    STRICT[f'p{i}'] = realpart(A2[i][i], f'p{i}')
for (i, j) in ((0, 1), (0, 2), (1, 2)):
    STRICT[f'm{i}{j}'] = realpart(det2(Xm, i, j, i, j), f'm{i}{j}')
    STRICT[f'n{i}{j}'] = realpart(det2(X2, i, j, i, j), f'n{i}{j}')
STRICT['det'] = DET.re
# nonnegative atoms: squares of the off-diagonal real coordinates (indices 3..8)
NONNEG = {f'sq{k}': GENS[k] * GENS[k] for k in range(3, 9)}

_powcache = {}


def mpow_B(t):
    """positive multiple of N^t when N = X: X^t (t>=0), adj(X)^(-t) (t<0)."""
    if t == 0:
        return ident()
    if t not in _powcache:
        base = Xm if t > 0 else ADJ
        M = base
        for _ in range(abs(t) - 1):
            M = mmul(M, base)
        _powcache[t] = M
    return _powcache[t]


def K_power(n, mode):
    """coordinate matrix of K^n up to a positive scalar factor."""
    if mode == 'B':      # K acts as N = X
        return mpow_B(n)
    if mode == 'A':      # K acts as N = X^-1, so K^n -> X^-n
        return mpow_B(-n)
    raise ValueError('mode')


def cross_conj(u, w):
    c = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]]
    return [x.conj() for x in c]


def hdot(u, w):
    s = C0
    for k in range(3):
        s = s + u[k].conj() * w[k]
    return s


def to_q(s):
    f = Fraction(s)
    return QQ(f.numerator, f.denominator)


def load_cpoly(lst):
    re = {}
    im = {}
    for item in lst:
        mono = tuple(int(e) for e in item[0])
        assert len(mono) == 9
        r = to_q(item[1])
        i = to_q(item[2]) if len(item) > 2 else QQ(0)
        if r != 0:
            re[mono] = re.get(mono, QQ(0)) + r
        if i != 0:
            im[mono] = im.get(mono, QQ(0)) + i
    return Cp(RING.from_dict(re) if re else Z, RING.from_dict(im) if im else Z)


def load_rpoly(lst):
    c = load_cpoly(lst)
    assert c.im == 0, 'multiplier not real'
    return c.re


def load_vec(lst):
    assert len(lst) == 3
    return [load_cpoly(x) for x in lst]


class Bad(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise Bad(msg)


def V(x):
    return (int(x[0]), int(x[1]))


# ------------------------------------------------------------------ combinatorial facts
# REL(a,b,m): a^* K^m b = 0 (symmetric).  PROP(a,b,k): a = c K^k b with c != 0.
def rels_of(f):
    a, b = V(f['a']), V(f['b'])
    return {(a, b, f['m']), (b, a, f['m'])}


def props_of(f):
    a, b = V(f['a']), V(f['b'])
    return {(a, b, f['k']), (b, a, -f['k'])}


def verify_facts(cert, edge_set):
    P = cert['P']
    facts = {}
    for f in cert['facts']:
        fid = f['id']
        req(fid not in facts, f'duplicate fact {fid}')
        a, b = V(f['a']), V(f['b'])
        for w in (a, b):
            req(0 <= w[0] < P and 0 <= w[1] < 3, f'fact {fid} vertex range')
        for p in f['premises']:
            req(p in facts, f'fact {fid}: premise {p} not established earlier')
        prem = [facts[p] for p in f['premises']]
        rule = f['rule']
        if f['type'] == 'REL':
            m = f['m']
            if rule == 'setting':
                # distinct vectors of one setting are K-orthogonal
                req(a[0] == b[0] and a[1] != b[1] and m == 1, f'fact {fid} bad setting')
            elif rule == 'edge':
                req(frozenset((a, b)) in edge_set and m == 0 and a[0] != b[0], f'fact {fid} not an edge')
            elif rule == 'transfer':
                # a = c K^k y and y^* K^q z = 0  =>  a^* K^(q-k) z = conj(c) y^* K^q z = 0
                req(len(prem) == 2, f'fact {fid} transfer arity')
                P_ = [p for p in prem if p['type'] == 'PROP']
                R_ = [p for p in prem if p['type'] == 'REL']
                req(len(P_) == 1 and len(R_) == 1, f'fact {fid} transfer types')
                ok = False
                for (x, y, k) in props_of(P_[0]):
                    for (y2, z, q) in rels_of(R_[0]):
                        if y2 == y and q - k == m and {x, z} == {a, b} and (x, z) in ((a, b), (b, a)):
                            ok = True
                req(ok, f'fact {fid} transfer mismatch')
            else:
                raise Bad(f'fact {fid}: REL rule {rule} not accepted by this checker')
        elif f['type'] == 'PROP':
            k = f['k']
            if rule == 'perp':
                # K^mm a and K^pp b are both perpendicular (Hermitian) to bb and K^j cc;
                # if bb, K^j cc are independent the perpendicular is a line => a = c K^(pp-mm) b.
                req(len(prem) == 4 and all(p['type'] == 'REL' for p in prem), f'fact {fid} perp premises')
                bb, cc = V(f['pair'][0]), V(f['pair'][1])
                j = f['j']
                avail = set()
                for p in prem:
                    avail |= rels_of(p)
                ok = False
                for (x, y, mm) in avail:
                    if x != a or y != bb:
                        continue
                    if (a, cc, mm + j) not in avail:
                        continue
                    for (x2, y2, pp) in avail:
                        if x2 == b and y2 == bb and (b, cc, pp + j) in avail and k == pp - mm:
                            ok = True
                req(ok, f'fact {fid} perp premises/exponents do not match')
                ind = f['indep']
                # independence of bb and K^j cc from REL(bb, cc, r): if bb = lam K^j cc (lam != 0),
                # bb^* K^r cc = conj(lam) cc^* K^(j+r) cc != 0 (K^(j+r) PD, cc != 0).
                req(ind.get('kind') == 'rel', f'fact {fid}: independence kind {ind.get("kind")} not accepted')
                req(ind['fact'] in facts, f'fact {fid}: independence fact not established')
                r = facts[ind['fact']]
                req(r['type'] == 'REL' and {V(r['a']), V(r['b'])} == {bb, cc} and bb != cc,
                    f'fact {fid}: independence fact mismatch')
            elif rule == 'chain':
                req(len(prem) == 2 and all(p['type'] == 'PROP' for p in prem), f'fact {fid} chain')
                ok = any(x == a and y == y2 and z == b and k1 + k2 == k
                         for (x, y, k1) in props_of(prem[0]) for (y2, z, k2) in props_of(prem[1]))
                ok = ok or any(x == a and y == y2 and z == b and k1 + k2 == k
                               for (x, y, k1) in props_of(prem[1]) for (y2, z, k2) in props_of(prem[0]))
                req(ok, f'fact {fid} chain mismatch')
            elif rule == 'eigen':
                req(len(prem) == 1 and prem[0]['type'] == 'PROP', f'fact {fid} eigen')
                req(V(prem[0]['a']) == V(prem[0]['b']) == a == b and prem[0]['k'] != 0 and k == 1,
                    f'fact {fid} eigen mismatch')
            else:
                raise Bad(f'fact {fid}: PROP rule {rule} not accepted')
        else:
            raise Bad('fact type')
        facts[fid] = f
    return facts


def verify_contradiction(cert, facts):
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        # a = c K^k b and a^* K^m b = 0 => conj(c) b^* K^(m+k) b = 0, impossible.
        p, r = facts[c['prop']], facts[c['rel']]
        req(p['type'] == 'PROP' and r['type'] == 'REL', 'contradiction types')
        req({V(p['a']), V(p['b'])} == {V(r['a']), V(r['b'])}, 'contradiction pair mismatch')
    elif c['rule'] == 'self_orthogonal':
        r = facts[c['fact']]
        req(r['type'] == 'REL' and V(r['a']) == V(r['b']), 'self orthogonality mismatch')
    else:
        raise Bad(f'contradiction rule {c["rule"]} not accepted (no distinct-ray assumption allowed)')


# ------------------------------------------------------------------ algebraic part
def atoms_prod(names, allow_sq):
    p = O
    for nm in names:
        if nm in STRICT:
            p = p * STRICT[nm]
        elif allow_sq and nm in NONNEG:
            p = p * NONNEG[nm]
        else:
            raise Bad(f'atom {nm} not allowed here')
    return p


def subs0(p):
    """phase normalisation: set b01 = b12 = 0."""
    return p.subs([(b01, 0), (b12, 0)])


def verify_algebraic(cert, facts):
    mode = cert.get('mode', 'B')
    req(mode in ('A', 'B'), 'mode')
    Rr = cert['reference']
    Vx = {}
    info = {'mode': mode, 'reference': Rr, 'phase_fix': bool(cert.get('phase_fix'))}
    for e in cert['expressions']:
        v = V(e['v'])
        stored = load_vec(e['expr'])
        g = atoms_prod(e.get('removed', []), allow_sq=False)
        if e['rule'] == 'REF':
            req(v[0] == Rr, 'REF outside reference')
            raw = [C1 if t == v[1] else C0 for t in range(3)]
        elif e['rule'] == 'PROPX':
            f = facts.get(e['prop'])
            req(f is not None and f['type'] == 'PROP', 'PROPX fact')
            w = V(e['w'])
            k = e['k']
            req((v, w, k) in props_of(f), 'PROPX orientation')   # v = c K^k w
            req(w in Vx, 'PROPX source undefined')
            raw = mvec(K_power(k, mode), Vx[w])
        elif e['rule'] == 'CROSS':
            us = []
            req(len(e['rels']) == 2, 'CROSS arity')
            for fid, w, m in zip(e['rels'], e['w'], e['m']):
                f = facts.get(fid)
                w = V(w)
                req(f is not None and f['type'] == 'REL', 'CROSS fact')
                req((v, w, m) in rels_of(f), 'CROSS relation mismatch')  # v^* K^m w = 0
                req(w in Vx and w != v, 'CROSS source')
                us.append(mvec(K_power(m - 1, mode), Vx[w]))  # v_vec ⟂ N^(m-1) w_vec
            raw = cross_conj(us[0], us[1])
        else:
            raise Bad('expression rule')
        for t in range(3):
            req(raw[t].eq(stored[t].rmul(g)), f'expression for {v} does not match ({e["rule"]})')
        Vx[v] = stored
    res = []
    for r in cert['residuals']:
        f = facts.get(r['rel'])
        a, b, m = V(r['a']), V(r['b']), r['m']
        req(f is not None and f['type'] == 'REL' and (a, b, m) in rels_of(f), 'residual relation')
        req(a in Vx and b in Vx, 'residual vertex undefined')
        raw = hdot(Vx[a], mvec(K_power(m - 1, mode), Vx[b]))
        stored = load_cpoly(r['poly'])
        g = atoms_prod(r.get('removed', []), allow_sq=False)
        req(raw.eq(stored.rmul(g)), 'residual mismatch')
        res.append(stored)
    ps = cert['positivstellensatz']
    fix = bool(cert.get('phase_fix'))
    sub = (lambda p: subs0(p)) if fix else (lambda p: p)
    lhs = Z
    for mu in ps['multipliers']:
        rr = res[mu['residual']]
        part = rr.re if mu['part'] == 're' else (rr.im if mu['part'] == 'im' else None)
        req(part is not None, 'part')
        lhs = lhs + sub(load_rpoly(mu['poly'])) * sub(part)
    rhs = Z
    strict_pos = False
    for t in ps['terms']:
        c = to_q(t['coef'])
        req(c >= 0, 'negative coefficient')
        tp = atoms_prod(t['atoms'], allow_sq=True)
        rhs = rhs + sub(tp) * c
        if c > 0 and all(nm in STRICT for nm in t['atoms']):
            strict_pos = True
    req(strict_pos, 'no strictly positive term')
    diff = lhs - rhs
    req(diff == 0, f'identity fails ({len(diff.terms())} terms differ)')
    req(lhs != 0, 'trivial identity')
    info['degree'] = max(sum(mn) for mn in lhs.monoms())
    info['n_terms_identity'] = len(lhs.terms())
    info['n_residuals'] = len(res)
    return info


def main():
    cdir, cores_file, tag = sys.argv[1], sys.argv[2], sys.argv[3]
    out = sys.argv[4] if len(sys.argv) > 4 else None
    cores = json.load(open(cores_file))['cores']
    rows = []
    files = sorted(glob.glob(os.path.join(cdir, f'{tag}_core*.json')))
    for fn in files:
        cert = json.load(open(fn))
        t0 = time.time()
        row = {'file': os.path.basename(fn)}
        try:
            idx = cert['source']['core_index']
            req(cert['source']['tag'] == tag, 'tag')
            row['core'] = idx
            req('relabeling' not in cert, 'relabeling not handled here')
            core_edges = {frozenset((V(u), V(v))) for u, v in cores[idx]}
            cert_edges = {frozenset((V(u), V(v))) for u, v in cert['edges']}
            req(len(cert_edges) == len(cert['edges']), 'duplicate edges in certificate')
            row['edges_equal_core'] = cert_edges == core_edges
            req(cert_edges <= core_edges, 'certificate uses an edge not in the saved core')
            req(cert['assumptions'].get('distinct_rays') is False, 'distinct-ray assumption flagged')
            facts = verify_facts(cert, cert_edges)
            row['method'] = cert['method']
            if cert['method'] == 'combinatorial':
                verify_contradiction(cert, facts)
            elif cert['method'] == 'algebraic':
                row.update(verify_algebraic(cert, facts))
            else:
                raise Bad('method')
            row['ok'] = True
        except (Bad, AssertionError, KeyError, ValueError) as ex:
            row['ok'] = False
            row['error'] = f'{type(ex).__name__}: {ex}'
        row['secs'] = round(time.time() - t0, 2)
        print(json.dumps(row), flush=True)
        rows.append(row)
    n_ok = sum(r['ok'] for r in rows)
    print(f'{n_ok}/{len(rows)} certificates verified', flush=True)
    if out:
        json.dump(rows, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
