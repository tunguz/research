#!/usr/bin/env python3
"""Exact W-emptiness certificates for complex Cabello-type configurations whose
rays have coordinates in Z[i] (Gaussian seeds) or Z[omega] (Eisenstein seeds).

Certificate (as in wcert.py, Hermitian version): words w_1..w_r and Hermitian
H_j with entries in Q(tau) (tau = i or omega) such that H_j is PSD on the
complex plane a^perp for every ray a of w_j, and -(sum H_j) is positive
definite.  Then for every G >= 0, G != 0, some w_j is not excludable at G by
any Bob POVM (tr(G H_j) >= 0 for excludable w_j), so no perfect game exists
for any state and any number of Bob settings.

Exact arithmetic: numbers p + q tau with p, q Fractions.
Usage: wcert_complex.py CFGFILE SEEDFILE [names...]
"""
import json
import os
import re
import sys
import warnings
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
warnings.filterwarnings('ignore')


class Q:
    """Element p + q*tau of Q(tau), tau^2 = -1 (gauss) or tau^2 = -1 - tau (eis)."""
    __slots__ = ('p', 'q', 'eis')

    def __init__(self, p, q=0, eis=False):
        self.p = Fraction(p)
        self.q = Fraction(q)
        self.eis = eis

    def __add__(self, o):
        o = o if isinstance(o, Q) else Q(o, 0, self.eis)
        return Q(self.p + o.p, self.q + o.q, self.eis)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.p, -self.q, self.eis)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Q) else Q(o, 0, self.eis)))

    def __mul__(self, o):
        o = o if isinstance(o, Q) else Q(o, 0, self.eis)
        if self.eis:
            return Q(self.p * o.p - self.q * o.q, self.p * o.q + self.q * o.p - self.q * o.q, True)
        return Q(self.p * o.p - self.q * o.q, self.p * o.q + self.q * o.p, False)

    __rmul__ = __mul__

    def conj(self):
        if self.eis:
            return Q(self.p - self.q, -self.q, True)
        return Q(self.p, -self.q, False)

    def is_real(self):
        return self.q == 0

    def __repr__(self):
        return '(%s,%s)' % (self.p, self.q)


def to_Q(z, eis, den):
    """Round complex z to Q(tau) with denominators <= den."""
    if eis:
        q = 2 * z.imag / np.sqrt(3)
        p = z.real + q / 2
    else:
        p, q = z.real, z.imag
    return Q(Fraction(p).limit_denominator(den), Fraction(q).limit_denominator(den), eis)


def ring_elements(n, eis):
    """All ring elements of norm n (small n)."""
    out = []
    L = int(2 * np.sqrt(n)) + 2
    w = np.exp(2j * np.pi / 3)
    for x in range(-L, L + 1):
        for y in range(-L, L + 1):
            nn = x * x - x * y + y * y if eis else x * x + y * y
            if nn == n:
                out.append((x, y, complex(x + y * w) if eis else complex(x, y)))
    return out


def ring_vec(v, eis):
    """Exact Z[tau] vector proportional to the complex ray v (entries checked)."""
    v = np.asarray(v, dtype=complex)
    v = v / np.linalg.norm(v)
    i0 = int(np.argmax(np.abs(v) > 1e-9))
    for k in range(1, 400):
        n0 = k * abs(v[i0]) ** 2
        if abs(n0 - round(n0)) > 1e-7 or round(n0) == 0:
            continue
        for x, y, z in ring_elements(int(round(n0)), eis):
            u = v * (z / v[i0])
            cand = [to_Q(c, eis, 1) for c in u]
            back = np.array([float(c.p) + float(c.q) * (np.exp(2j * np.pi / 3) if eis else 1j) for c in cand])
            if np.allclose(back, u, atol=1e-7):
                return cand
    raise ValueError('not a ring vector: %s' % v)


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def plane(a, eis):
    ac = [x.conj() for x in a]
    for k in range(3):
        e = [Q(int(i == k), 0, eis) for i in range(3)]
        u = cross(ac, e)
        if any(x.p != 0 or x.q != 0 for x in u):
            v = cross(ac, [x.conj() for x in u])
            return u, v
    raise ValueError


def herm_form(H, u, v):
    """u^dag H v."""
    s = Q(0, 0, H[0][0].eis)
    for i in range(3):
        for j in range(3):
            s = s + u[i].conj() * H[i][j] * v[j]
    return s


def psd_on_plane(H, u, v):
    a = herm_form(H, u, u)
    c = herm_form(H, v, v)
    b = herm_form(H, u, v)
    assert a.is_real() and c.is_real()
    det = a * c - b * b.conj()
    assert det.is_real()
    return a.p >= 0 and c.p >= 0 and det.p >= 0


def posdef_herm(M):
    m1 = M[0][0]
    m2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m3 = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
          + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    for x in (m1, m2, m3):
        assert x.is_real()
    return m1.p > 0 and m2.p > 0 and m3.p > 0


def find_cert(rbases, words, eis, cbases):
    import cvxpy as cp
    planes = {}
    for x, B in enumerate(rbases):
        for o, a in enumerate(B):
            planes[(x, o)] = plane(a, eis)
    Hs = [cp.Variable((3, 3), hermitian=True) for _ in words]
    eps = cp.Variable()
    cons = []
    for H, w in zip(Hs, words):
        for x, o in enumerate(w):
            a = np.asarray(cbases[x][o])
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            cons.append(U.conj().T @ H @ U - eps * np.eye(2) >> 0)
        cons += [cp.abs(cp.real(H)) <= 50, cp.abs(cp.imag(H)) <= 50]
    cons.append(-sum(Hs) - np.eye(3) >> 0)
    prob = cp.Problem(cp.Maximize(eps), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate') or eps.value is None or eps.value <= 1e-7:
        return False, {'status': prob.status}
    for den in (10 ** 4, 10 ** 5, 10 ** 6):
        Hr = []
        for H in Hs:
            Hv = (H.value + H.value.conj().T) / 2
            M = [[None] * 3 for _ in range(3)]
            for i in range(3):
                M[i][i] = Q(Fraction(Hv[i, i].real).limit_denominator(den), 0, eis)
                for j in range(i + 1, 3):
                    M[i][j] = to_Q(Hv[i, j], eis, den)
                    M[j][i] = M[i][j].conj()
            Hr.append(M)
        ok = all(psd_on_plane(H, *planes[(x, o)]) for H, w in zip(Hr, words) for x, o in enumerate(w))
        S = [[-sum((H[i][j] for H in Hr), Q(0, 0, eis)) for j in range(3)] for i in range(3)]
        if ok and posdef_herm(S):
            return True, {'eps': float(eps.value), 'den': den, 'words': [list(w) for w in words],
                          'H': [[[[str(z.p), str(z.q)] for z in row] for row in H] for H in Hr]}
    return False, {'status': 'rounding failed', 'eps': float(eps.value)}


def main():
    import fam_common as FC
    import run_eval as RE
    import povm_check as PC
    cfgfile, seedfile = sys.argv[1], sys.argv[2]
    names = set(sys.argv[3:])
    seeds = json.load(open(seedfile))
    cfgs = json.load(open(cfgfile))
    outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'wcert_complex.json')
    out = json.load(open(outp)) if os.path.exists(outp) else {}
    for c in cfgs:
        if names and c['name'] not in names:
            continue
        if c['name'] in out and out[c['name']].get('ok'):
            continue
        eis = c['name'].startswith('eis')
        al = FC.distinct_bases(RE.to_alice(c['alice']))
        C = FC.Config(al)
        cone = PC.Cone(C, None)
        exc = RE.word_excludable(C, cone)
        bad = [C.words[w] for w in range(len(C.words)) if not (exc >> w) & 1]
        if not bad:
            out[c['name']] = {'ok': False, 'reason': 'all words excludable at I'}
            continue
        rb = [[ring_vec(v, eis) for v in B] for B in al]
        ok, cert = find_cert(rb, bad, eis, al)
        if not ok:
            ok, cert = find_cert(rb, list(C.words), eis, al)
        if ok:
            cert['ring_bases'] = [[[[str(z.p), str(z.q)] for z in v] for v in B] for B in rb]
            cert['field'] = 'Q(omega)' if eis else 'Q(i)'
        out[c['name']] = {'ok': ok, **cert}
        print(c['name'], 'm', len(al), 'bad', len(bad), 'cert', ok, cert.get('eps'), cert.get('den'), flush=True)
        json.dump(out, open(outp, 'w'))
    print('certified', sum(1 for v in out.values() if v.get('ok')), 'of', len(out))


if __name__ == '__main__':
    main()
