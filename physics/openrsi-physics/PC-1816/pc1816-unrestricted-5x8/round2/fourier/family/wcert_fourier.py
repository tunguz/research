#!/usr/bin/env python3
"""Exact W-emptiness certificates for the Fourier phase-copy orbits
(std basis + diag(z^e) F, z a 6th or 12th root of unity).

Every ray of these configurations is either a standard basis vector or a flat
vector (zeta^n0, zeta^n1, zeta^n2)/sqrt3 with zeta = exp(2 pi i/12), so all
rays lie in Z[zeta]^3 up to normalisation.

Certificate (as attack/povm/families/wcert_complex.py): words w_1..w_r and
Hermitian H_j with entries in Q(i) (rational real and imaginary parts) such
that H_j is PSD on the plane a^perp for every ray a of w_j, and -(sum_j H_j)
is positive definite.  Then for every G PSD, G != 0, some w_j has
tr(G H_j) < 0, hence w_j is not excludable at G by any Bob POVM (an
excluding setting writes G = sum_x X_x with X_x PSD on a_x^perp, which would
give tr(G H_j) >= 0).  So no perfect game exists at any state with any number
of Bob settings.  The exact check is in verify_wcert_fourier.py (stdlib).

Search: numerical SDP (Clarabel) for H_j, then rounding to Q(i) and an exact
check in Q(zeta12) arithmetic (here and, independently, in the verifier).
Usage: wcert_fourier.py   (reads data/wclass.json, writes data/wcert_fourier.json)
"""
import cmath
import json
import os
import sys
import warnings
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
warnings.filterwarnings('ignore')


# ------------------------------------------------------------ Q(zeta12)
class Z12:
    """a0 + a1 z + a2 z^2 + a3 z^3, z = exp(i pi/6), z^4 = z^2 - 1."""
    __slots__ = ('c',)

    def __init__(self, c):
        self.c = tuple(Fraction(x) for x in c)

    @staticmethod
    def rat(x):
        return Z12((x, 0, 0, 0))

    @staticmethod
    def gauss(x, y):          # x + i y, i = z^3
        return Z12((x, 0, 0, y))

    def __add__(self, o):
        return Z12(tuple(a + b for a, b in zip(self.c, o.c)))

    def __sub__(self, o):
        return Z12(tuple(a - b for a, b in zip(self.c, o.c)))

    def __neg__(self):
        return Z12(tuple(-a for a in self.c))

    def __mul__(self, o):
        p = [Fraction(0)] * 7
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    if b:
                        p[i + j] += a * b
        # z^6 = -1, z^5 = z^3 - z, z^4 = z^2 - 1
        c0 = p[0] - p[4] - p[6]
        c1 = p[1] - p[5]
        c2 = p[2] + p[4]
        c3 = p[3] + p[5]
        return Z12((c0, c1, c2, c3))

    def conj(self):
        a0, a1, a2, a3 = self.c
        return Z12((a0 + a2, a1, -a2, -a1 - a3))

    def is_zero(self):
        return all(x == 0 for x in self.c)

    def is_real(self):
        return self.c[2] == 0 and 2 * self.c[3] == -self.c[1]

    def sign(self):
        """Exact sign of a real element a0 + (a1/2) sqrt3."""
        assert self.is_real()
        a, b = self.c[0], self.c[1] / 2
        if a >= 0 and b >= 0:
            return 0 if (a == 0 and b == 0) else 1
        if a <= 0 and b <= 0:
            return -1
        if a > 0:   # b < 0
            d = a * a - 3 * b * b
        else:       # a < 0 < b
            d = 3 * b * b - a * a
        return 1 if d > 0 else (-1 if d < 0 else 0)

    def to_complex(self):
        z = cmath.exp(1j * cmath.pi / 6)
        return sum(float(x) * z ** k for k, x in enumerate(self.c))


def zpow(n):
    n %= 12
    out = Z12.rat(1)
    z = Z12((0, 1, 0, 0))
    for _ in range(n):
        out = out * z
    return out


# ------------------------------------------------------------ exact rays
def exact_ray(v, tol=1e-9):
    """('e', k) for a standard basis ray, ('f', (n0, n1, n2)) for a flat ray
    proportional to (zeta^n0, zeta^n1, zeta^n2); checked against the floats."""
    v = np.asarray(v, dtype=complex)
    v = v / np.linalg.norm(v)
    nz = [k for k in range(3) if abs(v[k]) > 1e-6]
    if len(nz) == 1:
        return ('e', nz[0])
    assert len(nz) == 3 and all(abs(abs(v[k]) - 1 / np.sqrt(3)) < tol for k in range(3)), v
    ph = [np.angle(v[k]) / (np.pi / 6) for k in range(3)]
    n = [int(round(p)) % 12 for p in ph]
    assert all(abs(p - round(p)) < 1e-7 for p in ph), ph
    return ('f', tuple(n))


def ray_vec(r):
    if r[0] == 'e':
        return [Z12.rat(int(i == r[1])) for i in range(3)]
    return [zpow(n) for n in r[1]]


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def plane(a):
    ac = [x.conj() for x in a]
    for k in range(3):
        e = [Z12.rat(int(i == k)) for i in range(3)]
        u = cross(ac, e)
        if not all(x.is_zero() for x in u):
            return u, cross(ac, [x.conj() for x in u])
    raise ValueError


def form(H, u, v):
    s = Z12.rat(0)
    for i in range(3):
        for j in range(3):
            s = s + u[i].conj() * H[i][j] * v[j]
    return s


def psd_on_plane(H, uv):
    u, v = uv
    a, c, b = form(H, u, u), form(H, v, v), form(H, u, v)
    det = a * c - b * b.conj()
    return a.sign() >= 0 and c.sign() >= 0 and det.sign() >= 0


def posdef(S):
    m1 = S[0][0]
    m2 = S[0][0] * S[1][1] - S[0][1] * S[1][0]
    m3 = (S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1]) - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0])
          + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0]))
    return all(x.is_real() and x.sign() > 0 for x in (m1, m2, m3))


def find_cert(alice, xrays, words, bound=50):
    import cvxpy as cp
    Hs = [cp.Variable((3, 3), hermitian=True) for _ in words]
    eps = cp.Variable()
    cons = []
    for H, w in zip(Hs, words):
        for x, o in enumerate(w):
            a = np.asarray(alice[x][o])
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            cons.append(U.conj().T @ H @ U - eps * np.eye(2) >> 0)
        cons += [cp.abs(cp.real(H)) <= bound, cp.abs(cp.imag(H)) <= bound]
    cons.append(-sum(Hs) - np.eye(3) >> 0)
    prob = cp.Problem(cp.Maximize(eps), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate') or eps.value is None or eps.value <= 1e-7:
        return False, {'status': prob.status}
    planes = {(x, o): plane(ray_vec(xrays[x][o])) for x in range(len(xrays)) for o in range(3)}
    for den in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
        Hr = []
        for H in Hs:
            Hv = (H.value + H.value.conj().T) / 2
            M = [[None] * 3 for _ in range(3)]
            for i in range(3):
                M[i][i] = Z12.rat(Fraction(Hv[i, i].real).limit_denominator(den))
                for j in range(i + 1, 3):
                    M[i][j] = Z12.gauss(Fraction(Hv[i, j].real).limit_denominator(den),
                                        Fraction(Hv[i, j].imag).limit_denominator(den))
                    M[j][i] = M[i][j].conj()
            Hr.append(M)
        ok = all(psd_on_plane(H, planes[(x, o)]) for H, w in zip(Hr, words) for x, o in enumerate(w))
        S = [[Z12.rat(0) for _ in range(3)] for _ in range(3)]
        for H in Hr:
            for i in range(3):
                for j in range(3):
                    S[i][j] = S[i][j] - H[i][j]
        if ok and posdef(S):
            return True, {'eps': float(eps.value), 'den': den, 'words': [list(w) for w in words],
                          'H': [[[[str(z.c[0]), str(z.c[3])] for z in row] for row in H] for H in Hr]}
    return False, {'status': 'rounding failed', 'eps': float(eps.value)}


def main():
    import fam_common as FC
    import run_eval as RE
    import povm_check as PC
    wc = json.load(open(os.path.join(HERE, 'data', 'wclass.json')))
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(HERE, 'data', f))):
            specs[c['name']] = c['alice']
    outp = os.path.join(HERE, 'data', 'wcert_fourier.json')
    out = json.load(open(outp)) if os.path.exists(outp) else {}
    names = [n for n, r in wc.items() if r.get('W_type') == 'empty']
    for nm in names:
        if nm in out and out[nm].get('ok'):
            continue
        al = FC.distinct_bases(RE.to_alice(specs[nm]))
        C = FC.Config(al)
        xr = [[exact_ray(v) for v in B] for B in C.alice]
        cone = PC.Cone(C, None)
        exc = RE.word_excludable(C, cone)
        bad = [C.words[w] for w in range(len(C.words)) if not (exc >> w) & 1]
        ok, cert = (False, {'status': 'no unexcludable words'})
        if bad:
            ok, cert = find_cert(C.alice, xr, bad)
        if not ok and len(C.words) <= 729:
            ok, cert = find_cert(C.alice, xr, list(C.words))
        cert['exact_rays'] = [[[r[0], r[1] if r[0] == 'e' else list(r[1])] for r in B] for B in xr]
        cert['n_unexcludable_at_I'] = len(bad)
        out[nm] = {'ok': ok, **cert}
        print(nm, 'm', C.m, 'bad', len(bad), 'cert', ok, cert.get('eps'), cert.get('den'), cert.get('status'), flush=True)
        json.dump(out, open(outp, 'w'))
    print('certified', sum(1 for v in out.values() if v.get('ok')), 'of', len(out))


if __name__ == '__main__':
    main()
