"""Exact infeasibility certificates (Q(omega) arithmetic) that no single Bob POVM at G = I excludes two
of the 12 dual-support words.  For a pair T, E(T) = generators (special lines, planes a^perp) killing
both words; I in cone(E) is refuted by Hermitian Z with l^dag Z l >= 0 (lines), Z compressed to a^perp
PSD (planes), tr Z < 0.  Z from the SDP is rounded into Q(omega) and shifted by eps*I, then checked exactly.
(The generator reduction itself -- every POVM element killing one ray of each word lies in such a
plane cone or on such a line -- is the argument in closed_sets.py.)"""
import json, itertools
from fractions import Fraction
import numpy as np, cvxpy as cp, sympy as sp
import closed_sets as CS
from mub_common import WORDS, PLANES

w = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
Fm = sp.Matrix([[1, 1, 1], [1, w, w**2], [1, w**2, w]])
Bs = [sp.eye(3), Fm, sp.diag(1, 1, w) * Fm, sp.diag(1, 1, w**2) * Fm]
R = [[Bs[x][:, j] for j in range(3)] for x in range(4)]
s3 = sp.sqrt(3)


def ip(u, v):
    return sp.expand((u.H * v)[0])


ex = {}
for (x, i), (y, j) in itertools.combinations([(x, i) for x in range(4) for i in range(3)], 2):
    c = R[x][i].conjugate().cross(R[y][j].conjugate())
    c = sp.Matrix([sp.expand(t) for t in c])
    cn = np.array([complex(t) for t in c]); cn /= np.linalg.norm(cn)
    for k, L in enumerate(CS.lines):
        if k not in ex and abs(abs(np.vdot(L, cn)) - 1) < 1e-9:
            ex[k] = c


def exact_real(e):
    """exact value of a real element of Q(i sqrt3): returns (re, im) with im simplified."""
    e = sp.expand(e)
    re, im = e.as_real_imag()
    return sp.radsimp(sp.expand(re)), sp.simplify(im)


def nonneg(e):
    re, im = exact_real(e)
    assert im == 0, im
    return bool(re >= 0)


def rat(xf, den=10**6):
    f = Fraction(xf).limit_denominator(den)
    return sp.Rational(f.numerator, f.denominator)


def to_qomega(z):
    # z = a + i b ; write b = sqrt3 * (b/sqrt3) with rational b/sqrt3
    return rat(z.real) + sp.I * s3 * rat(z.imag / np.sqrt(3))


d = json.load(open('closed_sets.json'))
dual = np.array(d['dual'])
sup = [k for k in range(81) if dual[k] > 1e-7]
results = []
allok = True
for a, b in itertools.combinations(sup, 2):
    T = (1 << a) | (1 << b)
    E = CS.E_of(T)
    Ls = [g for g in E if CS.GENS[g][0] == 'L']
    Ps = [CS.GENS[g][1] for g in E if CS.GENS[g][0] == 'P']
    Z = cp.Variable((3, 3), hermitian=True)
    cons = [Z << np.eye(3), Z >> -np.eye(3)]
    cons += [cp.real(CS.lines[g].conj() @ Z @ CS.lines[g]) >= 0 for g in Ls]
    cons += [PLANES[x][i].conj().T @ Z @ PLANES[x][i] >> 0 for (x, i) in Ps]
    pr = cp.Problem(cp.Minimize(cp.real(cp.trace(Z))), cons)
    pr.solve(solver=cp.CLARABEL)
    Zv = (Z.value + Z.value.conj().T) / 2
    margin = -pr.value
    eps = rat(margin / 6, 10**4)
    Zq = sp.zeros(3, 3)
    for i in range(3):
        Zq[i, i] = rat(Zv[i, i].real)
        for j in range(i + 1, 3):
            Zq[i, j] = to_qomega(Zv[i, j]); Zq[j, i] = sp.conjugate(Zq[i, j])
    Zq = Zq + eps * sp.eye(3)
    tr, trim = exact_real(Zq.trace())
    assert trim == 0
    ok = bool(tr < 0) and tr.is_Rational
    for g in Ls:
        ok &= nonneg(ip(ex[g], Zq * ex[g]))
    for (x, i) in Ps:
        u, v = [R[x][j] for j in range(3) if j != i]
        m11 = sp.expand(ip(u, Zq * u)); m22 = sp.expand(ip(v, Zq * v))
        m12 = sp.expand(ip(u, Zq * v))
        det = sp.expand(m11 * m22 - m12 * sp.conjugate(m12))
        ok &= nonneg(m11) and nonneg(m22) and nonneg(det)
    results.append((''.join(map(str, WORDS[a])), ''.join(map(str, WORDS[b])), len(Ls), len(Ps), float(margin), str(tr), bool(ok)))
    allok &= bool(ok)
    print(results[-1], flush=True)
print('ALL 66 PAIR CERTIFICATES EXACT-OK' if allok else 'SOME PAIR CERTIFICATES FAILED')
json.dump({'pairs': results, 'all_ok': bool(allok)}, open('exact_pairs.json', 'w'), indent=1)
