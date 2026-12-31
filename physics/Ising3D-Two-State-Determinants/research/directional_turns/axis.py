"""Exact exclusions for ordered-axis turns with equal or opposite ray signs.

Run directly with sympy and python-flint. Here x,y,z are the three
elementary symmetric functions in p_12,p_23,p_31. H has weight 2.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial

from flint import fmpz, fmpz_mat, nmod_mat
import sympy as sp

a, x, d, y, H, z = sp.symbols('a x d y H z')
VARS = (a, x, d, y, H)
WEIGHTS = (1, 2, 3, 4, 2)
PRESSURE = {4:3, 6:22, 8:Fraction(375,2), 10:1980, 12:24044, 14:319170,
            16:Fraction(18059031,4), 18:Fraction(201010408,3)}


@lru_cache(None)
def single(sign, k, n):
    """CT [t^(2n)] R^k at a=1 for R=t z/(1-at z)+sign t/z/(1-at/z)."""
    if k == 0:
        return int(n == 0)
    if n == 0 or 2*n < k:
        return 0
    return sum(sign**(k-r) * comb(k, r) * comb(n-1, r-1) * comb(n-1, k-r-1)
               for r in range(1, k))


@lru_cache(None)
def axes(sign, powers, n):
    if not powers:
        return int(n == 0)
    k = powers[0]
    return sum(single(sign, k, i)*axes(sign, powers[1:], n-i)
               for i in range((k+1)//2, n+1))


@lru_cache(None)
def power(n):
    """Power sum of degree n on three letters."""
    if n < 3:
        return (3, x, x*x-2*y)[n]
    return sp.expand(x*power(n-1) - y*power(n-2) + z*power(n-3))


@lru_cache(None)
def orbit(u, v, w):
    """Sum of DISTINCT p^u q^v r^w over axis permutations."""
    i, j = u-w, v-w
    multiplicity = 6 if i == j == 0 else 2 if i == j or j == 0 else 1
    return sp.expand(z**w * (power(i)*power(j) - power(i+j)) / sp.Integer(multiplicity))


def log_term(sign, n):
    """Degree n for CT log(1 - sum(p_ij R_i R_j) - d R_1 R_2 R_3)."""
    terms = []
    for u in range(n//2+1):
        for v in range(min(u, n//2-u)+1):
            for w in range(min(v, n//2-u-v)+1):
                b = u+v+w
                for h in range((n-2*b)//3+1):
                    if not b+h:
                        continue
                    coeff = axes(sign, (v+w+h, w+u+h, u+v+h), n//2)
                    if coeff:
                        factor = sp.Rational(-factorial(b+h-1)*coeff, factorial(u)*factorial(v)*factorial(w)*factorial(h))
                        terms.append(factor * a**(n-2*b-3*h) * d**h * orbit(u, v, w))
    return sp.expand(sum(terms))


def equations(sign, stop):
    assert sign in (-1, 1)
    L4 = log_term(sign, 4)
    L6 = log_term(sign, 6)
    assert L4 == -2*x*x + 4*y
    assert sp.expand(L6 - 2*a*a*L4 + sign*(4*d*d+16*z)) == 0
    # Solve L6 = 22 H L4/3 for z by its constant coefficient.
    Z = sp.expand((L6.subs(z, 0) - 22*H*L4/3)/(16*sign))
    out = {}
    for n in range(8, stop+1, 2):
        expr = log_term(sign, n).subs(z, Z) - L4 * PRESSURE[n] * H**(n//2-2)/3
        g = sp.Poly(expr, *VARS).clear_denoms(convert=True)[1].primitive()[1]
        out[n] = {m:int(v) for m,v in g.terms()}
        assert all(sum(i*j for i,j in zip(m, WEIGHTS)) == n for m in out[n])
    return out


def monomials(n, weights=WEIGHTS):
    if len(weights) == 1:
        if n % weights[0] == 0:
            yield (n//weights[0],)
        return
    for i in range(n//weights[0]+1):
        for tail in monomials(n-i*weights[0], weights[1:]):
            yield (i,) + tail


def pivots(matrix):
    echelon, rank = matrix.rref(inplace=True)
    p = 0
    result = []
    for j in range(rank):
        while not echelon[j,p]:
            p += 1
        result.append(p)
        p += 1
    return result


def verify(sign, stop, degree):
    eqs = equations(sign, stop)
    ids = {m:i for i,m in enumerate(monomials(degree))}
    polys = []
    for n, g in eqs.items():
        for m in monomials(degree-n):
            polys.append({ids[tuple(u+v for u,v in zip(m,t))]:c for t,c in g.items()})
    # (x^2-2y) H^(degree/2-2).
    target = {ids[(0,2,0,0,degree//2-2)]:1, ids[(0,0,0,1,degree//2-2)]:-2}
    prime = 32003
    mat = nmod_mat(len(polys),len(ids),prime)
    for i, p in enumerate(polys):
        for j, c in p.items():
            mat[i,j] = c % prime
    rows = pivots(mat.transpose())
    cols = pivots(mat)
    m = len(cols)
    assert m == len(rows)
    inv = {j:b for b,j in enumerate(cols)}
    A = fmpz_mat(m,m)
    b = fmpz_mat(m,1)
    for k,i in enumerate(rows):
        for j,c in polys[i].items():
            if j in inv:
                A[inv[j], k] = c
    for j,c in target.items():
        if j in inv:
            b[inv[j],0] = c
    sol = A.solve(b)
    den = fmpz(1)
    for k in range(m):
        den = den.lcm(sol[k,0].denominator)
    # Recheck every coordinate, including all those omitted from the solve.
    out = [fmpz(0)]*len(ids)
    nonzero = 0
    for k,i in enumerate(rows):
        v = sol[k,0] * den
        if v.denominator != 1:
            raise ArithmeticError('Uncleared denominator')
        nonzero += int(bool(v))
        for j,c in polys[i].items():
            out[j] += c*v.numerator
    if den <= 0 or any(v != target.get(j,0)*den for j,v in enumerate(out)):
        raise ArithmeticError('Polynomial identity failed')
    return len(polys),len(ids),m,nonzero,den.bit_length()


if __name__ == '__main__':
    for sign, stop, degree in [(1,18,30),(-1,16,32),(-1,18,24)]:
        print(sign,stop,degree,verify(sign,stop,degree),flush=True)
