"""Certified matching test for all bounded horizon variations, n=1.

This uses only a necessary exterior system. The midpoint determinant
is certified with Arb, including rigorous tails at both singular ends.
See axes_transfer.md for the end hypotheses and the proof.
"""
from pathlib import Path
import sys

import sympy as sp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import response as eq


size = 18
eye = sp.eye(size)
s0 = sp.Rational(7,5)


def system():
    """Exact coefficient matrices in one fixed, balanced frame."""
    t = eq.t
    a = sp.Matrix(sp.symbols('a:18'))
    Y, P = [sp.Matrix(3,3,a[i:i+9]) for i in (0,9)]
    Z,C = eq.operators()
    lhs = P-eq.comm(Z-eq.D,Y)
    rhs = -(1+t)*P+eq.comm(eq.D,P)+eq.L*(1-t)*Y/eq.c
    rhs += Z*sp.trace(Z*Y)/2 + C*Y-sp.trace(C*Y)*eq.I/3
    mat = sp.Matrix(list(lhs)+list(rhs)).jacobian(a).subs(eq.s,s0)
    d = [sp.Rational(1,32),sp.Integer(1),sp.Rational(1,4)]
    scale = sp.diag(*([i/j for i in d for j in d]*2))
    def blocks(m):
        data = [m.subs(t,0),m.diff(t).subs(t,0),m.diff(t,2)/2]
        assert (m-data[0]-t*data[1]-t*t*data[2]).expand().is_zero_matrix
        return [scale*k*scale.inv() for k in data]
    return blocks(mat), blocks(-mat.subs(t,1-t))


def real(v):
    v = sp.Rational(v)
    return arb(int(v.p))/int(v.q)


def ball(A):
    return arb_mat(A.rows,A.cols,list(map(real,A)))


def hroots(H):
    """Return each nonnegative exponent with a choice of projector columns."""
    p = sp.Symbol('p')
    s = s0
    c,L = 1+3*s,6+10*s
    b = p*(p+1)
    A = c*c*b*b-(132*s*s+122*s+26)*b+388*s*s+436*s+120
    B = c*c*b*b-(78*s*s+68*s+14)*b+100*s*s+100*s+24
    assert sp.expand(H.charpoly(p).as_expr()-b*(c*b-L)**2*A*B**2/c**8)==0
    # The indicated polynomial annihilates H. Distinct roots are
    # separated below. This also rules out nondiagonal Jordan blocks.
    poly = sp.Poly(b*(c*b-L)*A*B,p)
    val = sp.zeros(size)
    for t in poly.all_coeffs():
        val = val*H+t*eye
    assert val.is_zero_matrix

    def root(v):
        return ((1+4*v).sqrt()-1)/2
    def quad(u,v):
        g = real(u*u-4*v*c*c).sqrt()
        return [root((real(u)+a*g)/real(2*c*c)) for a in (-1,1)]
    a1,a2 = quad(132*s*s+122*s+26,388*s*s+436*s+120)
    b1,b2 = quad(78*s*s+68*s+14,100*s*s+100*s+24)
    roots = [arb(0), b1, root(real(L/c)), a1,b2,a2]
    for p,q in zip(roots,roots[1:]):
        assert q>p
    assert roots[-1]<4
    for p in roots:
        for q in roots:
            for k in range(1,4):
                assert not (p-q-k).contains(0)
    return roots, [[6], [6,3], [3,8], [6], [3,5], [4]]


def outer(O):
    """All possible smooth outer Taylor coefficients of orders 1,2,3."""
    p = sp.Symbol('p')
    f = p**4*(p-3)*(p-2)**4*(p-1)**8*(p+1)
    assert sp.expand(O[0].charpoly(p).as_expr()-f)==0
    z = sp.zeros(size)
    A,B,C = O
    op = sp.BlockMatrix([[eye-A, z, z],
                         [-eye-B, 2*eye-A, z],
                         [-C,-2*eye-B,3*eye-A]]).as_explicit()
    vectors = op.nullspace()
    assert len(vectors)==9
    basis = sp.Matrix.hstack(*vectors)
    return [ball(basis[i:i+size,:]) for i in range(0,3*size,size)]


def entrynorm(A):
    return max(abs(v).upper() for v in A.entries())


def continuation(blocks, start, p, basis, N=156):
    """Sum the normalized columns at the midpoint and enclose each tail."""
    A,B,C = blocks
    I = ball(eye)
    check_norms(blocks)
    previous = arb_mat(size,basis[0].ncols())
    total = arb_mat(size,basis[0].ncols())
    for j in range(start,N+1):
        if j-start<len(basis):
            u = basis[j-start]/(2**j)
        else:
            h = arb(j)+p
            rhs = (((h-1)*I+B)*current)/2+(C*previous)/4
            u = (h*I-A).solve(rhs)
        total = total+u
        previous,current = (current if j>start else previous),u
    # For j>N, weighted coefficients are bounded by 2/3 times
    # the max of the last two norms. Bound each following pair.
    assert (2*(N+14)+4)*3 < 8*(N+1-12)
    radius = 4*max(entrynorm(current),entrynorm(previous))
    assert radius<arb('1e-39'),radius
    print("  p =",p.mid().str(10), "tail <",radius.str(4))
    return arb_mat(size,total.ncols(),[v+arb(0,radius) for v in total.entries()])


def check_norms(blocks):
    for a,limit in zip(blocks,(12,14,4)):
        for i in range(size):
            assert sum(abs(a[i,j]) for j in range(size)) < limit


def select(matrix,cols):
    return arb_mat(size,len(cols),[matrix[i,j] for i in range(size) for j in cols])


def check():
    ctx.prec = 384
    H,O = system()
    roots, selected = hroots(H[0])
    decay = outer(O)
    H = list(map(ball,H))
    O = list(map(ball,O))
    I = ball(eye)
    columns = []
    exponents = roots+[-1-p for p in roots]
    for p,sel in zip(roots,selected):
        eig = select(I,sel)
        for q in exponents:
            if p is q:
                continue
            eig = ((H[0]-q*I)*eig)/(p-q)
        if len(columns)==0:
            amplitude = -eig[4,0]/2
            assert not amplitude.contains(0)
        columns.append(continuation(H,0,p,[eig]))
    columns.append(continuation(O,1,arb(0),decay))
    transfer = arb_mat(size,size,[A[i,j] for i in range(size)
                                 for A in columns for j in range(A.ncols())])
    det = transfer.det()
    print("Midpoint determinant",det.str(25))
    assert arb('0.07874740082953') < det < arb('0.07874740082955')
    inv = transfer.inv()
    norm = abs(amplitude)*sum(abs(inv[0,i]) for i in range(size))
    assert 0 < norm < arb("0.56723") and 1/norm > arb("1.7629")
    print("Midpoint amplitude functional norm", norm.str(10), "and gap", (1/norm).str(10))
    print("PASS  no bounded degree-four mode with a smooth normalizable end")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for the certificate.")
    check()
