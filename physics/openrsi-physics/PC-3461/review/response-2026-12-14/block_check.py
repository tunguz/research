"""Compare the homogeneous five-component angular blocks over the complex numbers.
The transverse block comes from the frame calculation in research/. Symbols
have the conventions of that note and of Durkee and Reall (B.58).
"""
from pathlib import Path
import sys
import sympy as s
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"research"))
import physics_transverse as transverse


def verify():
    t, l = s.symbols('t l', positive=True)
    z = s.Symbol('z', nonzero=True)
    d = 1+3*t
    X = (t-1)/2
    S = 4*l
    scale = 4+12*X
    u = s.sqrt(S)
    D = S-8
    # In (B.58) N=1 and m=0. z is the scaled xi, with z*conj(z)=d.
    M = s.diag(S+24+32*X,S+16+24*X,S+16+24*X,D,D)+s.Matrix([
        [0, 2*d*u/z, 2*z*u, 0, 0],
        [3*z*u,0,0,D*d/(z*u),0],
        [3*d*u/z,0,0,0,D*z/u],
        [0,4*z*u,0,0,0],
        [0,0,4*d*u/z,0,0]])
    T = transverse.operator().subs({transverse.lam:l, transverse.c:s.sqrt(t+1),
                                    transverse.H:s.sqrt(2*t)})
    a,b,c = (l+t+3)/2,(l+2)/2,(l-3*t-1)/2
    alpha,beta = 3*l*d/4,(l-2)*d/4
    form = s.Matrix([[a,alpha,0,0,0],
                     [1,b,0,1,0],[0,0,b,0,1],
                     [0,beta,0,c,0],[0,0,beta,0,c]])
    for block in (T,(M-2*scale*s.eye(5))/8):
        r = block[0,1:3]
        v = block[1:3,0]
        R = block[1:3,3:]
        W = block[3:,1:3]
        assert s.simplify((r*v)[0]-alpha)==0
        assert (R*W-beta*s.eye(2)).applyfunc(s.simplify)==s.zeros(2)
        B = v.row_join(s.Matrix([-r[1],r[0]]))
        assert s.simplify(B.det()-alpha)==0
        # R is invertible since beta is positive for kappa>=2.
        P = s.diag(1,B,W*B/beta)
        assert (block*P-P*form).applyfunc(s.simplify)==s.zeros(5)
    print('Both 5x5 matrices reduce to the same canonical form.')
    print('lambda_DR = 2 + 8*nu/(4+12*X) on the homogeneous blocks, kappa >= 2.')
    assert form.subs({l:57*58,t:551}).det()==0
    assert (4*52*53-24-40*275)==0
    print('Seed n=49 has a transverse zero at kappa=57 and a Jacobi resonance at kappa=52.')


if __name__=='__main__':
    verify()
