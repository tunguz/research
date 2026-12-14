"""All positive integer radial weights at the n=0,1,4 homogeneous seeds.

Python integers for the finite searches. Arb for the logarithmic inequalities
in the simultaneous Pell descent. See local.md for the reduction and hypotheses.
"""
from math import isqrt
from flint import arb, ctx
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions for the certificate.")


def reduction():
    """Bridge the homogeneous determinant to both integer searches."""
    h,y,m,j = sp.symbols('h y m j')
    c = 5+3*h
    d = 4+6*h/5
    M = 4*c*m/5
    S = 4*y/5+M
    Q = (S+4*d-M)*(S-8-M)-4*d*(S-8)
    P = (S+24+32*h/5-M)*Q-12*S*d*(S-8-M)
    q = y*(y-10)-2*c*(c+5)*m
    p = y*(y-10)*(y-30-10*h)-8*c*(c+5)*m*(y+2*h)
    assert sp.expand(25*Q-16*q) == 0
    assert sp.expand(125*P-64*p) == 0
    # The two Pell relations follow from Q=0 and 5*j*(j+1)=y+c*m.
    D,E = c*(c+5)/2,10*(c+5)
    assert sp.expand((y-5)**2-D*(4*m+1)-(25-D)-q) == 0
    r = 4*(y+c)**2-E*(2*j+1)**2-(4*c*c-E)
    assert sp.expand(r-4*q-8*(c+5)*(y+c*m-5*j*(j+1))) == 0
    print("PASS  homogeneous determinant and Pell reductions")


def triangular(z, minimum):
    if z < minimum*(minimum+1):
        return False
    return isqrt(1+4*z)**2 == 1+4*z


def cubic(c):
    h = (c-5)//3
    assert 3*h == c-5
    # j=0 has a single eigenvalue strictly between 2 and 6.
    assert 8*c < 120+32*h < 24*c
    def poly(y):
        return y*(y-10)*(y-30-10*h)
    constant = abs(poly(-2*h))
    assert constant
    count = 0
    for k in range(1,isqrt(constant)+1):
        if constant%k:
            continue
        for l in {k,-k,constant//k,-constant//k}:
            count += 1
            y = l-2*h
            m,rem = divmod(poly(y),8*c*(c+5)*l)
            if rem or not triangular(m,1):
                continue
            z,rem = divmod(y+c*m,5)
            assert rem or not triangular(z,1), (c,y,m,z)
    print("cubic passed",c,"signed divisors",count)


def fourth_seed():
    # Q is quadratic in S, so two disjoint brackets exhaust the roots.
    def q(j,p):
        s = 4*j*(j+1)
        m = 64*p*(p+1)
        return (s-m)*(s-m-8)-136*m
    for p,left,right in ((1,0,7),(2,5,11)):
        assert q(left,p)>=0>q(left+1,p)
        assert (q(left,p)==0)==(left==0)
        assert q(right,p)<0<q(right+1,p)
    # Check four polynomial identities by interpolation. Degree <= 4.
    for p in range(5):
        assert q(4*p-2,p)==1920*p*(2*p-5)
        assert q(4*p-1,p)==-1152*p*(2*p+7)
        assert q(4*p+4,p)==-1152*(p+1)*(2*p-5)
        assert q(4*p+5,p)==1920*(p+1)*(2*p+7)
    print("quadratic passed 80")


def representatives(D,A,unit):
    a,b = unit
    assert a>0 and b>0 and a*a-D*b*b==1
    root = arb(D).sqrt()
    eps = (a+b*root).log()
    assert 11<eps<16
    # Reduced alpha_0 and its conjugate have absolute value <= sqrt(2*a*|A|).
    # Keep all positive candidates satisfying the resulting bound on y.
    limit = isqrt(2*a*abs(A)//D)
    seeds = []
    for y in range(-limit,limit+1):
        v = D*y*y+A
        if v<0 or isqrt(v)**2 != v:
            continue
        for x in {isqrt(v),-isqrt(v)}:
            t = x+y*root
            if t<0:
                continue
            assert t>0 and -10<t.log()<12
            seeds.append((x,y,t))
    assert seeds
    return eps,seeds


def distance(t):
    return abs(t-(t+arb('0.5')).floor())


def pell(c,unit1,unit2,q):
    D,E = c*(c+5)//2,10*(c+5)
    A,B = 25-D,4*c*c-E
    eps,U = representatives(D,A,unit1)
    eta,V = representatives(E,B,unit2)
    assert 0<q<10**40 and distance(q*eps/eta)<arb('1e-35')
    for _,_,a in U:
        for _,_,b in V:
            assert distance(q*(2*a/b).log()/eta)>arb('1e-4')
    # With both exponents below 15, enumerate just the first Pell coordinate.
    # Any solution must give a positive integer j via 5*j*(j+1)=y+c*p*(p+1).
    for x,z,_ in U:
        for m in range(15):
            assert x*x-D*z*z==A
            if x>=0 and z>=3 and z%2:
                p = (z-1)//2
                for y in {5+x,5-x}:
                    l,r = divmod(y+c*p*(p+1),5)
                    assert r or not triangular(l,1), (c,m,y,p,l)
            a,b = unit1
            x,z = x*a+D*z*b,x*b+z*a
    print("quadratic passed",c,"Pell seed pairs",len(U)*len(V))


if __name__=='__main__':
    ctx.prec=384
    reduction()
    for c in (14,26,80):
        cubic(c)
    fourth_seed()
    pell(14,(2588599,224460),(52021,3774),17181614112856925716205385590716459805)
    pell(26,(669878,33369),(848719,48204),190697522209883797828071853773500447638)
    print("PASS  n=0,1,4 no invariant positive integer radial resonance")
