"""Exact pure-qubit fifth-ray certificate, in the Pauli frame with north at w."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt,lcm

DUAL_SCALE = 10000


def interval_support(n, t, lo, hi):
    """A rational affine lower bound on T CHC/[300 (|n|²-t²)]."""
    if not (F(0)<=lo<=hi<=F(1) and all(type(v) is int for v in (*n,t))):
        raise ValueError('invalid tilt interval or witness')
    nx,ny,nz = n
    denominator = 300*(nx*nx+ny*ny+nz*nz-t*t)
    if denominator<=0 or t>nz:
        raise ValueError('indefinite planar form or w compression')
    # C=8I+d.sigma, d_x increasing and d_z decreasing up to q=1.
    dx = (4*lo/(1+lo*lo),4*hi/(1+hi*hi))
    dz = (2*(1-hi*hi)/(1+hi*hi),2*(1-lo*lo)/(1+lo*lo))
    terms = [sorted((i*j[0],i*j[1])) for i,j in ((nx,dx),(nz,dz))]
    T,U = (2*(sum(term[j] for term in terms)-8*t) for j in (0,1))
    if U>=0:
        return None
    # M*T denominator has scalar 8T²+60tT and vector 60T n+T²d.
    lower = 8*U*U+60*min(t*T,t*U)
    vec = []
    width = 0
    for v, comp in zip(n,(dx,(0,0),dz)):
        left = 60*min(T*v,U*v)+U*U*comp[0]
        right = 60*max(T*v,U*v)+T*T*comp[1]
        vec.append((left+right)/(2*denominator))
        width += (right-left)**2
    # Upper square root with an error below 1 here, prior to division.
    radius = isqrt(width.numerator//width.denominator)+1
    return (F(2*lower-radius,2*denominator), *vec)


def row_integers(row):
    den=lcm(*(x.denominator for x in row))
    vals=[int(v*den) for v in row]
    common=gcd(*vals)
    return tuple(v//max(common,1) for v in vals)


def sphere_obstruction(rows):
    """Return an infeasible unit-sphere certificate or a violating polytope vertex."""
    # Rows represent a*x+b*y+c*z <= d. Include the whole unit cube.
    allrows=list(rows)
    for i in range(3):
        for s in (-1,1):
            allrows.append(tuple(s*int(i==j) for j in range(3))+(1,))
    for (a,b,c,d),(e,f,g,h),(i,j,k,l) in combinations(allrows,3):
        r,s,t=f*k-g*j,g*i-e*k,e*j-f*i
        det=a*r+b*s+c*t
        if not det:
            continue
        X=d*r+b*(g*l-h*k)+c*(h*j-f*l)
        Y=d*s+a*(h*k-g*l)+c*(e*l-h*i)
        Z=d*t+a*(f*l-h*j)+b*(h*i-e*l)
        if X*X+Y*Y+Z*Z<det*det:
            continue
        if det<0:
            det,X,Y,Z=-det,-X,-Y,-Z
        if all(A*X+B*Y+C*Z<=D*det for A,B,C,D in allrows):
            return (X,Y,Z,det)
    return None


def check(cert,lo,hi):
    if not cert.get('H'):
        raise ValueError('missing planar witnesses')
    values=[interval_support(n[:3],n[3],lo,hi) for n in cert['H']]
    if any(v is None for v in values):
        return False
    if 'dual' not in cert:
        return len(values)==1 and values[0][0]>F(1,2)
    dual=cert['dual']
    if len(dual)!=3 or any(type(v) is not int for v in dual):
        raise ValueError('invalid dual vector')
    q=[F(v,DUAL_SCALE) for v in dual]
    rows=[row_integers(tuple(v[i+1]-q[i] for i in range(3))+(F(1,2)-v[0],))
          for v in values]
    return sphere_obstruction(rows) is None
