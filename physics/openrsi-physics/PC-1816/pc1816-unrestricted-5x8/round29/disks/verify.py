"""Exact two-plane exclusion for small coherence with a repeated marginal eigenray."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
HMAX = F(3, 400)


def sqrt_upper(q):
    d = 10**7
    return F(isqrt(q.numerator*d*d // q.denominator)+1, d)


def slope_groups(a, A, B, n, groups, coherent, E):
    """Bound the larger slope and disk radius in each smaller-slope bin."""
    critical = a*a/B
    if coherent:
        z = sqrt_upper(critical)
        critical = max(0, a-2*E*z)*max(0, a*a-2*E*(A+1)*z)/(a*B)
    P = F(999999, 1000000)*critical
    p, h = P.as_integer_ratio()
    e = E if coherent else 0
    n2 = n*n
    out = []
    # The two trace lower bounds multiplied by n² are affine in
    # rs=(i+1)(j+1) and gap=j+1-i. Clear denominators once for this plane.
    def coeff(c0,c1,c2):
        den = lcm(c0.denominator,c1.denominator,c2.denominator)
        return tuple(int(v*den) for v in (c0,c1,c2))+(den,)
    c0,c1,c2,d1 = coeff(a*n2,F(-1),-e*n)
    z0,z1,z2,d2 = coeff(a*a*n2,-(1+E*E),-e*n*(A+1))
    bound = A*B*n2*d1*d2/4
    for g in range(groups):
        first, past = g*n//groups, (g+1)*n//groups
        highest_width = 0
        for j in reversed(range(first,n)):
            if (2*p>=h and 4*p*j*j>h*n2) or 4*p*j*j > h*(n2+j*j):
                continue
            for i in range(first,min(j+1,past)):
                rs, gap = (i+1)*(j+1), j+1-i
                l1, l2 = c0+c1*rs+c2*gap, z0+z1*rs+z2*gap
                if min(l1,l2)>0 and l1*l2*bound.denominator > (i+j+2)**2*bound.numerator:
                    continue
                if 4*p >= h and 4*p*j*j >= h*n2:
                    lhs = (2*(i+1)**2+n2)*h-4*p*n2
                    if lhs<=0 or lhs*lhs*j*j<=n2*(4*p*n2-h*j*j)*(4*p*j*j-h*n2):
                        continue
                break
            else:
                continue
            # Slopes below 1/1000 were excluded throughout Round 26.
            width = (min(F((i+j)*(i*j+n2),4*n*i*j), F(2*n2+i*i,4*i*n))
                     if i else F(1000))
            if width > highest_width:
                out.append((F(j+1,n), F(past,n), F(first,n), width))
                highest_width = width
    return out


def forms(s, r, t):
    yield s*s, t*t, F(0)
    if r < s:
        for j in (16,8,12,4,14,10,6,2,1):
            z = j*(s-r)/32
            a = max(r*r+2*r*z, s*s-2*s*z)
            yield a, t*t*(1+z*z/a), z


def pencil(A,B,x,X,y,Y):
    t = A-y
    return t <= 0 or B*t**3+Y*t < A+x*max(0,A-Y)**2


def ray_hull(A, B, x, y, eta, K, n):
    # normalize s=U/(U+V), t=W/(U+V); both means are 1/2.
    low,high=None,None
    half=F(1,2)
    for j in range(n):
        l,r=(F(i,n) for i in (j,j+1))
        t=min(K,B*r*r/(1-r)-x*l) if j+1<n else K
        for _ in range(5):
            if t<0 or l==0:break
            lp=1-eta*sqrt_upper(t/l)
            if lp<=0:break
            cut=A*(1-l)**2/(l*lp*lp)-y*(1-r)
            if cut>=t:break
            t=cut
        if t<0:continue
        for s in (l,r):
            if s==half:
                if t>=half:return False
            elif s<half:
                z=(t-half)/(s-half)
                high=z if high is None else min(high,z)
            else:
                z=(t-half)/(s-half)
                low=z if low is None else max(low,z)
        if low is not None and high is not None and low>=high:return False
    return True


def check_cell(k, l, d, n, groups, E):
    x, X, y, Y = (F(i,d) for i in (k,k+1,l,l+1))
    if X+Y <= F(3,4):
        return True

    def trace(a,b,z,coherent):
        t = 1-a*X-b*Y-2*E*z*coherent
        s = 1-a*X*X-b*Y*Y-max(0,a-1)*E*E-2*E*(X+1)*z*coherent
        return t>0 and s>0 and t*s>max(0,a+b+z*z-a*b)*X*Y

    if trace(1,1,0,False):
        return True
    us = slope_groups(x,X,Y,n,groups,True,E)
    vs = slope_groups(y,Y,X,n,groups,False,E)
    for (s,r,lo,L),(t,q,otherlo,M) in product(us,vs):
        if min(lo,otherlo)>=F(9,10):
            continue
        choices = [(a,b,z,True) for a,b,z in forms(s,r,t)]
        choices.extend((b,a,z,False) for a,b,z in forms(t,q,s) if z)
        if any(trace(*entry) for entry in choices):
            continue
        K = None
        for j in (1,2,4,8,16,32,64,128,256,1024):
            for a,b,z,coherent in [(F(1),F(1),F(0),False)]+choices:
                floor = F(1,j*j)+2*z/j
                if max(a,floor)*X+max(b,floor)*Y+2*E*z*coherent < 1:
                    K = j*j
                    break
            if K:
                break
        if not K:
            return False
        eta, rel = E/x, E*sqrt_upper(1/x)
        if 4*eta*L>=1 or rel>=1:
            return False
        M1 = M/(1-rel)
        loss = eta*sqrt_upper(K*(1+X*M1*M1/(y*y)))
        dirty_width = L/(1-4*eta*L)
        B = (X*M1/y)**2
        if loss<1:
            L1 = dirty_width/(1-loss)
            if L1*M1<1 or (L1*M1-1)**2<x*y:
                continue
            A = (Y*L1/x)**2
            if pencil(A,B,x,X,y,Y) or pencil(B,A,y,Y,x,X):
                continue
        raw_A = (Y*dirty_width/x)**2
        if not any(ray_hull(raw_A,B,x,y,eta,K,steps) for steps in (16,64)):
            return False
    return True


def check_disk_identity():
    # Clear denominators in (1) and (2). h, z, f components below are
    # Gaussian integers of small magnitude, represented by their two parts.
    def mul(a,b):
        return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def pair(a,b):
        return a[0]*b[0]+a[1]*b[1]
    u,v,w = (2,3),(1,-1),(-2,1)
    V = pair(v,v)
    for x,y,h,i,j in product((2,5),(1,3),(0,1),range(-2,3),range(-2,3)):
        z = i,j
        p = (x*u[0]+h*w[0], x*u[1]+h*w[1])
        r = (h*u[0]+w[0], h*u[1]+w[1])
        nd = x-h*h
        h00 = -x-2*h*i   # x times H_uu
        # Negative of the per-ray determinant expression; T=-x.
        lhs = h00*pair(p,p)+2*x*pair(p,mul(z,r))+y*nd*pair(z,z)*V
        rhs = -x*pair(p,p)+2*nd*pair(p,mul(z,w))+y*nd*pair(z,z)*V
        if lhs != rhs:
            raise ArithmeticError('constant-trace disk identity')


def main():
    check_disk_identity()
    archive = json.loads((HERE/'cells.json').read_text())
    table = {}
    for row in archive:
        if len(row)!=5 or any(type(v) is not int for v in row):
            raise ValueError('bad archive row')
        a,b,d,n,g = row
        if (a,b,d) in table or not (12<=d<=12288 and 0<=a<d and 0<=b<d and 1<=g<=n<=640):
            raise ValueError('bad or duplicate cell')
        table[a,b,d] = n,g
    stack = [(a,b,12) for a,b in product(range(1,12),repeat=2)]
    while stack:
        a,b,d = stack.pop()
        data = table.pop((a,b,d),None)
        if data is None:
            if d>=12288:
                raise ArithmeticError('missing cell')
            stack.extend((2*a+i,2*b+j,2*d) for i,j in product(range(2),repeat=2))
        elif not check_cell(a,b,d,*data,HMAX):
            raise ArithmeticError(('surviving slope box',a,b,d,data))
    if table:
        raise ValueError('unused cells')
    print(f'PASS |G_uw|/G_ww <= {HMAX}, all slopes and azimuths, {len(archive)} closed cells; finest side 1/{max(r[2] for r in archive)}')


if __name__=='__main__':
    main()
