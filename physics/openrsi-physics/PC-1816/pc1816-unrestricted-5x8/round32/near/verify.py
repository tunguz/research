"""Exact two-plane certificate near a top eigenray at the common perpendicular."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
D = 300
ROOT = 10**7
HALF = F(1,2)
EPSILON = F(1,1400)


def root(x, up=True):
    if x <= 0:
        return F(0)
    n = isqrt(x.numerator*ROOT**2 // x.denominator)
    return F(n+int(up),ROOT)


def marginal(lo,hi,split=F(0),top=F(1)):
    """The split parameter is the fraction of top-ray leakage on u."""
    delta = EPSILON
    r = root(delta)
    a,A = 5+lo,5+hi+5*delta*top
    b,B = 6-hi-delta,6-lo+5*delta*(1-split)
    c = max(F(0),root(max(0,hi*(1-hi-delta)),False)-F(5,2)*delta)
    M = root(lo*(1-lo) if lo>=HALF else F(1,4))
    C = M+F(5,2)*delta
    w,w2 = 10-5*delta,100-75*delta

    def plane(x,X,q,other):
        m = max(0,x-5)
        factor = root(delta/(1-delta))
        e = min(5*r, ((5-m)*root(q)+M*root(other))*factor)
        E = min(75*r, ((75-11*m)*root(q)+11*M*root(other))*factor)
        return x,X,11*x-30,11*X-30+20*q*delta,e,E

    return plane(a,A,top,1-split),plane(b,B,1-split,top),c,C,w,w2,5*r


def slope_rows(plane,n,groups):
    """Retain simultaneous upper bounds for both slopes and the strip radius."""
    a,_,a2,_,h,h2 = plane
    # A radius below the small positive root of the worst-phase trace test.
    low,high=0,100000
    while high-low>1:
        m = (low+high)//2
        rho = F(m,100000)
        t,s = a-2*h*rho,a2-2*h2*rho
        if min(t,s)>0 and t*s>D*rho*rho:
            low=m
        else:
            high=m
    P = F(low,100000)**2
    out = []
    for g in range(groups):
        first,past = g*n//groups,(g+1)*n//groups
        width=0
        for j in reversed(range(first,n)):
            s,S = F(j,n), F(j+1,n)
            if (2*P>=1 and 4*P*s*s>1) or 4*P*s*s>1+s*s:
                continue
            for i in range(first,min(j+1,past)):
                r,R = F(i,n),F(i+1,n)
                if 4*a*a2*r*r*s*s>(D+4*h*h2)*(r*r+s*s):
                    continue
                t = a-10*R*S-h*(S-r)
                u = a2-100*R*S-h2*(S-r)
                if min(t,u)>0 and 4*t*u>D*(R+S)**2:
                    continue
                if 4*P*s*s>=1:
                    z=2*R*R+1-4*P
                    if z<=0 or z*z*s*s<=(4*P-s*s)*(4*P*s*s-1):
                        continue
                break
            else:
                continue
            # No finite radius asserted at a zero lower endpoint.
            L=min((r+1/r+s+1/s)/4,1/(2*r)+r/4) if r else F(10**5)
            if L>width:
                out.append((S,min(F(past,n),S),F(first,n),L))
                width=L
    return out


def slope_tests(s,r,t,h,h2):
    yield s*s,t*t,F(0),h,h2
    for j in (16,8,12,4,14,10,6,2,1):
        z=j*(s-r)/32
        a=max(r*r+2*r*z,s*s-2*s*z)
        yield a,t*t*(1+z*z/a),z,h,h2


def groups_for(cell,n,groups):
    u,v,_,_,w,w2,_=cell
    _,A,_,A2,h,h2=u
    _,B,_,B2,k,k2=v
    ans=set()
    for (s,r,lo,L),(t,q,other,M) in product(slope_rows(u,n,groups),slope_rows(v,n,groups)):
        if min(lo,other)>=F(9,10):
            continue
        forms=list(slope_tests(s,r,t,h,h2))
        forms.extend((b,a,z,e,E) for a,b,z,e,E in slope_tests(t,q,s,k,k2) if z)
        for a,b,z,e,E in forms:
            T=w-a*A-b*B-2*e*z
            S=w2-a*A2-b*B2-2*E*z
            if min(T,S)>0 and T*S>D*(a+b+z*z-a*b):
                break
        else:
            for j in (F(1),F(9,8),F(5,4),F(11,8),F(3,2),F(7,4),F(2),F(5,2),F(3),F(4),F(6),F(8)):
                if any(max(a,1/j**2+2*z/j)*A+max(b,1/j**2+2*z/j)*B+2*e*z<w
                       for a,b,z,e,E in forms):
                    ans.add((L,M,j*j))
                    break
            else:
                raise ArithmeticError('no finite fifth height')
    kept=[]
    for L,M,H in sorted(ans,reverse=True):
        if all(M>m or H>height for _,m,height in kept):
            kept.append((L,M,H))
    return kept


def refined(cell,row,axis):
    plane=cell[axis]
    a,A,_,_,h,_=plane
    L=row[axis]
    if a<=4*h*L or L==10**5:
        return None
    return a,A,h,L


def boxes(cell,row,cut):
    _,_,c,C,w,_,r=cell
    d,e=cut
    if e>0:
        raise ValueError('positive separation coefficient')
    rules=[refined(cell,row,i) for i in range(2)]
    stack=[(F(0),F(1),F(0),row[2],0)]
    passes=0
    while stack:
        u,U,z,Z,depth=stack.pop()
        passes+=1
        v,V=1-U,1-u
        best=C*root(U*V)
        floor=HALF+d*((u if d>=0 else U)-HALF)
        z=max(z,floor+e*best)
        if z>Z:
            continue
        R=max(F(0),w*root(z,False)-r)
        for rule,x,X,y,Y in ((rules[0],u,U,v,V),(rules[1],v,V,u,U)):
            if rule is None:
                continue
            a,A,h,L=rule
            # Lower bound for sqrt(a*D*y+a² Q²) - 4 h L Q on Q>=R.
            k=4*h*L
            if R*R*(a*a-k*k)*a*a>=k*k*a*D*y:
                den=root(a*D*y+a*a*R*R,False)-k*R
            else:
                den=root(a*D*y*(1-(k/a)**2),False)
            upper=L*root(D*Y/(a*(1-(k/a)**2)))
            if den>0:
                upper=min(upper,D*L*Y/den)
            rhs=(upper+h*root(Z))**2-a*a*x-c*c*y
            best=min(best,rhs/(2*(a if rhs>=0 else A)))
        if best < -C*root(U*V) or Z<floor+e*best:
            continue
        if depth>=40 or passes>=100000:
            raise ArithmeticError(('unclosed fifth box',float(u),float(U),float(z),float(Z),float(best),passes))
        if U-u>=Z-z:
            m=(u+U)/2
            stack.extend([(u,m,z,Z,depth+1),(m,U,z,Z,depth+1)])
        else:
            m=(z+Z)/2
            stack.extend([(u,U,z,m,depth+1),(u,U,m,Z,depth+1)])
    return passes


def verify():
    entries = json.loads((HERE/'cuts.json').read_text())
    mu, split = (1-EPSILON)/2, F(0)
    rows_count = boxes_count = 0
    for lo,hi,left,right,n,g,cuts in entries:
        lo,hi,left,right = map(F,(lo,hi,left,right))
        if not (0<=lo<=mu<hi<=1 and split==left<right<=1):
            raise ValueError('gap or invalid marginal cell')
        if split and (lo,hi)!=current:
            raise ValueError('mismatched split intervals')
        current = lo,hi
        split = right
        if right==1:
            mu, split = hi, F(0)
        if not (type(n) is int and type(g) is int and 1<=g<=n<=10000):
            raise ValueError('invalid slope partition')
        cell = marginal(lo,hi,left,right)
        rows = groups_for(cell,n,g)
        if len(cuts)!=len(rows):
            raise ValueError('wrong number of fifth-ray separators')
        rows_count += len(rows)
        for row,cut in zip(rows,cuts):
            boxes_count += boxes(cell,row,tuple(map(F,cut)))
    if mu!=1 or split:
        raise ValueError('incomplete marginal cover')
    print(f'PASS leakage <= {EPSILON}, {len(entries)} marginal cells, '
          f'{rows_count} separators, {boxes_count} fifth-ray boxes')


if __name__ == '__main__':
    verify()
