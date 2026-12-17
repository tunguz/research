"""Tiny multivariate polynomial algebra over python-flint arb balls (rigorous enclosures).
A polynomial is a dict {exponent tuple: arb}."""
from flint import arb

def padd(p,q):
    r=dict(p)
    for k,v in q.items(): r[k]=r[k]+v if k in r else v
    return r
def pscale(p,c): return {k:v*c for k,v in p.items()}
def pmul(p,q):
    r={}
    for k1,v1 in p.items():
        for k2,v2 in q.items():
            k=tuple(a+b for a,b in zip(k1,k2)); t=v1*v2
            r[k]=r[k]+t if k in r else t
    return r
def ppow(p,n,nv):
    r={tuple([0]*nv):arb(1)}
    for _ in range(n): r=pmul(r,p)
    return r
def pconst(c,nv): return {tuple([0]*nv):arb(c)}
def plin(c0,coefs):
    nv=len(coefs); r={} if c0==0 else {tuple([0]*nv):arb(c0)}
    for j,c in enumerate(coefs):
        e=[0]*nv; e[j]=1; r[tuple(e)]=arb(c)
    return r
def pderiv(p,j):
    r={}
    for k,v in p.items():
        if k[j]>0:
            e=list(k); e[j]-=1; r[tuple(e)]=v*k[j]
    return r
def deg_part(p,lo,hi=99):
    return {k:v for k,v in p.items() if lo<=sum(k)<=hi}
def upper(x):
    """rigorous upper bound of |x| as an exact arb (midpoint-free)."""
    return arb(abs(x).upper())
def pmag(p,s):
    """sum |a_alpha| s^alpha  (rigorous upper bound of |p| on the box |c_j| <= s_j)."""
    tot=arb(0)
    for k,v in p.items():
        t=upper(v)
        for j,e in enumerate(k):
            if e: t=t*arb(s[j])**e
        tot+=t
    return upper(tot)
def dmag(p,s,t):
    """upper bound of |Dp(c).dc| over |c_j|<=s_j, |dc_j|<=t_j."""
    tot=arb(0)
    for k,v in p.items():
        av=upper(v)
        for j,e in enumerate(k):
            if e==0 or t[j]==0: continue
            m=av*e*arb(t[j])
            for i,ei in enumerate(k):
                ee=ei-(1 if i==j else 0)
                if ee: m=m*arb(s[i])**ee
            tot+=m
    return upper(tot)
def linfactor(p,s):
    """returns C_j such that |p(c)| <= sum_j C_j |c_j| on the box (p without constant term):
    each monomial is charged to its first variable."""
    nv=len(s); C=[arb(0)]*nv
    for k,v in p.items():
        js=[j for j,e in enumerate(k) if e]
        if not js:
            if v.is_zero(): continue
            raise ValueError('constant term')
        j=js[0]; m=upper(v)
        for i,ei in enumerate(k):
            ee=ei-(1 if i==j else 0)
            if ee: m=m*arb(s[i])**ee
        C[j]=C[j]+m
    return [upper(c) for c in C]
