"""Refined launch error in original-label bins, split at amplitude zero."""
from fractions import Fraction as Q
from math import lcm
from nodes import RAW,HERE,check,schedule
from everywhere import cut,cardinal
import json


def ceiling(value):
    a=float(value)
    if a<value:
        import math
        a=math.nextafter(a,math.inf)
    check(a>=value>=0,'positive rounding')
    return a


def bound(row,n):
    # Exact radial Chebyshev evaluations at every edge, plus chord error.
    d=lcm(*(x.denominator for x in row))
    coeff=[int(x*d) for x in row]
    degree=len(row)-1
    j2=sum(k*k*abs(v) for k,v in enumerate(coeff))
    j4=sum(k*k*(k*k-1)*abs(v) for k,v in enumerate(coeff))
    ans=[]
    for i in range(n+1):
        a,b=1,2*i-n
        z=coeff[0]
        for j in range(1,degree+1):
            z=n*z+coeff[j]*b
            a,b=b,2*(2*i-n)*b-n*n*a
        ans.append(Q(abs(z),d*n**degree))
    result=[]
    for i in range(n):
        r=max(abs(2*i-n),abs(2*i+2-n))
        error=Q(j4,6*n*n*d)
        if r<n:error=min(error,Q(j2,d*(n*n-r*r)))
        result.append(max(ans[i],ans[i+1])+error)
    return result


def initial(box,folder,n=4096):
    actual=json.loads((folder/(box['id'][0]+'launch.json')).read_bytes())
    base=cut(box)
    output=[]
    for channel in range(2):
        diffs=[[Q(x-y,RAW) for x,y in zip(row+[0]*(len(other)-len(row)),other,strict=True)]
            for row,other in zip(actual[channel],base[channel],strict=True)]
        constant=diffs[0]
        slope=[[8*(v-u)/Q(i) for u,v in zip(constant,row)] for i,row in enumerate(diffs[1:],1)]
        power=[[sum(c*x for c,x in zip(weights,vec))/5040 for vec in zip(*slope,strict=True)]
               for weights in zip(*cardinal(1),strict=True)]
        extra=sum(sum(map(abs,r)) for r in power[1:])
        # A global constant and a radial slope. Use the log conversion on their sum.
        cost=sum(map(abs,constant))
        normalized=[v+extra for v in bound(power[0],n)]
        factor=1/(1-cost-max(normalized)) if channel==0 else Q(1)
        check(factor>=1,'log density')
        output.append(([ceiling(cost*factor)]*n,[ceiling(v*factor) for v in normalized]))
    return list(zip(*output,strict=True))


def polygon(n):
    check(n%128==0,'polygon grid')
    a=json.loads((HERE.parent/'weight.json').read_text())
    k=n//128
    v=[Q(a[i//k]*(k-i%k)+a[i//k+1]*(i%k),k*10000) for i in range(n)]+[Q(a[-1],10000)]
    return [ceiling(max(x,y)) for x,y in zip(v,v[1:])]
