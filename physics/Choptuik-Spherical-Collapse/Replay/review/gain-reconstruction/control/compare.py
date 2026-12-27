"""Exact independent post-computation comparison with the Chebyshev enclosures."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import json

POINTS = [(1,0,1),(-1,0,1),(0,1,1),(3,4,5)]


def require(c,s):
    if not c:
        raise ValueError(s)


def power_basis(point,n):
    a,b,d=point
    require(d>0 and a*a+b*b==d*d,'unit point')
    x,y=F(a,d),F(b,d)
    r,s=F(1),F(0)
    re,im=[],[]
    for _ in range(n):
        re.append(r)
        im.append(s)
        r,s=r*x-s*y,r*y+s*x
    return re,im


def scaled(z,scale):
    l,h=z
    require(type(l) is type(h) is int and l<=h,'integer pair')
    return F(l,scale),F(h,scale)


def mapped(balls,weights):
    require(len(balls)==len(weights),'basis mismatch')
    lo=hi=F(0)
    for pair,f in zip(balls,weights,strict=True):
        a,b=scaled(pair,1<<128)
        lo+=min(a*f,b*f)
        hi+=max(a*f,b*f)
    return lo,hi


def times(x,y):
    values=[a*b for a in x for b in y]
    return min(values),max(values)


def check_pair(new,control):
    l,u=max(new[0],control[0]),min(new[1],control[1])
    require(l<=u,'disjoint intervals')
    return F(u-l)


def verify_local(rec,ledger):
    require(len(ledger)==256 and rec['blocks_count']==256,'rows')
    require([row[0] for row in ledger]==list(range(256)),'index')
    require([tuple(t['point']) for t in rec['points']]==POINTS,'point list')
    require(rec['export']==118,'lattice')
    for pp,r in enumerate(rec['points']+[rec['causal']]):
        for j in range(6):
            chunks=[(row[2][pp] if pp<4 else row[1])[j] for row in ledger]
            l,h=r['squares'][j]
            require(0<l<=sum(c[0] for c in chunks)<=sum(c[1] for c in chunks)<=h,'square sum')
            # Verify the stored gain encloses sqrt(square)+sqrt(local).
            # Use the raw row sum, avoiding any second outward rounding of it.
            a=F(sum(c[0] for c in chunks),1<<118)
            b=F(sum(c[1] for c in chunks),1<<118)
            d=F(rec['local_max_units_2m192'][j],1<<192)
            p,q=scaled(r['gains'][j],1<<118)
            require(p>0 and a>0 and d>0,'positive costs')
            require(p*p<=a+d or (p*p-a-d)**2<=4*a*d,'lower gain')
            require(q*q>=b+d and (q*q-b-d)**2>=4*b*d,'upper gain')


def run(control,polys,reduction,out):
    report=(control/'certificate.json').read_bytes()
    rows=(control/'rows.json').read_bytes()
    c=json.loads(report)
    require(c['rows_hash']==sha256(rows).hexdigest(),'ledger')
    verify_local(c,json.loads(rows))
    raw=polys.read_bytes()
    table=json.loads(raw)
    second=reduction.read_bytes()
    data=json.loads(second)
    require(data['grid']==152 and table['bits']==128 and
            data['reference']==c['reference'] and data['blocks']==c['blocks']
            and data['inner']['sha256']==table['inner'],'input link')
    require(c['local_max_units_2m192']==data['inner']['max_local_192']==
            data['forward']['max_local_192'],'causal maxima')
    for j,(a,b) in enumerate(zip(c['causal']['squares'],data['forward']['H'],strict=True)):
        check_pair(scaled(a,1<<118),scaled(b,1<<152))
        require(F(data['forward']['causal'][j//2][j%2])>=F(c['causal']['gains'][j][0],1<<118),
                'small causal gain')
    require(len(table['Y'])==6,'channel count')
    checks=[]
    for r in c['points']:
        cos,sin=power_basis(r['point'],82)
        width=[]
        x,y=[scaled(t,1<<118) for t in r['p']]
        width.append(check_pair(mapped(table['p'],cos),x))
        width.append(check_pair(mapped(table['p'],sin),y))
        d0,d1=times(x,x)
        a,b=times(y,y)
        D=d0+a,d1+b
        require(D[0]>0,'zero determinant')
        width.append(check_pair(mapped(table['D'],cos),D))
        for j,ball in enumerate(r['squares']):
            width.append(check_pair(mapped(table['Y'][j],cos),times(D,scaled(ball,1<<118))))
        checks.append(len(width))
    result=dict(twisted_scalar_checks=sum(checks),causal_squares=6,local_maxima=6,
                points=POINTS,blocks=c['blocks'],reduction=sha256(second).hexdigest(),
                polys=sha256(raw).hexdigest(),control=sha256(report).hexdigest(),
                verified_row_sums=30,verified_gain_intervals=30)
    print(result)
    out.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for f in ['control','polys','reduction','out']:
        p.add_argument('--'+f,type=Path,required=True)
    run(**vars(p.parse_args()))
