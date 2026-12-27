"""Rational enclosure of interpolation remainders and all closed-chart defects."""
import argparse,json,math
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from math import comb,factorial,lcm
from nodes import check,HERE,PREC,RAW,digest,paths,schedule
from everywhere import D,FAC,cardinal,product

SCALE=10**60


def up(x):
    return -(-x.numerator//x.denominator)


def bernstein(coeff):
    # Homogenize x=(V-U) at U+V=1, then clear all denominators.
    n=len(coeff)-1
    row=[Q(0)]*(n+1)
    for i,c in enumerate(coeff):
        if c:
            for j in range(i+1):
                for k in range(n-i+1):
                    row[j+k]+=Q(c*(-1)**(i-j)*comb(i,j)*comb(n-i,k),comb(n,j+k))
    return row


def bound(polys,depth):
    # Control the vector 1-norm by midpoint subdivision of joint Bernstein data.
    a=[bernstein(poly) for poly in polys]
    n=len(a[0])-1
    den=lcm(*(x.denominator for row in a for x in row))
    def recur(rows,level):
        if not level:return max(sum(map(abs,v)) for v in zip(*rows,strict=True))
        left=[];right=[]
        for r in rows:
            l=[];h=[]
            for i in range(n+1):
                l.append(r[0]<<(n-i))
                h.append(r[-1]<<(n-i))
                r=[u+v for u,v in zip(r,r[1:])]
            left.append(l);right.append(h[::-1])
        return max(recur(left,level-1),recur(right,level-1))
    return Q(recur([[int(x*den) for x in row] for row in a],depth),den<<(n*depth))


@lru_cache(None)
def caps():
    def lagrange(start):
        return [[Q(x,factorial(8-start)) for x in row] for row in cardinal(start)]
    card=lagrange(0)
    Leb=bound(card,7)
    slope=bound(lagrange(1),7)
    check(10<Leb<Q('10.976') and slope==255,'cardinal')
    error=[]
    for i in range(66):
        a=[-sum(Q(j-4,4)**i*row[k] for j,row in enumerate(card)) for k in range(9)]
        a+=[0]*max(0,i-8)
        a[i]+=1
        error.append(bound([a],6))
    check(max(error)<Q('.588') and not any(error[:9]),'alias')
    # Use a common dyadic ceiling for fast products.
    return Leb,slope,[up(v*2**64) for v in error]


def majorants(arr,left,right):
    a=[arr[i:i+9] for i in range(0,72,9)]
    L,M,W,K,N,G,Dd,C=a
    _,_,e=caps()
    def price(*terms,linear=0):
        val=0
        for factor,poly in terms:
            val+=Q(factor*sum(t*w for t,w in zip(poly[9:],e[9:])),D**((len(poly)-1)//8))
        return Q(val+linear*e[9],1<<64)
    # beta polynomial uses the same denominator D as the fields.
    u=(left+right)*D/2
    v=abs(left-right)*D/2
    check(u.denominator==v.denominator==1,'clock lattice')
    B=[int(u),int(v)]+[0]*7
    H=product(K,N,N,L,G)
    S=product(B,C,L)
    return [0,price((1,product(L,W))),
            price((1,product(K,K,N)),(Q(1,2),product(K,W))),
            price((1,H)),price((1,product(K,K,Dd)),(Q(2,3),product(K,H))),
            price((1,product(S,Dd)),linear=v*arr[72]/D**2),
            price((2,product(S,N,H)),(3,product(S,L,N,Dd)),linear=v*arr[73]/D**2)]


def inputs(path):
    result={}
    for line in path.open():
        try:
            name,h,a,b,sha,*values=json.loads(line)
        except json.JSONDecodeError:
            if not line.endswith('\n'):break
            raise
        check(name not in result and min(values)>=0 and len(values)==7,'nodal row')
        result[name]=(h,Q(a,b),sha,values,b)
    return result


def price(box,entry,table):
    key,ids,fields,jumps=entry
    check(box['id']==key and len(fields)==74 and len(ids)==9,'chart order')
    leb,slope,_=caps()
    prices=[]
    for (name,h,b),sha in zip(box['nodes'],ids,strict=True):
        step,speed,s,nums,den=table[name]
        check((step,speed,s)==(h,b,sha),'node identity')
        prices.append([Q(t,den<<(PREC+1)) for t in nums])
    a,b=box['nodes'][0][-1],box['nodes'][-1][-1]
    alias=majorants(fields,a,b)
    costs=[leb*max(r)+t for r,t in zip(zip(*prices,strict=True),alias,strict=True)]
    costs[5]/=min(a,b)
    costs[6]/=min(a,b)
    js=[[Q(x)/RAW for x in v] for v in jumps]
    costs+=[leb*max(j) for j in js]
    extra=[Q(0),Q(0)]
    if 'cut' in key and int(key.split(':')[1])<3:
        costs[6]=leb*prices[0][6]+alias[6]
        extra[0]=slope*max(8*prices[j][6]/j for j in range(1,9))
        costs[8]=leb*js[1][0]
        extra[1]=slope*max(8*js[1][j]/j for j in range(1,9))
        if key.endswith(':0'):
            costs[7]=costs[8]=extra[1]=Q(0)  # launch.py handles both fields
    return [up(v*SCALE) for v in costs+extra]


def run(nodes,phase,partial=False):
    table=inputs(nodes)
    if not partial:
        check(len(table)==len(paths()),'complete nodes')
    rows={};peaks={}
    with phase.open() as f:
        for box,line in zip(schedule(),f,strict=True):
            if not all(k in table for k,h,b in box['nodes']):
                check(partial,'missing packet')
                continue
            key=box['id']
            row=price(box,json.loads(line),table)
            check(key not in rows and min(row)>=0,'distinct prices')
            rows[key]=row
            segment=key[0]+('cut' if 'cut' in key else 'start' if 'start' in key else 'end')
            p=peaks.setdefault(segment,[0]*len(row))
            peaks[segment]=list(map(max,p,row))
    if not partial:check(len(rows)==10685,'complete charts')
    return dict(scale=SCALE,count=len(rows),partial=partial,peaks=peaks,rows=rows)


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('nodes',type=Path);a.add_argument('phase',type=Path)
    a.add_argument('output',type=Path);a.add_argument('--partial',action='store_true')
    args=a.parse_args()
    result=run(args.nodes,args.phase,args.partial)
    for name,p in result['peaks'].items():print(name,*['%.2e'%(v/SCALE) for v in p])
    args.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
