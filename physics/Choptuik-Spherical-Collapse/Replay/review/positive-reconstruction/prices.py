"""Continuum defects with affine clocks, phase refinement and exact face jumps."""
from atlas import (HERE,RAW,groups,check,patches,F,dump,read,schedule,terminal,
                   digest,prefix,suffix,STEP)
from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
from math import comb,factorial
import gzip,json,multiprocessing,sys,argparse

sys.path.insert(0,str(HERE.parent/'negative-independent'))
import defects as poly

UNIT=1<<104
LEB=F('10.976')
TERMINAL='4d71c76ea53d96f77d5fa8a06337fdfaed450af9358bd3194db142681c75b203'


def alias_fees():
    # Reproduce each power of the phase on the nodes. Bound interpolation
    # errors on closed dyadic intervals, including the additional clock order.
    M,q=poly.ORD
    check(q>0 and factorial(8)%q==0,'cardinal scale')
    tests=[poly.bernstein([F(x,q) for x in row],128) for row in zip(*M)]
    from math import lcm
    m=lcm(*(d for v,d in tests))
    bound=F(max(map(sum,zip(*[[x*(m//d) for x in row] for row,d in tests]))),m)
    check(bound<LEB,'interpolation operator norm')
    fees=[]
    for k in range(9,66):
        rem=[-sum(x*y**k for x,y in zip(coeff,poly.NODES))/q for coeff in M]
        rem+=[F(0)]*(k-9)+[F(1)]
        v,d=poly.bernstein(rem,64)
        fees.append(F(-(-max(v)*(1<<72)//d),1<<72))
    check(len(fees)==57 and max(fees)<F('.588'),'phase extrema')
    return fees


def advection(row,s):
    # (y-1)d/dy+s on the shifted Chebyshev coefficients of one time row
    tail=out=0
    for i in range(len(row)-1,-1,-1):
        out+=abs((s+i)*row[i]+(2 if i else 1)*tail)
        tail=-tail-i*row[i]
    return out


def order_eight(samples,f):
    column,d=poly.ORD
    norm=0
    for plane in zip_longest(*(z[f] for z in samples),fillvalue=[]):
        row=poly.transform(column[8],zip_longest(*plane,fillvalue=0))
        norm+=advection(row,f)
    return F(norm,d*UNIT)


def continuum(samples,lo,hi,fees):
    masses=poly.masses(samples,False)
    major=poly.majorants(masses)
    # Keep absolute speed slope for a decreasing as well as increasing clock.
    c,b=(lo+hi)/2,abs(lo-hi)/2
    for f in [0,1]:
        coeff=poly.conv(major[f+5],[c,b])
        if b:coeff[9]+=b*order_eight(samples,f)
        major[f+5]=coeff
    check(len(major[-1])==66 and min(lo,hi)>0,'degree or clock')
    return [sum(x*y for x,y in zip(row[9:],fees)) for row in major]


def face(packet,side):
    return [[sum(a[::2])+side*sum(a[1::2])
             for a in zip_longest(*p,fillvalue=0)] for p in packet[:2]]


def restrict(trace,at):
    # Parent interpolation at t in [0,8]. Use one rational denominator.
    if at.denominator==1:
        return trace[int(at)]
    p,d=at.numerator,at.denominator
    check(0<=p<=8*d,'parent domain')
    from math import prod
    den=factorial(8)*d**8
    a=[(-1)**j*comb(8,j)*prod(p-k*d for k in range(9) if k!=j) for j in range(9)]
    check(all(sum(x*j**k for j,x in enumerate(a))==den*at**k for k in range(9)),
          'restriction basis')
    return [[F(x,den) for x in poly.transform(a,zip_longest(*(row[f] for row in trace),fillvalue=0))]
            for f in (0,1)]


def body(name):
    packet=gzip.decompress((TREE/name).read_bytes())
    check(sha256(packet).hexdigest()==PRICES[name][0],'node digest '+name)
    return json.loads(packet)


def incoming(g,i,part):
    if g<0 and i==0:
        return [[[UNIT],read(TREE/f'stage4-late/{(8*(-g-1)+j)*STEP}/cut.json')[1]]
                for j in range(9)]
    if g<0:
        names=prefix(-1-g,i-1)
    else:
        a=ATLAS[g]
        if not i:
            names=prefix(a['fit'],239)
        else:
            parent=part if i>a['split'] else 0
            names=[v for v,b in suffix(a,i-1,parent)]
    tail=[face(body(name),1) for name in names]
    if g>=0 and i==0:
        lo,hi=map(F,a['x'])
        return [restrict(tail,lo-8*a['fit']+(hi-lo)*j/8) for j in range(9)]
    if g>=0 and i==a['split']:
        return [restrict(tail,F(j+8*part,2)) for j in range(9)]
    return tail


def price(job):
    (g,i,part),chart=job
    trace=incoming(g,i,part)
    low,high=chart[0][1],chart[-1][1]
    nodes=[]
    samples=[]
    for j,((name,v),pre) in enumerate(zip(chart,trace,strict=True)):
        packet=body(name)
        samples.append(packet)
        h,speed,row=PRICES[name]
        check(v==F(speed)==low+(high-low)*j/8 and len(row)==7 and min(row)>=0,'speed')
        cost=[F(x,(1<<145)*(v.denominator if k>=5 else 1)) for k,x in enumerate(row)]
        for a,b in zip(face(packet,-1),pre,strict=True):
            cost.append(F(sum(abs(x-y) for x,y in zip_longest(a,b,fillvalue=0)),UNIT))
        nodes.append(cost)
    alias=continuum(samples,low,high,FEES)
    total=[max(col)*LEB for col in zip(*nodes,strict=True)]
    for k,x in enumerate(alias):
        total[k]+=x
        if k>=5:total[k]/=min(low,high)
    return [g,i,part,[poly.dec(x) for x in total]]


def load_nodes(path,atlas,partial=False):
    data={}
    jobs=schedule(atlas)
    with path.open() as f:
        for line,(name,v) in zip(f,jobs,strict=not partial):
            if partial and not line.endswith('\n'):break
            k,h,s,c=json.loads(line)
            check(k==name and s==str(v) and len(h)==64,'schedule mismatch')
            data[k]=(h,s,c)
    return data


def run(raw,folder,jobs,dest,pilot):
    global TREE,PRICES,ATLAS,FEES
    TREE=raw
    ATLAS=groups(raw)
    check(ATLAS==read(folder/'groups.json'),'atlas')
    PRICES=load_nodes(folder/('nodes.partial' if pilot else 'nodes.jsonl'),ATLAS,pilot)
    if not pilot:
        check(terminal(ATLAS,PRICES)==TERMINAL,'trapping input identities')
    FEES=alias_fees()
    work=[job for job in patches(ATLAS) if not pilot or job[0][0]<pilot and all(
          k in PRICES for k,v in job[1])]
    print('phase patches',len(work),flush=True)
    with multiprocessing.get_context('fork').Pool(jobs) as pool:
        rows=[]
        for j,line in enumerate(pool.imap(price,work,3),1):
            rows.append(line)
            if not j%500:print('completed',j,flush=True)
    dump(dest,dict(charts=rows,fees=list(map(str,FEES)),partial=bool(pilot)))
    print('PASS charges',len(rows),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--raw',type=Path,default=RAW)
    p.add_argument('--folder',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=20)
    p.add_argument('--pilot',type=int,default=0)
    a=p.parse_args()
    run(a.raw,a.folder,a.jobs,a.out,a.pilot)
