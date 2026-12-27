"""Audit the positive restart payloads and correlated mass floors from raw faces."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import comb, factorial, lcm, ldexp
from pathlib import Path
import argparse,gzip,json,struct

ROOT=Path(__file__).resolve().parents[2]
UNIT=1<<104
DEN=lcm(*(abs(1-j*j) for j in range(0,193,2)))
MOM=[0 if j%2 else DEN//(1-j*j) for j in range(193)]


def require(ok,label):
    if not ok:
        raise ValueError(label)


def binary(n,d):
    # Direct quantization on a 53-significand-bit grid. All nonzero results are normal.
    if not n:
        return (0.,0.)
    a=abs(n)
    e=a.bit_length()-d.bit_length()
    if a<<max(0,-e)<d<<max(0,e):
        e-=1
    require(-1022<=e<1023,'binary domain')
    q,r=divmod(a<<max(0,52-e),d<<max(0,e-52))
    require(2**52<=q<2**53,'binary significand')
    l,h=ldexp(q,e-52),ldexp(q+bool(r),e-52)
    return (l,h) if n>0 else (-h,-l)


def diffs(v):
    while v:
        yield v[0]
        v=[b-a for a,b in zip(v,v[1:])]


def newton(v,a,b):
    # Recursively evaluate the Newton series at t=a+b lambda.
    forward=list(diffs(v))
    p=[forward.pop()]
    for k in reversed(range(8)):
        p=[((a-k)*x+b*y)/(k+1) for x,y in zip(p+[0],[0]+p)]
        p[0]+=forward[k]
    return p


@cache
def transform(x,y):
    a,b=(x+y)/2,(y-x)/2
    cols=[newton([int(i==j) for i in range(9)],a,b) for j in range(9)]
    d=lcm(*(v.denominator for col in cols for v in col))
    matrix=[[int(u*d) for u in row] for row in zip(*cols)]
    for i in range(9):
        for k in range(9):
            val=sum(c*j**i for j,c in enumerate(matrix[k]))
            require(val==(comb(i,k)*a**(i-k)*b**k*d if k<=i else 0),'Newton transform')
    return matrix,d


def density(v,x,y):
    # De Casteljau ordinates via Newton recursion directly in Bernstein form.
    f=list(diffs(v))
    b=[F(f[-1])]
    for k in reversed(range(8)):
        deg=len(b)
        b=[f[k]+((x-k)*(deg-i)*a+(y-k)*i*c)/(deg*(k+1))
           for i,(a,c) in enumerate(zip(b+[0],[0]+b))]
    return min(b)/(DEN*UNIT)


def exp_lower(t,n):
    require(t>0 and n%2==1,'exponential')
    return sum((-t)**i/factorial(i) for i in range(n+1))


def read(path):
    return json.loads(path.read_bytes())


def faces(folder,g,meta,nodes):
    n=meta['n']
    parts=1+(meta['split']<n)
    out=[]
    for i in range(8*parts+1):
        tag=str(i//parts) if i%parts==0 else f'{i}_2'
        label=f'stage4-clock/{g}/{tag}/{n-1:04}.gz'
        data=gzip.decompress((folder/label).read_bytes())
        digest,speed=nodes[label]
        a,b=meta['speeds']
        require(digest==sha256(data).hexdigest() and
                speed==F(a*(8*parts-i)+b*i,8*parts*(1<<24)),'terminal phase or speed')
        fields=json.loads(data)
        cols=[]
        for rows in fields[:2]:
            require(1<=len(rows)<=17 and all(len(row)<=193 for row in rows),'dimensions')
            cols.extend(map(sum,zip(*(row+[0]*(193-len(row)) for row in rows))))
        out.append(cols+[sum(x*y for x,y in zip(cols,MOM))])
    return [list(zip(*out[8*p:8*p+9])) for p in range(parts)]


def rows(w):
    pos=w/'positive'
    nodes={}
    with (pos/'products/nodes.jsonl').open() as stream:
        for line in stream:
            name,pin,v,_=json.loads(line)
            nodes[name]=pin,F(v)
    groups=read(pos/'products/groups.json')
    paths=read(pos/'paths.json')
    handoff=read(w/'turn/handoff.json')['positive']['groups']
    cert=read(pos/'crossing/certificate.json')
    data=gzip.decompress((pos/'crossing/leaves.jsonl.gz').read_bytes())
    require(sha256(data).hexdigest()==cert['leaves_sha256'],'leaves')
    by_group=[[] for _ in groups]
    for line in data.splitlines():
        row=json.loads(line)
        require(0<=row['g']<len(groups),'group')
        by_group[row['g']].append(row)
    require(len(groups)==len(handoff)==47,'group count')
    count=packets=total=0
    mass=radius=None
    for g,meta in enumerate(groups):
        parts=faces(ROOT/'tmp',g,meta,nodes)
        packets+=8*len(parts)+1
        lo,hi=map(F,meta['x'])
        require([lo,hi]==list(map(F,handoff[g]['x'])) and g==meta['g'],'group endpoints')
        prev=0
        for row in by_group[g]:
            j,d=row['j'],row['d']
            a,b=F(j,d),F(j+1,d)
            require(a==prev<b<=1,'coverage')
            prev=b
            index=int(a*meta['bins'])
            require(b*meta['bins']<=index+1,'bin boundary')
            log,momentum=map(F,paths[f'g{g}b{index}']['terminal'])
            require(0<=log<F('.000277')<F(1,2000) and 0<=momentum<F('.000262')<F(1,2500),
                    'restart gate')
            p=int(a*len(parts))
            x,y=8*(a*len(parts)-p),8*(b*len(parts)-p)
            require(0<=x<y<=8,'patch seam')
            z=parts[p]
            matrix,scale=transform(x,y)
            raw=bytearray()
            for cols in (z[:193],z[193:386]):
                for vector in matrix:
                    for col in cols:
                        num=sum(i*v for i,v in zip(vector,col,strict=True))
                        raw.extend(struct.pack('<dd',*binary(num,scale*UNIT)))
            require(sha256(raw).hexdigest()==row['input'],'restart hash')
            den=density(z[-1],x,y)
            speeds=meta['speeds']
            speed=max((1-r)*speeds[0]+r*speeds[1] for r in (a,b))/(1<<24)
            tau=(240+meta['n']*speed)/500
            # Use different Taylor orders and no intermediate decimal floors.
            e,D,r,c=map(F,row['bounds'])
            require(0<tau<3 and 0<e<=den*exp_lower(F(1,2000),9) and
                    0<D<=e*exp_lower(tau,37),'density, clock')
            phase=lo+(hi-lo)*b
            require(phase==F(row['phase_upper']),'correlated phase')
            base=(1-F('1.12e-15'))/(F('100.154')*F('.0000151')*phase)
            steps,boxes=row['values'][:2]
            total+=boxes
            s=F(float.fromhex(row['values'][19]))
            jhigh=F(float.fromhex(row['values'][22]))
            require(jhigh<0 and 0<steps<=row['grid'][-1] and
                    boxes==steps*(row['grid'][-2]+1),'crossing')
            sq=D*D*s
            require(base>1 and F('.00411136')<r and r*r<=sq and
                    F('.03010450')<c and (2*c)**230<=sq**115*base**86,'mass floor')
            mass=min(mass or c,c)
            radius=min(radius or r,r)
            count+=1
        require(prev==1,'incomplete group')
    require((packets,count,total)==(575,992,4329504330),'totals')
    return dict(packets=packets,leaves=count,restarted_intervals=count*2*9*193,
                boxes=total,radius_min=str(radius),mass_min=str(mass),
                status='PASS_RESTART_GIVEN_TRACES_AND_LEAF_INCLUSIONS')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--work',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    report=rows(args.work)
    print(report)
    args.out.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
