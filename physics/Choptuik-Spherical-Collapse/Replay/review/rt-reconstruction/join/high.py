"""Independent checks of the exterior tiling, multiplier masses and tails."""
from fractions import Fraction as Q
from hashlib import sha256
import json

from gaps import COARSE, MU, need, parse, weights
from transport import R

SECTORS = 'abcdefgzho'
CONFIG = {'primary': (58,174,(20,60,6,25), 'abcdefg'),
          'sharp': (26,78,(1,1), 'zho')}
FIELD = dict(zip(SECTORS,(1,2,2,3,3,4,4,1,2,2),strict=True))


def up(x,bits):
    step = 1<<bits
    return Q(-((-x*step)//1),step)


def quadratic(v):
    """Four times the primary homogeneous quadratic polynomial."""
    a,b,c,d,e,f,g = v
    return (4*a*(b-d)-8*b*e+8*f*g, a*a-4*a*c+8*b*b-4*c*c,
            4*(f*f-g*g-b*b)-a*a+4*a*c, 8*(b*f-c*g))


def constraint(v,w):
    a,b,c,d,e,f,g = v
    z,h,o = w
    return (4*(b-d)*z-(2*a+4*e)*h+4*(b+d)*o,
            (2*a-4*c)*z+(8*b-4*c-2*a)*(h+o))


def derivative(v,k):
    if k>=7:
        return constraint(v, [int(i==k-7) for i in range(3)])
    e = [int(i==k) for i in range(7)]
    forward = quadratic([x+y for x,y in zip(v,e,strict=True)])
    backward = quadratic([x-y for x,y in zip(v,e,strict=True)])
    need(all((x-y)%2==0 for x,y in zip(forward,backward)), 'polarization')
    return tuple((x-y)//2 for x,y in zip(forward,backward))


def bilinear():
    """Bilinear constants follow by polarization on sector units."""
    for k,s in enumerate(SECTORS):
        norm = max(sum(map(abs,derivative([int(i==j) for i in range(7)],k)))
                   for j in range(7))
        # Primary derivative represents 2B times 4, sharp represents B^sharp times 4.
        need(Q(norm,8 if k<7 else 4)==(1,3,1,Q(1,2),1,1,1,1,2,3)[k],
             'bilinear norm',s)


def masses(raw):
    """Evaluate the convolution kernel norm in each input sector from RefA."""
    need(sha256(raw).hexdigest()==COARSE,'high coarse hash')
    source = parse(raw,32,70,41,101)
    need(next(source)==MU,'coarse scale')
    table = {}
    for f,m,row in source:
        for n,x,y in row:
            index = 0 if f==1 else 1+2*(f-2)+n%2
            for part,c in enumerate((x,y)):
                if c:
                    table.setdefault((m,n,part),[0]*7)[index] = c
    vt,vr = weights(65,64,41),weights(5,4,101)
    den = (1<<72)*64**40*4**100
    result = {}
    for k,s in enumerate(SECTORS):
        values = [0]*(4 if k<7 else 2)
        for (m,n,_),v in table.items():
            for i,d in enumerate(derivative(v,k)):
                values[i] += abs(d)*vt[m]*vr[n]
        result[s] = [Q(x,den) for x in values]
    return result


def tail(s,components,prices):
    """Return upper rounded far and omitted costs, including both axes."""
    far = omitted = Q(0)
    a,b,c,d,e,f,g,z,h,o = [int(x==s) for x in SECTORS]
    div = (0,a+2*c,-a,2*g) if len(components)==4 else (0,z)
    for i,(C,H,mult) in enumerate(zip(components,prices,div,strict=True)):
        stride = 2 if i==0 else 1
        q = R**(-stride)
        gap = min(Q(800-40,2), MU*(2400-121+1-stride))
        factor = Q(H,prices[FIELD[s]-1])*Q(17,12)*(1+q)/(1-q)
        G = 2*MU*abs(mult)/(1-R**-2)
        far += factor*(C+G/R)/gap
        omitted += factor*G/(R**123*MU)
    return up(far,50),up(omitted,65)


def tile(s,rows,record,M,N):
    # One integer per signed time partner pair. Each bit represents one
    # nonnegative radial index of the requested parity.
    field = FIELD[s]
    tp,rp = int(field==4),int(s in 'acegzo')
    coverage = [0]*800
    highest = -1
    for l,r,p,q,x in rows:
        need(0<=l<=r<800 and 0<=p<=q<2400 and x>=0, 'rectangle bounds')
        need(l%2==r%2==tp and p%2==q%2==rp,'parity')
        need(l>=M or p>=N, 'low input')
        need(p==q or p>=123,'moving reflection edge')
        marked = ((1<<((q-p)//2+1))-1) << (p//2)
        for m in range(l,r+1,2):
            need(not (coverage[m]&marked),'overlap',s,m)
            coverage[m] |= marked
        highest = max(highest,x)
    count = 0
    for m in range(tp,800,2):
        mask = (1<<1200) - (1<<(N//2 if m<M else 0))
        need(coverage[m]==mask,'tiling',s,m)
        count += coverage[m].bit_count()*(2 if m else 1)
    need(record['boxes']==len(rows) and record['count']==count,'coverage count',s)
    need(tuple(record['extremal'])+(highest,) in rows,'peak locator')
    inside = Q(highest,1<<42)
    need(inside==Q(record['inside']),'interior maximum')
    return inside,count


def exterior(folder,coarse):
    bilinear()
    ck = masses(coarse)
    boxes = (folder/'boxes.txt').read_bytes()
    receipt = json.loads((folder/'certificate.json').read_bytes())
    need(receipt['input_sha256']==COARSE and receipt['boxes_sha256']==sha256(boxes).hexdigest(),
         'exterior hashes')
    groups = {s:set() for s in SECTORS}
    for line in boxes.splitlines():
        k,l,r,p,q,x = map(int,line.split())
        need(0<=k<10,'unknown sector')
        sector = groups[SECTORS[k]]
        need((l,r,p,q,x) not in sector,'duplicate rectangle')
        sector.add((l,r,p,q,x))
    need(sum(map(len,groups.values()))==receipt['boxes'],'box count')
    result = {}
    for name,(M,N,H,sectors) in CONFIG.items():
        summary = {}
        for s,row in zip(sectors,receipt[name],strict=True):
            need(row['sector']==s,'sector order')
            inside,count = tile(s,groups[s],row,M,N)
            far,omitted = tail(s,ck[s],H)
            need(far==Q(row['far']) and omitted==Q(row['omitted']),'infinite tail',s)
            d = max(far,inside)+omitted
            need(d==Q(row['upper']) and 0<=d<1,'exterior defect',s)
            summary[s] = dict(defect=str(d), real_columns=count,
                              boxes=len(groups[s]),far=str(far),omitted=str(omitted))
        need(sum(r['real_columns'] for r in summary.values())==
             (6679113 if name=='primary' else 2873475),'exterior total')
        result[name] = summary
    return result
