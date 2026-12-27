"""Unit-disk count by exact rational winding and independent manuscript checks."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import comb
from pathlib import Path

UNITS = 1 << 128
P7 = [-1, -147, -8094, -118522, -250387, 457241, -118041, 1024]


def check(c, msg):
    if not c:
        raise ValueError(msg)


def read_intervals(raw):
    data = json.loads(raw)
    check(type(data.get('bits',128)) is int and data.get('bits',128)==128,'coefficient scale')
    p = data['p']
    check(type(p) is list and len(p) == 82, 'expected 82 coefficient boxes')
    for pair in p:
        check(type(pair) is list and len(pair) == 2 and
              all(type(a) is int for a in pair) and pair[0] <= pair[1],
              'malformed coefficient enclosure')
    check(p[-1][0] <= UNITS <= p[-1][1] and p[-1][0] > 0, 'leading term')
    return p


def circle(n):
    """Four counterclockwise rational quadrant charts, omitting right ends."""
    for k in range(4):
        for j in range(n):
            a,b,d = n*n-j*j,2*j*n,n*n+j*j
            for _ in range(k):
                a,b = -b,a
            yield a,b,d


def evaluate(a,point):
    """Evaluate a[0] z^deg + ... + a[deg] at (x+iy)/d exactly."""
    x,y,d = point
    r,s,t = a[0],0,1
    for c in a[1:]:
        t *= d
        r,s = x*r-y*s+t*c, x*s+y*r
    return r,s,t


def crossing(u,v):
    """Intersection number of an oriented edge with the positive real axis."""
    x,y = u
    r,s = v
    check(y != 0 and s != 0, 'vertex on crossing line')
    if (y>0) == (s>0):
        return 0
    det = x*s-r*y
    check(det != 0, 'edge contains origin')
    return (1 if det>0 else 0) if s>0 else (-1 if det<0 else 0)


def winding(p, n=256):
    # Input order is ascending for p, hence descending for the reversal.
    check(type(n) is int and n>=1 and p and p[-1][0]>0,'degree or chart')
    a = [l+h for l,h in p]
    e = sum(h-l for l,h in p)
    k = sum((len(a)-1-j)*abs(c) for j,c in enumerate(a))
    fee = e + (2*k+n-1)//n
    vertices, margin = [], []
    for z in circle(n):
        r,s,d = evaluate(a,z)
        m = max(abs(r),abs(s))//d - fee
        check(m>0,'insufficient winding separation')
        margin.append(m)
        # Multiply by 2+i to avoid a real-axis vertex, then drop positive scales.
        vertices.append((2*r-s,r+2*s))
    edges = [crossing(u,v) for u,v in zip(vertices,vertices[1:]+vertices[:1],strict=True)]
    outside = sum(edges)
    check(0<=outside<len(a),'winding range')
    return dict(inside=len(a)-1-outside, outside=outside, nodes=4*n,
                coefficient_radius=Q(e,2*UNITS), derivative_bound=Q(k,2*UNITS),
                displacement=Q(fee,2*UNITS), min_clearance=Q(min(margin),2*UNITS),
                worst_index=margin.index(min(margin)),
                crossings=[[j,c] for j,c in enumerate(edges) if c])


def sign(p, u):
    """Exact interval sign at a positive rational without polynomial division."""
    check(u>0,'positive sample required')
    a,b = u.numerator,u.denominator
    lo,hi = p[-1]
    t = 1
    for x,y in reversed(p[:-1]):
        t *= b
        lo,hi = lo*a+x*t,hi*a+y*t
    return int(lo>0)-int(hi<0)


def exterior(p):
    """Retain opposite-sign brackets for z=.9 u. No numerical root finder."""
    r = Q(9,10)
    result = []
    for l,h in [(Q(19,20),Q(3,2)),(Q(2),Q(5)),(Q(90),Q(120))]:
        s = sign(p,l/r)
        check(s*sign(p,h/r)==-1,'finite root signs')
        for _ in range(100):
            mid = (l+h)/2
            for v in (mid,(l+mid)/2,(h+mid)/2):
                t = sign(p,v/r)
                if t==s:
                    l = v
                    break
                if t==-s:
                    h = v
                    break
            else:
                break
        check(r<l<h and sign(p,l/r)==s and sign(p,h/r)==-s,'isolated interval')
        if result:
            check(result[-1]['upper']<l,'disjoint intervals')
        result.append(dict(lower=l,upper=h,left_sign=s,right_sign=-s))
    return result


def cosine_boxes(p):
    """Enclose coefficients of |p|^2 in cos(k theta), denominator UNITS^2."""
    vals = []
    for j in range(len(p)):
        lo,hi = 0,0
        for a,b in zip(p[:len(p)-j],p[j:],strict=True):
            v = [x*y for x in a for y in b]
            lo += min(v)
            hi += max(v)
        vals.append([2*lo,2*hi] if j else [lo,hi])
    return vals


def lower_bound(p):
    bands = cosine_boxes(p)
    denom = UNITS**2
    kappa = -bands[1][1] - sum(j*j*max(0,u) for j,(_,u) in enumerate(bands) if j>1)
    check(kappa>0,'minimum at +1 not certified')
    L,H = sum(a for a,b in p),sum(b for a,b in p)
    check(L*H>0,'possible zero at +1')
    floor = Q(min(L*L,H*H),denom)
    b2 = Q(sum(j*j*max(abs(l),abs(h)) for j,(l,h) in enumerate(bands)),denom)
    fee = b2*Q(22,7)**2/(2*8192**2)
    check(floor-fee>Q('1300.38'),'deflated denominator')
    return dict(cosine_scale=denom, cosine_intervals=bands, growth_floor=Q(kappa,denom),
                p_at_one=[Q(L,UNITS),Q(H,UNITS)], minimum_lower=floor,
                derivative2=b2, interpolation_charge=fee, deflated_lower=floor-fee)


def schur(a):
    """Rational polynomial reduction. Each step scales to a monic or constant term."""
    q = list(map(Q,a))
    history = []
    while len(q)>1:
        check(q[-1] and abs(q[0])!=abs(q[-1]),'degenerate Schur step')
        interior = abs(q[0])<abs(q[-1])
        ratio = q[0]/q[-1] if interior else q[-1]/q[0]
        b = [x-ratio*y for x,y in zip(q,reversed(q),strict=True)]
        history.append(dict(degree=len(q)-1, interior=interior, ratio=ratio, gap=1-abs(ratio)))
        check((b[0] if interior else b[-1])==0,'failed degree reduction')
        q = b[1:] if interior else b[:-1]
        check(q[-1]!=0,'extra degree loss')
        q = [x/q[-1] for x in q]
    check(q[0]!=0,'zero Schur constant')
    inside = sum(r['interior'] for r in history)
    return dict(inside=inside,outside=len(a)-1-inside,
                min_gap=min(r['gap'] for r in history),steps=history)


def model(p):
    a = [0]*74+P7
    cost = []
    for (lo,hi),v in zip(p,a,strict=True):
        err = max(abs(1024*lo-v*UNITS),abs(1024*hi-v*UNITS))
        check(2*err<UNITS,'nearest rounding ambiguous')
        cost.append(Q(err,1024*UNITS))
    eps = sum(cost)
    check(eps<Q('.001347'),'model perturbation')
    red = schur(a)
    check(red['inside']==78 and red['min_gap']>Q('.01264'),'model Schur count')
    cuts = [(Q(-1,4),Q(-1,5)),(Q(-1,16),Q(-1,20)),(Q(10,9),Q(2)),(Q(3),Q(4)),(Q(111),Q(112))]
    signs=[]
    for x,y in cuts:
        vals = [sum(t*r**k for k,t in enumerate(P7)) for r in (x,y)]
        check(x<y and vals[0]*vals[1]<0,'missing real sign change')
        signs.append(dict(left=x,right=y,values=vals))
    m,r = Q(-1,80),Q(1,64)
    boxes = sorted(cuts+[(m-r,m+r)])
    check(all(t[1]<u[0] for t,u in zip(boxes,boxes[1:])),'overlapping root sets')
    poly = [sum(P7[i]*comb(i,j)*m**(i-j)*r**j for i in range(j,8)) for j in range(8)]
    rest = sum(abs(x) for j,x in enumerate(poly) if j!=2)
    check(abs(poly[2])>Q('.95') and rest<Q('.649'),'quadratic domination')
    floor = (1-abs(m)-r)**2
    for i,(x,y) in enumerate(cuts):
        g = 1-max(abs(x),abs(y)) if i<2 else x-1
        check(g>0,'interval on wrong side')
        floor *= g
    check(floor>Q('16.23')>eps,'model separation')
    return dict(numerators=a,denominator=1024,errors=cost,perturbation=eps,schur=red,
                real_brackets=signs,disc_center=m,disc_radius=r,disc_coefficients=poly,
                disc_remainder=rest,modulus_lower=floor)


def run(polys,out):
    raw = polys.read_bytes()
    p = read_intervals(raw)
    wind = winding(p)
    check((wind['inside'],wind['outside'])==(78,3),'winding count')
    cert = dict(status='PASS_CONDITIONAL',polys_sha256=sha256(raw).hexdigest(),
                coefficient_units=UNITS, winding=wind, denominator=lower_bound(p),
                finite_exterior=exterior(p), model=model(p))
    out.mkdir(parents=True,exist_ok=True)
    (out/'certificate.json').write_text(json.dumps(cert,sort_keys=True,indent=2,default=str)+'\n')
    print('PASS_CONDITIONAL direct winding',wind['inside'],wind['outside'])
    print('Minimum squared modulus, deflated', cert['denominator']['deflated_lower'])
    return cert


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--polys',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    run(**vars(parser.parse_args()))
