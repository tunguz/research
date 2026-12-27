"""Read raw reset proposals and form terminal polynomials."""
import json,gzip
from fractions import Fraction as Q
from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
from flint import arb as R, arb_poly as P, arb_series as S, ctx

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
RAW=ROOT/'tmp'
PROFILES=ROOT/'plan/centre_cone/results'
TRIAL='100.15346556405219474910905'
H=1<<14
NODE=151000000
KNOTS=json.loads((HERE.parent/'weight.json').read_bytes())
FILES={}


def check(ok,why):
    if not ok:
        raise ArithmeticError(why)


def read(path):
    data=path.read_bytes()
    FILES[str(path.relative_to(ROOT))]=sha256(data).hexdigest()
    return json.loads(gzip.decompress(data) if path.suffix=='.gz' else data)


def decimal(v,places=36,down=False):
    x=R(v)
    a,b=map(int,(x.lower() if down else x.upper()).man_exp())
    k=(a*10**places)<<max(0,b)
    den=1<<max(0,-b)
    return str(k//den if down else -(-k//den))+'e-'+str(places)


def bounds(v):
    return [decimal(v,36,True),decimal(v)]


def ball(q):
    return R(q.numerator)/q.denominator


def times_y(row):
    a=[R(0)]*(len(row)+1)
    for j,v in enumerate(row):
        a[j]+=v/2
        a[j+1]+=v/4
        a[abs(j-1)]+=v/4
    return a


def diff(row):
    n=len(row)
    out=[R(0)]*(n+1)
    for i in range(n-2,-1,-1):
        out[i]=out[i+2]+4*(i+1)*row[i+1]
    out[0]/=2
    return out[:n-1]


def primitive(row):
    """Integral from zero in the physical y coordinate."""
    a=[R(0)]*(len(row)+1)
    for j,u in enumerate(row):
        if j==0:
            a[1]+=u/2
        elif j==1:
            a[2]+=u/8
        else:
            a[j+1]+=u/(4*(j+1))
            a[j-1]-=u/(4*(j-1))
    a[0]=-sum((-1)**i*v for i,v in enumerate(a))
    return a


def cheb_norm(coeff):
    return sum((v.abs_upper() for v in coeff),R(0)).upper()


def wave(row):
    return [2*a+b for a,b in zip(row,times_y(diff(row)),strict=True)]


def physical():
    data=read(PROFILES/'bondi_stage4_ray_initial.json')
    check(data['bits']==200 and len(data['rt_w'])==257,'base polynomial')
    base=[R(a)/2**200 for a in data['rt_w']]
    d=read(PROFILES/'bondi_stage4_refined_mode.json')
    q=read(PROFILES/'bondi_stage4_quadratic_profile.json')
    check(d['denominator']==2**160 and q['bits']==54,'profile scales')
    return [base,wave([R(v)/d['denominator'] for v in d['n_chebyshev']]),
            wave([R(v)/2**q['bits'] for v in q['n_chebyshev']])]


def cardinal(nodes):
    """Cardinal polynomials in the power basis, computed exactly."""
    result=[]
    for i,x in enumerate(nodes):
        p=[Q(1)]
        for j,y in enumerate(nodes):
            if j!=i:
                p=[(a-y*b)/(x-y) for a,b in zip([Q(0)]+p,p+[Q(0)],strict=True)]
        result.append(p)
    return result


def transform(rows,matrix):
    """Input nine (or five) time rows of radial rows, output by amplitude power."""
    result=[]
    for weights in zip(*matrix,strict=True):
        ws=[ball(v) for v in weights]
        channels=[]
        for terms in zip(*rows,strict=True):
            channels.append([sum(a*b for a,b in zip(col,ws,strict=True))
                             for col in zip_longest(*terms,fillvalue=R(0))])
        result.append(channels)
    return result


def proposals(sign):
    if not sign:
        paths=[RAW/'stage4-shape/lin'/str(i)/'128.gz' for i in range(-2,3)]
        degree=24
        unit=1<<164
        grid=[Q(i,8192) for i in range(-2,3)] # amplitude times 2^14
    else:
        paths=[RAW/'stage4-late'/str(sign*i*3*NODE)/'0/0128.gz' for i in range(9)]
        degree=17
        unit=1<<104
        grid=[Q(i,4) for i in range(-4,5)]
    fields=[]
    for p in paths:
        raw=read(p)
        check(len(raw)==7 and len(raw[0])==len(raw[1])==degree,'ray packet dimensions')
        fields.append([[[R(v)/unit for v in row] for row in u] for u in raw[:2]])
    matrix=cardinal(grid)
    L,M=[transform(rows,matrix) for rows in zip(*fields,strict=True)]
    if not sign:
        profiles=physical()
        target=[[x*(R(TRIAL)/H)**j for x in row] for j,row in enumerate(profiles)]
        return L,M,target,None
    rows=[read(p.parent.parent/'cut.json') for p in paths]
    check(all(type(a) is int and len(q)==193 for a,q in rows),'cut proposal')
    times=[R(a)/2**88 for a,q in rows]
    clock=[sum(t*ball(v) for t,v in zip(times,col,strict=True)) for col in zip(*matrix,strict=True)]
    target=[r[0] for r in transform([[[R(a)/unit for a in q]] for t,q in rows],matrix)]
    return L,M,target,clock


def clock_solve(L,T):
    e=[[sum(primitive(row)) for row in ch] for ch in L]
    n=10
    a=S([R('.51314')],prec=n)
    for _ in range(7):
        z=500*a-257
        g,h=S([],prec=n),S([],prec=n)
        for j,series in enumerate(zip(*e,strict=True)):
            aj=S(list(series),prec=n)
            g+=aj*z**j
            if j:
                h+=500*j*aj*z**(j-1)
        mu=(a-T).exp()
        a-=(g-mu)/(h-mu)
    return [a[j].mid() for j in range(n)]


def substitute(field,clock,n):
    """Return amplitude coefficients after substituting the proposed clock."""
    z=P(clock)*500-257
    times=[P([1])]
    for _ in range(len(field[0])-1):
        times.append((times[-1]*z).truncate(n))
    size=max(len(row) for c in field for row in c)
    out=[P([]) for _ in range(size)]
    for i,c in enumerate(field):
        for row,time in zip(c,times,strict=True):
            f=time.left_shift(i).truncate(n)
            for j,x in enumerate(row):
                out[j]+=f*x
    return [[p[i] for p in out] for i in range(min(n,max(map(len,out))))]


def radial_data(l,clock,T):
    n=len(l)
    e=[primitive(row) for row in l]
    E=S([sum(row) for row in e],prec=n)
    iE=E.inv()
    X=[]
    for i in range(n):
        r=[2*sum(v*iE[i-j] for j,v in enumerate(col)) for col in zip(*e[:i+1],strict=True)]
        if i==0:
            r[0]-=1
        X.append(r)
    clock_defect=S(clock,prec=n)-E.log()-T
    return X,[E[i] for i in range(n)],[clock_defect[i] for i in range(n)]
