"""Scalar and frame certificates from the refined dyadics, using rational arithmetic."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from hashlib import sha256
import re,lzma

HOME=Path(__file__).resolve().parent
FILE=HOME.parents[2]/'output/verification/inputs/rt/RefAplusB.dat.xz'
EXPECTED='db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
DIM=(450,1350)
SCALE=1<<650
ALPHA=Q(65,64)
BETA=Q(5,4)
RADIUS=277
EPS=Q(1,1<<RADIUS)
MU_CENTER=Q(16830707896344996951013497904285742072100199080892966476395293134873313662587505,10**80)
K_CENTER=Q(172272620111391067498575597278819186222103458805781088634788403570540271455648855,10**80)


def demand(ok,what):
    if not ok:
        raise ValueError(what)


def row_cells(row,d):
    cells=row.split(b'),(')
    demand(len(cells)==d,'radial count')
    out=[]
    for cell in cells:
        demand(re.fullmatch(rb'-?[0-9]{1,220},-?[0-9]{1,220}',cell),'pair syntax')
        x,y=map(int,cell.split(b','))
        out.append((x,y))
    return out


def fields(data,dims=DIM):
    lines=iter(data.splitlines(keepends=True))
    def fixed(*parts):
        for part in parts:
            demand(next(lines,None)==(part+'\n').encode(),'expected '+part)
    fixed('mu_MultiField','DyadicQ','TwoExp -650')
    line=next(lines,b'')
    demand(re.fullmatch(rb'coeff [0-9]{1,220}\n',line),'positive scale')
    mu=Q(int(line[6:]),SCALE)
    fixed('MultiField','num_comp 4')
    M,N=dims
    out=[]
    for i in range(4):
        fixed('Field','TwoExp -650','off_m 0','off_n 0','num_m '+str(M),'num_n '+str(N))
        body=next(lines,b'')
        demand(body[:3]==b'(((' and body[-4:]==b')))\n','field syntax')
        rows=body[3:-4].split(b')),((')
        demand(len(rows)==M,'time count')
        vals={}
        for m,row in enumerate(rows):
            for n,(a,b) in enumerate(row_cells(row,N)):
                if not (a or b):
                    continue
                demand(m or not b,'reality')
                demand(m%2==(i==3) and (i or n%2),'parities')
                demand((i,m,n)!=(3,1,0) or not a,'phase')
                vals[m,n]=(a,b)
        out.append(vals)
    demand(next(lines,None) is None,'end of file')
    return mu,out


def multiplicity(j):
    return 1 if j==0 else 2


def mass(raw,dims=DIM):
    M,N=dims
    # Dyadic integers with a single common denominator over the full sum.
    wt=[multiplicity(m)*(65**m<<(6*(M-1-m))) for m in range(M)]
    wx=[multiplicity(n)*(5**n<<(2*(N-1-n))) for n in range(N)]
    rows=[0]*M
    for (m,n),(a,b) in raw.items():
        rows[m]+=(abs(a)+abs(b))*wx[n]
    return Q(sum(x*y for x,y in zip(rows,wt,strict=True)), SCALE<<(6*(M-1)+2*(N-1)))


def odd_gap(b,d):
    diff={}
    for j in b.keys()|d.keys():
        m,n=j
        if n%2:
            a1,a2=b.get(j,(0,0))
            b1,b2=d.get(j,(0,0))
            diff[j]=(a1-b1,a2-b2)
    return mass(diff)


def atan_inv(x,N=95):
    z=Q(1,x)
    s=sum((-1)**k*z**(2*k+1)/(2*k+1) for k in range(N))
    t=s+(-1)**N*z**(2*N+1)/(2*N+1)
    return min(s,t),max(s,t)


def pi_pair():
    a,b=atan_inv(5)
    c,d=atan_inv(239)
    return 16*a-4*d,16*b-4*c


def exp_pair(x,N=120):
    # x is nonnegative. Round away from the interval first.
    demand(0<=x<N+2,'exp input')
    L=10**108
    lo,hi=x*L//1,-(-x*L//1)
    den=factorial(N)*L**N
    def value(t):
        # Horner numerators for the partial exponential.
        a=b=1
        for j in range(N,0,-1):
            b*=j*L
            a=a*t+b
        demand(b==den,'denominator')
        return Q(a,den)
    y=Q(hi,L)
    demand(y<N+2,'exp tail')
    return value(lo),value(hi)+y**(N+1)/factorial(N+1)/(1-y/(N+2))


def down(x,k=90):
    return str(x*10**k//1)+'e-'+str(k)


def up(x,k=90):
    return str(-(-x*10**k//1))+'e-'+str(k)


def bounds(a,b,k=90):
    demand(a<=b,'orientation')
    return [down(a,k),up(b,k)]


def cone_series(raw,mu):
    q=[(0,0)]*((DIM[0]+1)//2)
    for (m,n),(a,b) in raw.items():
        demand(m%2==0,'clock parity')
        x,y=q[m//2]
        c=multiplicity(m)*multiplicity(n)
        q[m//2]=(x-c*a,y-c*b)
    demand((mu*SCALE).denominator==1,'mu units')
    q[0]=(int(mu*SCALE)+q[0][0],q[0][1])
    return q


def rotation(p,a,b,d):
    # Floor each component after a unit rotation in the Horner recursion.
    demand(d>0 and a*a+b*b==d*d,'circle point')
    x=y=0
    for u,v in reversed(p):
        x,y=(x*a-y*b)//d+u,(x*b+y*a)//d+v
    return x


def circle(p,N):
    lo,hi=p[0][0],p[0][0]
    for k in range(N):
        a=N*N-k*k
        b=2*k*N
        d=N*N+k*k
        for _ in range(4):
            x=rotation(p,a,b,d)
            lo=min(lo,x)
            hi=max(hi,x)
            a,b=-b,a
    second=sum(i*i*(abs(u)+abs(v)) for i,(u,v) in enumerate(p))
    fee=Q(2*len(p))+Q(second,2*N*N)
    return (lo-fee)/SCALE-EPS,(hi+fee)/SCALE+EPS


def compute(data):
    digest=sha256(data).hexdigest()
    demand(digest==EXPECTED,'reference SHA256')
    mu,raw=fields(data)
    a0=Q(sum(multiplicity(n)*(-1)**(n//2)*a for (m,n),(a,b) in raw[2].items()
             if m==0 and n%2==0),SCALE)
    b0=Q(sum(multiplicity(n)*a for (m,n),(a,b) in raw[1].items() if m==0),SCALE)
    demand(abs(a0-b0)<=EPS,'mean compatibility')
    nu0,nu1=mu-EPS,mu+EPS
    demand(nu0>0,'nu')
    pi0,pi1=pi_pair()
    K0=2*pi0*(mu-min(a0,b0)-EPS)
    K1=2*pi1*(mu-max(a0,b0)+EPS)
    demand(0<K0<K1 and 2*pi1*EPS<Q('2.588e-83'),'echo cost')
    for a,b,c in [(nu0,nu1,MU_CENTER),(K0,K1,K_CENTER)]:
        demand(c-Q('1e-80')<a<b<c+Q('1e-80'),'RT centre')
    r0=exp_pair(2*pi0*nu0)[0]
    r1=exp_pair(2*pi1*nu1)[1]
    demand(r0>1,'scaling')
    first=Q(raw[3][1,0][1],SCALE)-EPS/(2*ALPHA)
    demand(first>Q('.2349'),'primitive mode')
    norm=[mass(v) for v in raw]
    gap=odd_gap(raw[1],raw[2])+EPS
    max_log=Q(41,40)*gap/nu0
    frame=nu0/exp_pair(max_log,180)[1]
    demand(frame>Q('2.1285e-6'),'frame floor')
    axis=Q(sum(multiplicity(m)*multiplicity(n)*(-1)**(n//2)*a
               for (m,n),(a,b) in raw[3].items() if n%2==0),SCALE)
    curvature=2*max(0,abs(axis)-EPS)**2
    speed=circle(cone_series(raw[1],mu),1024)
    demand(Q('.247098')<speed[0]<speed[1]<Q('.300881'),'cone clock')
    demand(curvature>Q('.20489'),'axis curvature')
    return dict(reference_sha256=digest,reference_bytes=len(data),radius_exp=RADIUS,
                nu=bounds(nu0,nu1),T=bounds(K0,K1),full_period=bounds(2*K0,2*K1),
                rho=bounds(1/r1,1/r0),gauge=bounds(r0,r1),
                mean_gap=up(abs(a0-b0)),period_correction=up(2*pi1*EPS),
                mode_lower=down(first,30),clock=bounds(*speed,30),
                axis_phi_tau=bounds(-axis-EPS,-axis+EPS,30),
                axis_abs_curvature_lower=down(curvature,30),
                weighted_masses=[up(s,27) for s in norm],odd_gap=up(gap,27),
                frame_lower=down(frame,32))


if __name__=='__main__':
    print(compute(lzma.decompress(FILE.read_bytes())))
