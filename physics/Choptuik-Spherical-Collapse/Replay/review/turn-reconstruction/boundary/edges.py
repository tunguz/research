"""Half-echo face composition, physical strip tests and axis window."""
from hashlib import sha256
from multiprocessing import get_context
from math import factorial
import gzip
import json
from coefficients import rt, ROOT, check, F, ceil
from fixed import A, Box, PI, SQ2, trig

PERIODIC=ROOT/'plan/centre_cone/results/bondi_stage4_periodic_residual.json.gz'
PIN='97ecbc5132ac6cd877acd44eda080a77b168968f36bbf5a6be2f8108220ef7f8'
ROLL=160
ROWS=('Q','q','k','a')
NODES=32768
CUT=4600


class Series:
    """Re sum (a+ib) exp(i*m*angle). Angles use half frequencies."""
    def __init__(self,table,correction):
        self.t=table
        self.corr=F(correction)
        self.e=ceil(A*self.corr)
        self.cos=[]
        self.sin=[]
        for m,(a,b) in enumerate(table):
            if m>ROLL:
                self.e+=ceil(A*(abs(a)+abs(b)))
                continue
            self.cos.append((a*A).__floor__())
            self.sin.append((-b*A).__floor__())
            self.e+=2
        self.mass=sum(map(abs,self.cos))+sum(map(abs,self.sin))

    def deriv(self):
        return sum(m*(abs(a)+abs(b)) for m,(a,b) in enumerate(self.t))

    def eval(self,basis):
        c,s,e=basis
        t=(sum(map(int.__mul__,c,self.cos))+sum(map(int.__mul__,s,self.sin)))//A
        r=1+self.e-(-e*self.mass//A)
        return Box(t-r,t+r)

    def primitive(self):
        return Series([(2*b/m,-2*a/m) if m else (F(0),F(0)) for m,(a,b) in enumerate(self.t)],0)

    def strip(self,w):
        return sum((abs(a)+abs(b))*p for (a,b),p in zip(self.t,w))+self.corr


def traces(fields):
    f={}
    basis=[('b',2,1,0),('c',2,-1,0),('v',4,-1,0),('cx',2,-1,1),
           ('vx',4,-1,1),('h',2,0,0),('u',4,0,0)]
    for name,i,x,k in basis:
        table=[(F(0),F(0))]*450
        if k:
            coeff=[0]+[(-1)**(j-1)*j*j for j in range(1,1350)]
        elif x:
            coeff=[x**j for j in range(1350)]
        else:
            coeff=[(1,0,-1,0)[j%4] for j in range(1350)]
        for m,row in fields[i].items():
            table[m]=tuple(F(sum(z*t for z,t in zip(col,coeff,strict=True)),rt.D) for col in zip(*row))
        f[name]=Series(table,rt.EPS*(180 if k else 1))
    for name in ('v','c'):
        f[name+'t']=Series([(-m*b/2,m*a/2) for m,(a,b) in enumerate(f[name].t)],100000*rt.EPS)
    f['pb']=f['b'].primitive()
    f['ph']=f['h'].primitive()
    return f


def proposal():
    raw=PERIODIC.read_bytes()
    check(sha256(raw).hexdigest()==PIN,'proposal pin')
    grid=json.loads(gzip.decompress(raw))
    check(len(grid)==5,'proposal fields')
    data={}
    for i,name in enumerate(ROWS,1):
        col=grid[i]
        check(len(col)==61 and all(len(row)==69 and all(type(n) is int for n in row)
                                   for row in col),'proposal shape')
        vals=[F(sum(row),1<<64) for row in zip(*col)]
        table=[(vals[j],-vals[j+34] if j else F(0)) for j in range(35)]
        check(all(a==b==0 for j,(a,b) in enumerate(table) if j%2!=(i<3)),'face parity')
        data[name]=Series(table,0)
    return data


def powerbounds(factor):
    p=Box(1)
    out=[]
    for j in range(450):
        out.append(F(p.u,A))
        p*=factor
    return out


def strip(f,g,nu,T):
    w=powerbounds(Box(F(1,80)).exp())
    z=w[1]*F(64,65)
    check(z<1 and z/(2*(1-z)**2)<100000,'time correction')
    u={k:f[k].strip(w) for k in ('b','c','v','ct','vt','cx','vx')}
    h=F(nu.l,A)+2*f['c'].t[0][0]-u['c']
    j=F(nu.l,A)-2*f['b'].t[0][0]-u['b']
    check(h>0 and j>0,'strip denominators')
    q=u['v']/h
    Q=q+(u['vt']+2*abs(nu)*u['vx']+
         u['v']*(u['ct']+2*abs(nu)*(abs(nu)+u['cx']))/h)/h**2
    k=(u['b']+u['ct']/h)/j
    d=(abs(nu)+u['b'])/40
    w2=powerbounds((PI*d/T).exp())
    B=[ceil(x+g[name].strip(w2)) for name,x in zip(ROWS,(Q,q,k,1))]
    b=Box(F(-1,80)).exp()
    tails=[(2*m*Box(F(-CUT-1,80)).exp()/(1-b)).u for m in B]
    return dict(majorants=B,tails=tails,H_floor=(h*A).__floor__(),
                G_floor=(j*A).__floor__(),clock_displacement=ceil(A*d))


def optical(t):
    x=trig((ph+t)/2,ROLL)
    b,c,v,cx,vx,ct,vt=(terms[k].eval(x) for k in ('b','c','v','cx','vx','ct','vt'))
    H=nu+c
    V=vt-2*nu*vx
    J=ct-2*nu*(nu+cx)
    q=-v/(SQ2*H)
    Q=q-(V-v*J/H)/(SQ2*H**2)
    k=(-b-ct/H)/(nu-b)
    pb=terms['pb'].eval(x)-p0
    clock=(nu-terms['b'].t[0][0])*t-pb
    clock=clock.wider(ceil(7*A*rt.EPS))
    return (Q,q,k,Box(1)),clock,pb


def axial(t,dt,pb):
    # h is field 2 at the axis. u is odd field 4 at the axis.
    y=trig((ph+t-h)/2,ROLL)
    a=terms['u'].eval(y)
    dz=pb-terms['ph'].eval(y)+h0+(terms['b'].t[0][0]-terms['h'].t[0][0])*t
    dz=dz.wider(ceil(14*A*rt.EPS))
    av=a.wider(ceil(dt*axis_lip))
    ip=dz.wider(ceil(dt*axis_log_lip))
    return -(ip.exp()*av)/(2*SQ2*nu*J1)


def node(j):
    t=2*PI*j/NODES
    true,clock,pb=optical(t)
    cs=trig(PI*clock/T,34)
    face=[target[name].eval(cs) for name in ROWS]
    return clock.pair(),[v.pair() for v in face],[(x-y).mag() for x,y in zip(true,face)]


def axis_check(a,b,depth=0):
    t=(a+b)/2
    dt=(b-a).mag()//2+1
    _,s,pb=optical(t)
    s=s.wider(ceil(dt*max_speed))
    if 25*s.u<2*A or 25*(T.u-s.l)<2*A:
        return A*100,0
    n=axial(t,dt,pb)
    if n.l>F('1.40438')*A:
        return n.l,1
    check(depth<18,'axis window')
    lo,count=axis_check(a,t,depth+1)
    hi,other=axis_check(t,b,depth+1)
    return min(lo,hi),count+other

def summarize(rows,cont):
    check(len(rows)==NODES+1,'phase nodes')
    factor=1-(CUT*PI/(2*NODES))**2/2
    mismatches=[]
    for j in range(4):
        v=max(row[2][j] for row in rows)
        R=cont['tails'][j]
        bound=ceil(F((v+R)*A,factor.l))+R
        check(bound*10**14<2*A,'uniform mismatch '+ROWS[j]+' '+str(F(bound,A)))
        mismatches.append([v,bound])
    gap=max(y[0][1]-x[0][0] for x,y in zip(rows,rows[1:]))
    check(all(y[0][0]>x[0][1] for x,y in zip(rows,rows[1:])),'ordered clock')
    pads=[]
    for name,tol in zip(ROWS,('1.7e-7','8.5e-8','1.1e-6','0')):
        d2=sum(j*j*(abs(a)+abs(b)) for j,(a,b) in enumerate(target[name].t))
        fee=F(gap,A)**2*abs(PI/T)**2*d2/8
        pads.append(ceil(A*(F(tol)+fee+F('2e-14'))))
    knots=(0,470,490,500,510,520,525,530,536)
    prices=[(0,202),(124,178),(150,169),(165,162),(180,155),(197,144),(208,137),(221,128)]
    summary=[[0,A,0] for _ in prices]
    kl,kh,nmax=A,0,0
    for (_,a,_),(_,b,_) in zip(rows,rows[1:]):
        Q,q,k,_=(Box(*x).hull(Box(*y)).wider(pad) for x,y,pad in zip(a,b,pads))
        kl,kh,nmax=min(kl,k.l),max(kh,k.u),max(nmax,q.mag())
        for i,(l,u) in enumerate(prices):
            if A*knots[i]<=1000*k.u and 1000*k.l<=A*knots[i+1]:
                check(1000*q.lower()>=l*A and 1000*Q.mag()<u*A,'joint strip')
                s=summary[i]
                s[0]+=1
                s[1]=min(s[1],q.lower())
                s[2]=max(s[2],Q.mag())
    check(kl>A*F('.26958') and kh<A*F('.50332') and nmax<A*F('.340'),'metric floor or ceiling')
    return dict(strip=cont,phase_cells=NODES,cut=CUT,mismatch=mismatches,gap=gap,pads=pads,
                k=[kl,kh],n_upper=nmax,contacts=[v if v[0] else [0] for v in summary])


def run(fields,scalars,jobs):
    global terms,target,nu,ph,T,J1,h,p0,h0,max_speed,axis_lip,axis_log_lip
    nu,ph,T,J1,h=scalars
    terms=traces(fields)
    target=proposal()
    p0=terms['pb'].eval(trig(ph/2,ROLL))
    h0=terms['ph'].eval(trig((ph-h)/2,ROLL))
    max_speed=abs(nu)+terms['b'].strip([F(1)]*450)
    axis_lip=terms['u'].deriv()/2+100000*rt.EPS
    axis_log_lip=sum(terms[k].strip([F(1)]*450) for k in ('b','h'))
    check(max_speed<F('.37'),'clock speed')
    cont=strip(terms,target,nu,T)
    if jobs==1:
        rows=list(map(node,range(NODES+1)))
    else:
        with get_context('fork').Pool(jobs) as pool:
            rows=pool.map(node,range(NODES+1),chunksize=128)
    result=summarize(rows,cont)
    edge,_,_=optical(Box(0))
    result['edge']=[x.pair() for x in edge]
    cells=512
    part=[axis_check(2*PI*j/cells,2*PI*(j+1)/cells) for j in range(cells)]
    result['axis_cells']=sum(c for _,c in part)
    result['axis_lower']=min(a for a,_ in part)
    check(4*F(result['axis_lower'],A)**2>F('7.88'),'curvature')
    return result

