"""Transfer fresh finite gains to the true signed return with rational bounds."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from enclose import Q, ceil, floor, sqrt_hi, exp, log, turn, decimal, require

RADIUS = Q(9,10)
INNER, FORWARD = Q('.045'), Q('.715')
DELTA = Q('4e-6')
TRIAL = Q('6.104e-16')
NORM = Q('1e-18')
M0 = Q('100.15346556405219474910905')
T_RANGE = (Q('1.7227262011139106749857559'),Q('1.7227262011139106749857560'))
MU_RANGE = (Q('100.153465564052157888522280'),Q('100.153465564052231609695820'))
GAMMA_RANGE = (Q('.3739607160125740487872092'),Q('.3739607160125741085405189'))
OLD_E = list(map(Q,('394994827144e-18','131681778653015e-18','13717132509126672e-18')))
OLD_Z, OLD_N = Q('.085351774'),Q('172.504639202')
BANDS = [(0,48),(49,64),(65,80)]


def scalars(x,n):
    require(type(x) is list and len(x)==n and all(type(v) is str for v in x),'scalar format')
    a=list(map(Q,x))
    require(min(a)>0,'nonpositive input')
    return a


def read_gains(data):
    g={}
    for k in ('nu','T','L','q0','q_inner','q_forward'):
        lo,hi=scalars(data[k],2)
        require(lo<=hi,k+' reversed')
        g[k]=(lo,hi)
    for k in ('causal','twisted','endpoint'):
        n,m=(2,3) if k=='endpoint' else (3,2)
        require(type(data[k]) is list and len(data[k])==n,k)
        g[k]=[scalars(v,m) for v in data[k]]
    g['observation']=scalars(data['observation'],3)
    require(Q('.16')<g['nu'][0]<=g['nu'][1]<Q('.17'),'scale')
    require(T_RANGE[0]<=g['T'][0]<=g['T'][1]<=T_RANGE[1],'period')
    a,b=turn()
    l,h=g['L']
    require(l<=b and a<=h and 6<l<=h<7,'optical duration')
    # Retain a hull incorporating an independent rational evaluation of q.
    for k,lam in (('q0',0),('q_inner',INNER),('q_forward',FORWARD)):
        vals=[(lam-2*nu)*L for nu in g['nu'] for L in (a,b)]
        x=exp(g['T'][0]+min(vals))[0]
        y=exp(g['T'][1]+max(vals))[1]
        lo,hi=g[k]
        require(x<=hi and lo<=y,k+' mismatch')
        g[k]=(min(lo,x),max(hi,y))
    require(g['q0'][1]<Q('.676') and g['q_inner'][1]<RADIUS,'contour orientation')
    require(exp(g['nu'][0]*l)[0]>Q('2.87') and exp(g['nu'][1]*h)[1]<Q('2.88'),'gauge range')
    return g


def inputs(high,time):
    require(high['status']==time['status']=='PASS_CONDITIONAL','upstream status')
    require(high['reference_sha256']==time['strip']['input_sha256'],'different references')
    Z,N,sig=[Q(high['bounds'][k]) for k in ('NQ','H_to_H','signed_high')]
    rows=time['bounds']['bands'][:3]
    require([(b['first'],b['last']) for b in rows]==BANDS,'input bands')
    E=[Q(b['error']) for b in rows]
    require(all(0<a<=b for a,b in zip(E,OLD_E,strict=True)),'source widths')
    require(0<sig<=Z<=OLD_Z and 0<N<=OLD_N,'source bounds')
    return Z,N,sig,E


def pair_sum(gains,weights):
    return [sum(x*y for x,y in zip(col,weights,strict=True))
            for col in zip(*gains,strict=True)]


def norm(*values):
    return sqrt_hi(sum(x*x for x in values))


class Response:
    """Uniform bounds for an energy ellipse at one damping rate."""
    def __init__(self,rate,nu,Z,signed):
        self.nu=nu[1]
        c=rate+nu[0]/2
        self.a=c-(signed if signed is not None else Z)
        require(c>Z>0 and self.a>0,'damping')
        if signed is None:
            self.r=ceil(Z/self.a)
            self.t=ceil(Z**2/(2*self.a))
        else:
            # Maxima of sqrt(Z²−n²)/(c−n) and (Z²−n²)/(2(c−n)).
            s=min(signed,Z**2/c)
            self.r=ceil(sqrt_hi(Z**2-s*s)/(c-s))
            self.t=ceil(c-sqrt_lo(c*c-Z*Z))

    def H(self,b,d):
        return sqrt_hi(b*b*self.t+self.nu*d*d)

    def C(self,b,d):
        m=b*self.r/2
        return norm(b,m+sqrt_hi(m*m+self.nu*d*d/(2*self.a)))


def sqrt_lo(x):
    h=sqrt_hi(x)
    return floor(x/h) if h else Q(0)


def contour(g,Z,N,signed,E):
    r=Response(INNER,g['nu'],Z,signed)
    a=r.a
    nu=r.nu
    b,d=pair_sum(g['twisted'],E)
    s,t=pair_sum(g['twisted'],[1,1,1])
    if signed is None:
        feedback=sqrt_hi(b*b+(Z*b*b+nu*d*d)/(2*a))
    else:
        feedback=r.C(b,d)
    require(feedback<1,'noncontractive contour')
    if signed is None:
        path=ceil((1/a+s*(1+Z/a)+t*sqrt_hi(nu/(2*a)))/(1-feedback))
        h=Q(1,500)
        cutoff=ceil(exp(N*h)[1]*sqrt_hi(1/h)/RADIUS)
    else:
        bulk,trace=[norm(*col) for col in zip(*g['twisted'],strict=True)]
        path=ceil(norm(1/a,r.C(bulk,trace))/(1-feedback))
        cutoff=ceil(sqrt_hi(2*N+1/g['L'][0])/RADIUS)
    gap=(RADIUS/g['q_inner'][1])**2-1
    initial=sqrt_hi(2*(N*path*path+path)/gap)
    resolvent=ceil(initial*cutoff+1/RADIUS)
    return dict(a_lower=a,b=b,d=d,bulk_sum=s,trace_sum=t,feedback=feedback,
                path=path,initial=initial,forcing=cutoff,resolvent=resolvent,
                interior=RADIUS*resolvent)


def forward(g,Z,signed,E):
    r=Response(FORWARD,g['nu'],Z,signed)
    b,d=pair_sum(g['causal'],E)
    feedback=r.C(b,d)
    require(feedback<1,'noncontractive forward')
    data=[sum(x*y for x,y in zip(E,g['observation'],strict=True)),r.H(b,d)]
    spent=[ceil(t/(1-feedback)) for t in data]
    q=g['q_forward'][1]
    tail=exp(-r.a*g['L'][0])[1]
    columns=[]
    for j,u in enumerate(spent):
        low=[]
        for trans,x,y in g['endpoint']:
            low.append((trans if j==0 else r.H(x,y))+u*r.C(x,y))
        high=(j*tail+u*sqrt_hi(1/(2*r.a)))
        full=norm(low[0],high)
        columns.append([ceil(q*t) for t in (full,low[1]+DELTA*full,high+DELTA*full)])
    R,m1,m2=map(list,zip(*columns,strict=True))
    return dict(a_lower=r.a,b=b,d=d,feedback=feedback,spent=spent,
                R=R,M=[m1,m2],operator=norm(*R),high_decay=tail)


def norm_bounds(M,R):
    (a,b),(c,d)=M
    x,y=R
    D=(100-a)*(100-d)-b*c
    require(100>max(a,d) and D>0,'comparison inverse')
    K=ceil(norm(100-d,b,c,100-a)/D)
    J=ceil(norm(x*(100-d)+y*c,x*b+y*(100-a))/D)
    return K,J


def transient(M):
    """Bound M^j by envelope * perron^j via an exact 2x2 identity."""
    (a,b),(c,d)=M
    disc=(a-d)**2+4*b*c
    require(disc>0 and a*d>=b*c,'two nonnegative roots')
    perron=(a+d+sqrt_hi(disc))/2
    envelope=sqrt_hi(1+(b-c)**2/disc)
    return perron,envelope


def eigen(g,f,signed):
    (a,b),(c,d)=f['M']
    rate=max(a+b/55,55*c+d)
    require(rate<Q('41.25'),'weight at 41.25')
    slow=Q('48.15')
    u,v=slow-d+b,slow-a+c
    require(min(u,v)>0 and max(a+b*v/u,c*u/v+d)<slow,'weight at 48.15')
    K,J=norm_bounds(f['M'],f['R'])
    den=1-NORM
    U=(1+NORM)/den
    w=ceil(K*U*TRIAL)
    t0=ceil(2*sqrt_hi(NORM)/den)
    tilt=ceil(t0+w/den)
    require(tilt<DELTA,'eigenvector tilt')
    P=ceil(U+w/den)
    if signed is None:
        shift=ceil((1+J*U)*TRIAL/den)
        left=ceil((1+J*P)/den)
    else:
        shift=ceil(norm(1+J*t0,J)*TRIAL/den)
        left=ceil(norm(1+J*tilt,J)/den)
    mu=(M0-shift,M0+shift)
    require(100<mu[0] and mu[1]<101,'fixed point interval')
    gamma=(floor(g['T'][0]/log(mu[1])[1]),ceil(g['T'][1]/log(mu[0])[0]))
    proj=ceil((1+NORM+w)*left)
    factor=1+proj if signed is None else proj
    power=ceil(factor*P*norm(Q(55),Q(1)))
    perron,envelope=transient(f['M'])
    require(perron<Q('41.25'),'Perron radius')
    improved=ceil(proj*P*envelope)
    return dict(K=K,J=J,rate=rate,shift=shift,vector=w,tilt=tilt,left=left,
                normalization=left*w,projector=proj,complement=power,
                perron=perron,transient=envelope,sharp_complement=improved,
                sharp_full_power=improved+proj,
                full_power=power+proj,mu_lower=mu[0],mu_upper=mu[1],
                gamma_lower=gamma[0],gamma_upper=gamma[1])


def cap(rows,**limits):
    for k,b in limits.items():
        require(rows[k]<Q(b), k+' failed at '+decimal(rows[k]))


def close(g,Z,N,signed,E):
    inner=contour(g,Z,N,signed,E)
    f=forward(g,Z,signed,E)
    line=eigen(g,f,signed)
    require(inner['a_lower']>Q('.04380'),'minimum damping')
    cap(inner,b='.106379',d='.306246',feedback='.450032',path='21168',
        bulk_sum='3912',trace_sum='62',initial='4.292e6',resolvent='1.506e8',interior='1.356e8')
    cap(f,feedback='.112284',operator='2009')
    for row,targets in zip([f['R'],*f['M']],
                [('1946.651','496.581'),('38.836','129.413'),('.632','6.023')],strict=True):
        require(all(x<Q(t) for x,t in zip(row,targets,strict=True)),'endpoint rows')
    cap(line,K='.03022',J='59.4',shift='3.69e-14',vector='1.85e-17',
        left='60.40',normalization='1.12e-15',complement='3378',full_power='3438')
    require(MU_RANGE[0]<line['mu_lower']<line['mu_upper']<MU_RANGE[1],'published multiplier')
    require(GAMMA_RANGE[0]<line['gamma_lower']<line['gamma_upper']<GAMMA_RANGE[1],'published exponent')
    return dict(contour=inner,forward=f,growing=line)


def outward(x,upper=True):
    if isinstance(x,dict):
        return {k:outward(v,not k.endswith('_lower')) for k,v in x.items()}
    if isinstance(x,list):
        return [outward(t,upper) for t in x]
    return decimal(x,upper=upper)


def run(gains,upstream,out):
    files=dict(gains=gains,high=upstream/'high/certificate.json',time=upstream/'time/certificate.json')
    blobs={k:p.read_bytes() for k,p in files.items()}
    g=read_gains(json.loads(blobs['gains']))
    Z,N,signed,E=inputs(json.loads(blobs['high']),json.loads(blobs['time']))
    results=dict(published=close(g,OLD_Z,OLD_N,None,OLD_E),
                 fresh=close(g,Z,N,None,E),signed=close(g,Z,N,signed,E))
    result=dict(status='PASS_CONDITIONAL',bits=256,trial=str(TRIAL),normalization=str(NORM),
                inputs={k:sha256(b).hexdigest() for k,b in blobs.items()},**outward(results))
    out.mkdir(parents=True,exist_ok=True)
    (out/'certificate.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
    for name in results:
        item=result[name]
        print(name,item['contour']['feedback'],item['contour']['resolvent'],
              item['forward']['feedback'],item['growing']['shift'])
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('gains','upstream','out'):
        p.add_argument('--'+key,type=Path,required=True)
    run(**vars(p.parse_args()))
