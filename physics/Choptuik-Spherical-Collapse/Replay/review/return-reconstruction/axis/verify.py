"""Independent Stage 3 trace, physical time windows, section and collar from RT."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from math import lcm,isqrt
from multiprocessing import get_context
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
BASIC=ROOT/'review/turn-reconstruction/boundary'
sys.path.insert(0,str(BASIC))
from fixed import A,Box,PI,SQ2,from_grid,trig
from coefficients import rt,check

MODE=ROOT/'plan/centre_cone/results/bondi_stage4_refined_mode.json'
EPS=rt.EPS
UNIT=1<<650


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def ceil(x):
    return x.__ceil__()


def from_rt(x):
    return from_grid(*x,rt.Q)


def overlap(a,b):
    return max(a.l,b.l)<=min(a.u,b.u)


def scalar(q):
    return Box(F(q))


def mean_integral(row,K=191):
    """Integral against T_n(z)/(1-z) on [-1,0] by a polynomial geometric sum."""
    # 1/(1-z)=1/2 + ((1+z)/2)*(1/(1-z)). Common denominator 2*4^K.
    p=[1]
    scale=2
    for _ in range(K):
        nxt=[0]*(len(p)+1)
        scale*=4
        nxt[0]=scale//2
        for j,c in enumerate(p):
            nxt[j]+=2*c
            nxt[abs(j-1)]+=c
            nxt[j+1]+=c
        p=nxt
    end=[(1,0,-1,0)[j%4]-(-1)**j for j in range(len(row)+K+1)]
    den=2*lcm(*range(1,len(end)+1))
    bare=[den,-den//2]+[den//(2*(j+1))*end[j+1]-den//(2*(j-1))*end[j-1]
                        for j in range(2,len(end)-1)]
    check(len(bare)==len(row)+K,'primitive degrees')
    v=sum(a*sum(c*(bare[n+j]+bare[abs(n-j)]) for j,c in enumerate(p))
          for n,(a,b) in enumerate(row))
    mass=sum(abs(a) for a,b in row)
    check(all(not b for a,b in row),'mean reality')
    center=F(v,2*den*scale*UNIT)
    rad=F(mass,UNIT<<(K+1))+EPS
    return from_grid((A*(center-rad))//1,ceil(A*(center+rad)),A)


def spatial(fields,index,location,deriv=0):
    check(location in (0,-1,1) and (location==0 or deriv==0),'position')
    table={}
    for m,row in fields[index].items():
        def weight(j):
            if location:return location**j
            return (j**deriv)*(1,0,-1,0)[(j-deriv)%4]
        table[m]=tuple(sum(weight(j)*x for j,x in enumerate(col)) for col in zip(*row))
    return table


def rotate(trace,powers):
    # Input is the one-sided integer trace, with multiplicities already applied.
    modes={}
    for m,(a,b) in trace.items():
        c,s=powers[m]
        x=rt.sub(rt.times(c,a),rt.times(s,b))
        y=rt.add(rt.times(c,b),rt.times(s,a))
        modes[m]=from_grid(*x,rt.Q*UNIT),from_grid(*y,rt.Q*UNIT)
    return modes


def diff(table):
    return {m:(-b*m/2,a*m/2) for m,(a,b) in table.items()}


def antiderivative(table):
    return {m:(b*2/m,-a*2/m) for m,(a,b) in table.items() if m}


def value(table,fee):
    return sum((x for x,y in table.values()),Box()).wider(ceil(A*fee))


def prepare_wave(table):
    data=[]
    err=0
    norm=0
    for m,(x,y) in table.items():
        data.append((m,x.mid(),-y.mid()))
        err+=x.radius()+y.radius()
        norm+=x.mag()+y.mag()
    return data,err,norm


def eval_wave(data,basis):
    terms,e,norm=data
    co,si,err=basis
    v=sum(x*co[m]+y*si[m] for m,x,y in terms)//A
    return Box(v,v).wider(1+e+(norm*err+A-1)//A)


class Wave:
    """True field in a cell via center value, center derivative and second moment."""
    def __init__(self,table,fee):
        self.V=prepare_wave(table)
        self.D=prepare_wave(diff(table))
        self.second=sum((x.mag()+y.mag())*m*m for m,(x,y) in table.items())
        self.fee=ceil(A*fee)

    def enclosure(self,basis,r):
        x=eval_wave(self.V,basis)
        if not r:return x.wider(self.fee)
        dx=eval_wave(self.D,basis).mag()
        err=r*dx//A+r*r*self.second//(8*A*A)+2
        return x.wider(self.fee+err)


def prepare(scalars,fields):
    global nu,T,phi,h,rho,B,U,V,P,avg,zero,clock,logj,velocity,velocity_t,logj_t,generator
    check(rt.D==UNIT,'coefficient scale')
    nu,T,phi,rho=[from_rt(scalars[k]) for k in ('nu','T','phi','rho')]
    log=rt.log_one_plus(rt.ONE)
    h=rt.mul(log,rt.inv(scalars['nu']))
    cone=rt.harmonics(rt.divn(scalars['phi'],2))
    center=rt.harmonics(rt.divn(rt.sub(scalars['phi'],h),2))
    B=rotate(spatial(fields,2,1),cone)
    generator=Wave(rotate(spatial(fields,2,-1),cone),EPS)
    U=rotate(spatial(fields,2,0),center)
    V=rotate(spatial(fields,4,0),center)
    check(all(m%2==0 for m in B) and set(B)==set(U) and all(m%2==1 for m in V),
          'signed harmonics')
    check(overlap(B[0][0].wider(ceil(A*EPS)),U[0][0].wider(ceil(A*EPS))),'mean trace identity')
    change={m:(x-U[m][0],y-U[m][1]) for m,(x,y) in B.items()}
    integral=antiderivative(change)
    integral[0]=(mean_integral(fields[2][0])/nu,Box())
    speed={m:(-x,-y) for m,(x,y) in B.items()}
    speed[0]=(nu-B[0][0],Box())
    avg=speed[0][0]
    primitive=antiderivative(speed)
    P=Wave(primitive,0)
    zero=value(primitive,0)
    clock=Wave(speed,EPS)
    logj=Wave(integral,2*EPS)
    logj_t=Wave(change,2*EPS)
    velocity=Wave(V,EPS)
    velocity_t=Wave(diff(V),64*EPS)
    check(overlap((2*PI*avg).wider(ceil(A*7*EPS)),T),'period identity')
    return cone,center,integral


def evaluate(t):
    basis=trig(Box(t.mid(),t.mid())/2,449)
    radius=t.radius()
    s=avg*t+P.enclosure(basis,radius)-zero
    s=s.wider(ceil(A*7*EPS))
    c=clock.enclosure(basis,radius)
    check(c.l>0,'clock positivity')
    v=velocity.enclosure(basis,radius)
    dv=velocity_t.enclosure(basis,radius)
    I=logj.enclosure(basis,radius)
    dI=logj_t.enclosure(basis,radius)
    unit=I.exp()/(2*SQ2*nu)
    return s,c,-unit*v,-unit*(dv+v*dI)/c,1+generator.enclosure(basis,radius)/nu


WINDOWS={'clock':'.2470982074','slope':'15.60007','interior':'1.405277','before':'1.442444',
         'after':'1.405277','tight':'18.72904','J_generator':'3.03773394'}
GATES={k:ceil(F(v)*A) for k,v in WINDOWS.items()}


def classify(s,c,y,dy,J):
    prices={'clock':c.l,'J_generator':J.l}
    delta=T-s
    if 25*s.l<=2*A:
        prices['slope']=dy.l
    if 25*delta.l<=2*A:
        check('slope' not in prices,'ambiguous slope')
        prices['slope']=-dy.u
    if 25*s.u>=2*A and 25*delta.u>=2*A:
        prices['interior']=y.l
    if 25*delta.l<=2*A<=25*delta.u:
        prices['before']=y.l
    if 25*s.l<=2*A<=25*s.u:
        prices['after']=y.l
    if 10**4*s.l<=A:
        prices['tight']=dy.l
    if 10**4*delta.l<=A:
        check('tight' not in prices,'ambiguous timing')
        prices['tight']=-dy.u
    return prices


def solve(args,depth=0):
    j,n=args
    t=Box((2*j*PI.l)//n,-(-2*(j+1)*PI.u//n))
    s,c,y,dy,J=evaluate(t)
    cost=classify(s,c,y,dy,J)
    if all(x>GATES[k] for k,x in cost.items()):
        return [[j,n,*[cost.get(k,None) for k in WINDOWS]]]
    check(depth<26,(j,n,'unresolved', {k:x/A for k,x in cost.items()},s.l/A,s.u/A))
    return solve((2*j,2*n),depth+1)+solve((2*j+1,2*n),depth+1)


def partition(n,jobs):
    check(128<=n<=8192 and jobs>=1,'initial cells or jobs')
    work=[(j,n) for j in range(n)]
    if jobs==1:
        raw=list(map(solve,work))
    else:
        with get_context('fork').Pool(jobs) as pool:
            raw=pool.map(solve,work,chunksize=4)
    cells=[cell for group in raw for cell in group]
    edge=0
    for j,m,*p in cells:
        check(F(j,m)==edge,'window cover')
        edge=F(j+1,m)
    check(edge==1,'right boundary')
    prices={}
    for k,column in zip(WINDOWS,zip(*(cell[2:] for cell in cells)),strict=True):
        prices[k]=min(v for v in column if v is not None)
        check(prices[k]>GATES[k],k)
    return cells,prices


def section(fields,cone,axis,I):
    eps=EPS
    # Cauchy bounds on radius .01 in either independent variable.
    check(Box(F(1,200)).exp().u*64<65*A,'temporal disk')
    check(2+2*F('.01')<F(41,20),'radial disk')
    ux=rotate(spatial(fields,4,0,1),axis)
    uxx=rotate(spatial(fields,4,0,2),axis)
    dt=value(diff(V),100*eps)
    dy=value(ux,100*eps)
    dtt=value(diff(diff(V)),20000*eps)
    dty=value(diff(ux),20000*eps)
    dyy=value(uxx,20000*eps)
    d1=(dy-dt/nu)/2
    d2=(dyy-2*dty/nu+dtt/nu**2+dt/nu-2*dy)/4
    I0=value(I,2*eps)
    check(value(V,eps).lower()==0,'rising root')
    J0=1+value(rotate(spatial(fields,2,-1),cone),eps)/nu
    J1=(-I0).exp()
    Jlog=-value(U,eps)/nu
    b=nu*J1/(nu-value(B,eps))
    f1=3*d1/(2*SQ2*nu*J1**2)
    f2=-2*(d2-(1+3*Jlog)*d1)/(SQ2*nu*J1**3)
    a0=b*f1
    a1=b*f2-2*f1
    det=2*a0*f1
    check(overlap(a0,2*evaluate(Box())[3]),'physical slope consistency')
    data=json.loads(MODE.read_bytes())
    raw=data['n_chebyshev']
    den=data['denominator']
    check(len(raw)==193 and den==1<<160 and all(type(v)==int for v in raw),'mode normalization')
    w0=Box(F(2*sum((-1)**j*v for j,v in enumerate(raw)),den))
    w1=Box(F(-6*sum((-1)**j*j*j*v for j,v in enumerate(raw)),den))
    ca=w0/a0
    cb=(w1-ca*a1)/(2*f1)
    check((w0-ca*a0).lower()==(w1-ca*a1-2*cb*f1).lower()==0,'section constraints')
    outputs=dict(J0=J0,J1=J1,b=b,I=I0,D=Jlog,d1=d1,d2=d2,f1=f1,f2=f2,
                 a0=a0,a1=a1,det=det,ca=ca,cb=cb,W0=w0,W1=w1)
    for k,l,r in [('J0','3.037863','3.037864'),('J1','.414335','.414336'),
                  ('f1','160.543042','160.543043'),('a0','37.459392','37.459393'),
                  ('det','12027.68957','12027.68958'),
                  ('ca','-.027775618312','-.027775618311'),
                  ('cb','-.013371264772','-.013371264771')]:
        check(F(l)*A<outputs[k].l<=outputs[k].u<F(r)*A,('section',k,outputs[k].mid()/A))
    return J0,{k:v.pair() for k,v in outputs.items()}


def norms(field):
    wm=[-(-(A*65**k)//64**k) for k in range(450)]
    wn=[-(-(A*5**k)//4**k) for k in range(1350)]
    weighted=unscaled=time=radial=0
    for m,row in field.items():
        for j,(a,b) in enumerate(row):
            if a==b==0:continue
            z=isqrt(a*a+b*b)+1
            weighted+=wm[m]*wn[j]*(abs(a)+abs(b))
            unscaled+=z
            time+=m*z
            radial+=j*j*z
    return F(weighted,A*A*UNIT)+EPS,F(unscaled,UNIT),F(time,2*UNIT),F(radial,UNIT)


def collar(field,J0,q0,generator_lower):
    wd,cs,ct,cz=norms(field)
    check(wd<F('2.447'),'weighted reference mass '+str(float(wd)))
    width=F(1,10**12)
    d=F(1,10**50)
    s=Box(width)
    # For -1-u in the collar and finite j, T_j is bounded by exp(j sqrt(2u)).
    factor=(1349*(4*s/(1-s)).sqrt()).exp()
    check(factor.u<A*F('1.003') and 2+4*width/(1-width)+F('.02')<F(41,20),
          'collar extension')
    omega=factor*cs+EPS
    omega_t=factor*ct+64*EPS
    omega_z=factor*cz+100*EPS
    low=1-s
    H=omega/(nu*low)
    Hx=(omega+omega_t/nu+2*omega_z/low)/(nu*low**2)
    E=(s*H).exp()
    Y=(1+s)*E
    J=E+Y*H
    Jx=(E+J)*H+Y*Hx
    minimum=Box(generator_lower,generator_lower)-s*Jx
    check(Jx.u<200*A and minimum.l>F('3.03773393')*A,
          ('collar bounds',Jx.u/A,minimum.l/A))
    p=Box(d)
    delta=2*p/(3*J0)
    # After division by d the quadratic remainders are proportional to d.
    # Use product of the ratio Delta/d and Delta for the tiny d.
    loss=Jx*delta/(3*J0)
    launch=scalar('2/3')+loss
    output=2/(3*rho)-loss/rho**2
    quarter=1/(2*rho)-9*loss/(16*rho**2)
    dilation=(nu*(2*PI+scalar('.1'))).exp()
    check(4*delta.u<width*A and dilation.u<4*A,'admissible collar')
    check(launch.u<F('.666667')*A and output.l>F('1.919451')*A
          and quarter.l>F('1.439588')*A,'restart collar margins')
    check(q0.u<A and rho.u<F('.348')*A and (rho**2).u<F('.121')*A,'outer costs')
    return dict(weighted_upper=ceil(A*wd),field_upper=omega.u,time_upper=omega_t.u,
                radial_upper=omega_z.u,H_upper=H.u,Hx_upper=Hx.u,Jx_upper=Jx.u,
                J_lower=minimum.l,dilation_upper=dilation.u,launch_upper=launch.u,
                output_lower=output.l,reserved_lower=quarter.l,
                exterior_costs=[rho.u,(rho**2).u])


def run(out,jobs,n):
    check(not out.exists(),'choose a new output directory')
    n0,fields=rt.read()
    params,_=rt.phase(n0,fields)
    cone,center,I=prepare(params,fields)
    cells,prices=partition(n,jobs)
    J0,jets=section(fields,cone,center,I)
    q0=T.exp()*rho**2
    alpha=q0/rho
    eps_cone=T/(2*PI*nu)-1
    ir=1/rho
    check(F('2.87')*A<ir.l and ir.u<F('2.88')*A and q0.u<F('.676')*A,'cone')
    for v,maximum in zip((q0*rho.sqrt(),q0*rho,q0*rho**2),('.40','.24','.09')):
        check(v.u<F(maximum)*A,'cone contraction')
    width=collar(fields[2],J0,q0,prices['J_generator'])
    values=dict(T=T,nu=nu,rho=rho,phi=phi,pi=PI,q0=q0,rho_inv=ir,alpha=alpha,
                epsilon_cone=eps_cone)
    out.mkdir(parents=True)
    raw=(json.dumps(cells,separators=(',',':'))+'\n').encode()
    (out/'cells.json').write_bytes(raw)
    sources=[HERE/'verify.py',BASIC/'coefficients.py',BASIC/'fixed.py',Path(rt.__file__)]
    report=dict(status='PASS_TURN_AXIS_GIVEN_RT',units=A,
                parameters={k:v.pair() for k,v in values.items()},section=jets,collar=width,
                windows=prices,rt_parameter_units=rt.Q,rt_parameters=params,
                partitions=dict(initial=n,accepted=len(cells),maximum=max(v[1] for v in cells),
                                columns=['j','n',*WINDOWS],sha256=sha256(raw).hexdigest()),
                inputs=dict(rt=rt.PIN,trial=digest(MODE)),
                source_sha256={str(k.relative_to(ROOT)):digest(k) for k in sources},
                assumptions=['Analytic RT background, weighted correction and parities',
                             'Optical chart, physical clock and equations, regular through the cone',
                             'Integer arithmetic, Python and faithful input handling'])
    (out/'certificate.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(report['status'],len(cells),'cells',flush=True)
    print('lower bounds', {k:v/A for k,v in prices.items()})
    print('collar', {k:v/A for k,v in width.items() if type(v)==int})


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--cells',type=int,default=512)
    opts=p.parse_args()
    run(opts.out,opts.jobs,opts.cells)

