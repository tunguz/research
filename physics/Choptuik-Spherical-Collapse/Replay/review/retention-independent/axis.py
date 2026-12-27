"""Enclose the axial RT windows, physical section jets and collar from dyadics."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import sys

from flint import acb as C, arb as R, ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'trial-independent'))
import phase

MODE = HERE.parents[1]/'plan/centre_cone/results/bondi_stage4_refined_mode.json'
MODE_SHA = '02cf6b1db42259bf997f7b5268712dada586768a2b50c47d91ff2a57f5503018'
EPS = R((1,-277))
N = 32768


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def lower(x, places=24):
    n, k = map(int, R(x).lower().man_exp())
    v = ((n<<max(k,0))*10**places)//(1<<max(-k,0))
    return str(v)+'e-'+str(places)


def upper(x, places=24):
    a = lower(-x,places)
    return a[1:] if a.startswith('-') else '-'+a


def bounds(x, places=24):
    return [lower(x,places),upper(x,places)]


def moment_table(n):
    """Integral on [-1,0] of T_j(z)/(1-z), j=0 to n."""
    def at_zero(j):
        return (1,0,-1,0)[j%4]
    def jump(j):
        return R(at_zero(j)-(-1)**j)/(2*j)
    v = [R(2).log()]
    change = R(-1)
    if n:
        v.append(v[0]+change)
    for j in range(1,n):
        integral = -R(1)/2 if j==1 else jump(j+1)-jump(j-1)
        # J_(j+1) - 2 J_j + J_(j-1) = -2 int T_j
        change -= 2*integral
        v.append(v[-1]+change)
    return v


def raw_rows(raw):
    """Exact radial traces and jets before complex phase rotation."""
    v = {key:[[0,0] for _ in range(225)] for key in ('cone','axis','outer','A','Az','Azz')}
    for (f,m,n),(a,b) in raw.items():
        if not f:
            continue
        w = (2 if n else 1)*(2 if m else 1)
        val = (1,0,-1,0)[n%4]
        if f==2:
            rows=(('cone',1),('axis',val),('outer',(-1)**n))
        else:
            rows=(('A',val),('Az',n*(0,1,0,-1)[n%4]),('Azz',-n*n*val))
        for key,r in rows:
            entry=v[key][m//2]
            entry[0]+=w*r*a
            entry[1]+=w*r*b
    return v


def decompose(raw,nu,phi):
    """Rows are phased relative to the true rising turn. I is log(1/J_axis)."""
    v=raw_rows(raw)
    h=R(2).log()/nu
    rows={}
    for name,entries in v.items():
        t = phi if name in ('cone','outer') else phi-h
        p = int(name.startswith('A'))
        rows[name]=[C(a,b)*C(0,t*(2*k+p)/2).exp()/phase.DEN
                    for k,(a,b) in enumerate(entries)]
    # Derivative identity on the actual echo. Only the zero Fourier
    # coefficient needs a radial integral.
    m=moment_table(1349)
    mean=sum(m[n]*raw.get((2,0,n),(0,0))[0]*(2 if n else 1) for n in range(len(m)))
    d=[u-v for u,v in zip(rows['cone'],rows['axis'],strict=True)]
    check(abs(d[0])<2*EPS,'incompatible mean traces')
    rows['I']=[C(mean/(phase.DEN*nu))]+[z/C(0,k) for k,z in enumerate(d) if k]
    rows['Ip']=[C(0)]+d[1:]
    return rows


def series_at_zero(rows,key,j=0):
    p=int(key.startswith('A'))
    return sum((z*C(0,R(2*k+p)/2)**j).real for k,z in enumerate(rows[key]))


def amplitudes(row,p,j):
    return sum(abs(z)*(R(2*k+p)/2)**j for k,z in enumerate(row)).upper()


def samples(row,p,n,shift,order=0):
    """Evaluate sum Re(a_k exp(i(k+p/2)t)) and derivatives on a uniform grid."""
    check(p in (0,1) and len(row)<n,'time row')
    a=[C(0)]*n
    for k,z in enumerate(row):
        omega=C(0,R(2*k+p)/2)
        a[-k]=z*(omega**order if order else 1)*(omega*shift).exp()
    values=C.dft(a)
    if p:
        return [(z*C(0,R(j)*R.pi()/n).exp()).real for j,z in enumerate(values)]
    return [z.real for z in values]


def cells(row,p,n,correction,j=0):
    """Midpoint Taylor enclosure on each closed optical cell."""
    h=R.pi()/n
    a=samples(row,p,n,h,j)
    d=samples(row,p,n,h,j+1)
    tail=correction+h*h*amplitudes(row,p,j+2)/2
    return [v+R(0,(h*abs(w)+tail).upper()) for v,w in zip(a,d,strict=True)]


def clock_edges(row,nu,n,T):
    prim=[C(0)]+[z/C(0,k) for k,z in enumerate(row) if k]
    x=samples(prim,0,n,R(0))
    slope=nu-row[0].real
    edge=[slope*(2*j*R.pi()/n)+x[0]-y+R(0,7*EPS) for j,y in enumerate(x)]
    check(edge[0].contains(0) and 2*R.pi()<7,'phase origin')
    edge[0]=R(0)
    edge.append(T)
    check(all(a<b for a,b in zip(edge,edge[1:])),'time ordering')
    return edge


def windows(rows,nu,T,n=N):
    h=R(2).log()/nu
    b=R(1)/(2*R(2).sqrt()*nu)
    c=[nu-v for v in cells(rows['cone'],0,n,EPS)]
    edge=clock_edges(rows['cone'],nu,n,T)
    logj=cells(rows['I'],0,n,(h+2)*EPS)
    dlogj=cells(rows['Ip'],0,n,2*EPS)
    A=cells(rows['A'],1,n,EPS)
    Ap=cells(rows['A'],1,n,64*EPS,1)
    dep,arr,mid,before,after=[],[],[],[],[]
    gap=R(2)/25
    left,right=gap,T-gap
    check(0<left<right<T and min(z.lower() for z in c)>0,'clock or window')
    for j,(u,du,a,da,v) in enumerate(zip(logj,dlogj,A,Ap,c,strict=True)):
        scale=-b*u.exp()
        value=scale*a
        ds=scale*(da+du*a)/v
        # Include ambiguous contacts. Arrival beyond T uses exact scalar reversal.
        l,r=edge[j],edge[j+1]
        if not l>left:
            dep.append(ds.lower())
            if not r<left:
                after.append(value.lower())
        if not l>right and not r<left:
            mid.append(value.lower())
        if not r<right:
            arr.append((-ds).lower())
            if not l>right:
                before.append(value.lower())
    families=[dep,mid,arr,before,after]
    check(all(families) and sum(map(len,families[:3]))>=n,'window cover')
    floors=dict(departure=min(dep),interior=min(mid),arrival=min(min(arr),min(dep)),
                before=min(before),after=min(after),clock=min(v.lower() for v in c))
    for key,limit in zip(('departure','interior','arrival','before','after','clock'),
                         ('15.592','1.404','15.592','1.441','1.404','.24709'),strict=True):
        check(floors[key]>R(limit),'insufficient window '+key+': '+str(floors[key]))
    return {k:lower(v) for k,v in floors.items()},list(map(len,families))


def trial_jets(data):
    n=data['n_chebyshev']
    check(len(n)==193 and all(type(v) is int for v in n)
          and data['denominator']==1<<160,'trial format')
    values=[(-1)**j*v for j,v in enumerate(n)]
    return R(2*sum(values))/2**160,-R(6*sum(j*j*v for j,v in enumerate(values)))/2**160


def jets(rows,nu,trial):
    def point(key,j=0):
        return series_at_zero(rows,key,j)
    h=R(2).log()/nu
    I=point('I')+R(0,(h+2)*EPS)
    J0=1+(point('outer')+R(0,EPS))/nu
    J1=(-I).exp()
    D=-(point('axis')+R(0,EPS))/nu
    clock=nu-point('cone')+R(0,EPS)
    b0=nu*J1/clock
    check(nu>R('.16') and clock>0 and J0>0 and J1>0,'nonpositive ray')
    check((point('A')+R(0,EPS)).contains(0),'rising zero')
    # True mixed derivatives at the axis by Cauchy with polyradius .01.
    check((R(1)/200).exp()<R(65)/64 and R(2)+R(1)/50<R(41)/20,'Cauchy disks')
    def partial(key,j):
        degree={'A':0,'Az':1,'Azz':2}[key]+j
        check(degree in (1,2),'jet order')
        return point(key,j)+R(0,(100 if degree==1 else 20000)*EPS)
    u1,z1=-1/(2*nu),R(1)/2
    u2,z2=1/(4*nu),-R(1)/2
    d1=u1*partial('A',1)+z1*partial('Az',0)
    d2=(u1*u1*partial('A',2)+2*u1*z1*partial('Az',1)+z1*z1*partial('Azz',0)
        +u2*partial('A',1)+z2*partial('Az',0))
    f1=3*d1/(2*R(2).sqrt()*nu*J1**2)
    f2=-2*(d2-(1+3*D)*d1)/(R(2).sqrt()*nu*J1**3)
    a0=b0*f1
    a1=b0*f2-2*f1
    det=2*a0*f1
    W0,W1=trial_jets(trial)
    ca=W0/a0
    cb=(W1-ca*a1)/(2*f1)
    # Redundant derivation of a0 from the oriented optical time derivative.
    axis_slope=-partial('A',1)/(2*R(2).sqrt()*nu*clock*J1)
    check(a0.overlaps(2*axis_slope) and axis_slope>0,'axial compatibility')
    check((W0-ca*a0).contains(0) and (W1-ca*a1-2*cb*f1).contains(0),'section jets')
    check(f1>R('160.54') and a0>R('37.45') and det>R('12027.68'),'section determinant')
    check(abs(cb-ca)<R('.015') and abs(cb)<R('.014'),'section coefficients')
    return dict(J0=J0,J1=J1,D=D,clock=clock,b0=b0,f1=f1,f2=f2,a0=a0,a1=a1,
                det=det,W0=W0,W1=W1,ca=ca,cb=cb)


def collar(raw,nu,T,rho,q0,J0):
    # All-phase Jacobian on the entire interval [-1e-12,0].
    fm=[R(65)**m/64**m for m in range(450)]
    fn=[R(5)**j/4**j for j in range(1350)]
    field=EPS+sum((abs(a)+abs(b))*(1+bool(m))*(1+bool(j))*fm[m]*fn[j]
                  for (i,m,j),(a,b) in raw.items() if i==2)/phase.DEN
    check(field<3,'weighted field 2 norm')
    length=R('1e-12')
    den=1-length
    check(2+2*(R('.01')+2*length/den)<R(41)/20,'radial exterior')
    h=field/(nu*den)
    hx=(64*field/(nu*den)+100*field*2/den**2)/(nu*den)+h/den
    E=(length*h).exp()
    Y=(1+length)*E
    J=E+Y*h
    Jx=h*E+J*h+Y*hx
    floor=J0*(-T).exp()-Jx*length
    check(floor>R('.542') and Jx<10**5,'collar uniformity')
    d=R('1e-50')
    unit=2/(3*J0)
    inner=R(2)/3+d*Jx*unit**2/2
    outer=R(2)/(3*rho)-d*Jx*(unit/rho)**2/2
    growth=(nu*(2*R.pi()+R('.1'))).exp()
    check(growth<4 and 4*d*unit<length and inner<R('.7') and outer>R('1.8'),
          'collar slack')
    check(0<rho<1 and 0<q0<1 and rho<R('.925')<R('.95')<1,'exterior gap')
    return dict(J_lower=lower(floor),Jx_upper=upper(Jx),input_upper=upper(inner),
                output_lower=lower(outer),field_upper=upper(field),growth_upper=upper(growth),
                rate1_upper=upper(rho),rate2_upper=upper(rho*rho))


def run(n=N):
    with ctx.workprec(384):
        raw=phase.read()
        nu,T,phi=phase.run(raw)
        rho=(-2*R.pi()*nu).exp()
        q0=T.exp()*rho**2
        payload=MODE.read_bytes()
        check(sha256(payload).hexdigest()==MODE_SHA,'mode identity')
        rows=decompose(raw,nu,phi)
        j=jets(rows,nu,json.loads(payload))
        exterior=collar(raw,nu,T,rho,q0,j['J0'])
        delta=phi-R(1244678822333071)/2**48
        check(0<delta<R('2e-13'),'turn cut')
        with ctx.workprec(160):
            win,counts=windows(rows,nu,T,n)
        return dict(rt=phase.RAW_SHA256,mode=MODE_SHA,nu=bounds(nu,74),phi=bounds(phi,74),
                    T=bounds(T,74),rho=bounds(rho,74),q0=bounds(q0,74),offset=bounds(delta,74),
                    cells=n,counts=counts,windows=win,jets={k:bounds(v,54) for k,v in j.items()},
                    collar=exterior)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--check',action='store_true')
    args=parser.parse_args()
    result=run()
    path=HERE/'axis.json'
    if args.write:
        path.write_text(json.dumps(result,indent=2)+'\n')
    if args.check:
        check(json.loads(path.read_text())==result,'axis record changed')
    print(json.dumps(result,indent=2))
