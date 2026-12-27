"""Independent periodic face and edge estimates by optical strip oversampling."""
from pathlib import Path
from hashlib import sha256
import gzip
import json
import sys

from flint import arb as R, acb as C, ctx

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parents[1]/'retention-independent'))
import axis
from axis import check, upper, lower, bounds, EPS
import phase

REF=ROOT/'plan/centre_cone/results/bondi_stage4_periodic_residual.json.gz'
REF_SHA='97ecbc5132ac6cd877acd44eda080a77b168968f36bbf5a6be2f8108220ef7f8'
STEPS=32768
BAND=4600
STRIPS=((0,470,0,202),(470,490,124,178),(490,500,150,169),(500,510,165,162),
        (510,520,180,155),(520,525,197,144),(525,530,208,137),(530,536,221,128))


def trial(data):
    check(len(data)==5,'proposal fields')
    result={}
    for name,rows in zip(('D','Q','q','k','a'),data,strict=True):
        check(len(rows)==61,'radial modes')
        for row in rows:
            check(len(row)==69 and all(type(x) is int for x in row),'temporal modes')
            for j,v in enumerate(row):
                check(not v or (j%2==int(name in ('D','Q','q'))),'wrong parity')
        u=[sum(z) for z in zip(*rows,strict=True)]
        if name!='D':
            result[name]=[C(u[k],-u[34+k] if k else 0)/(1<<64) for k in range(35)]
    return result


def traces(raw,nu,phi):
    # Both negative-endpoint fields and their first two optical ray derivatives.
    aux={k:[0]*450 for k in ('b','c','cx','cxx','v','vx','vxx')}
    imag={k:[0]*450 for k in aux}
    for (i,m,j),(a,b) in raw.items():
        if i==0:
            continue
        w=(1+bool(j))*(1+bool(m))
        if i==2:
            aux['b'][m]+=a*w
            imag['b'][m]+=b*w
        w*=(-1)**j
        name='c' if i==2 else 'v'
        for suffix,d in (('',1),('x',-j*j),('xx',j*j*(j*j-1)//3)):
            aux[name+suffix][m]+=a*w*d
            imag[name+suffix][m]+=b*w*d
    rows={key:[] for key in (*aux,'ct')}
    for m in range(450):
        fac=C(0,m*phi/2).exp()/phase.DEN
        t=C(0,R(m)/2)
        a={k:fac*C(l[m],imag[k][m]) for k,l in aux.items()}
        if m%2==0:
            rows['b'].append(a['b'])
            rows['ct'].append(a['c']*t)
        k='v' if m%2 else 'c'
        f,u,h=(a[k+suffix] for suffix in ('','x','xx'))
        rows[k].append(f)
        rows[k+'x'].append(2*u-t*f/nu)
        rows[k+'xx'].append(4*h-4*u-4*t*u/nu+f*((t/nu)**2+t/nu))
    return rows


def geometry(nu,b,c,v,cx,vx,ct):
    den=nu+c
    clock=nu-b
    check(den>0 and clock>0,'degenerate cone')
    J=den/nu
    Jx=(cx-c)/nu+1-J**2
    q=-v/(R(2).sqrt()*den)
    Q=2*q+(vx-v*(1+Jx/J))/(R(2).sqrt()*den*J)
    k=-(b+ct/den)/clock
    return Q,q,k,R(1)


def strip_caps(rows,coefs,nu,T):
    # Complex amplitude bounds on |Im(tau)|<=a. All frequencies m/2.
    a=R(1)/40
    check((a/2).exp()<R(65)/64 and nu>R('.16'),'strip')
    # The weighted correction and first derivatives. Radial field at -1
    # is differentiated in xi, then pulled back by the optical ray.
    wt=(a/2).exp()*64/65
    dt=wt/(2*(1-wt)**2)
    dx=R(180)
    err=dict(b=EPS,c=EPS,v=EPS,ct=EPS*dt,cx=EPS*(2*dx+dt/nu),vx=EPS*(2*dx+dt/nu))
    def mass(k,skip=0):
        offset=int(k.startswith('v'))
        return sum(abs(z)*((R(i)+R(offset)/2)*a).exp() for i,z in enumerate(rows[k]) if i>=skip)+err[k]
    c=mass('c')
    b=mass('b')
    den=nu+rows['c'][0].real-mass('c',1)
    clock=nu-rows['b'][0].real-mass('b',1)
    check(den>0 and clock>0,'complex poles')
    J=(nu+c)/nu
    Ji=nu/den
    Jx=(mass('cx')+c)/nu+1+J**2
    q=mass('v')/den
    Q=2*q+(mass('vx')+mass('v')*(1+Jx*Ji))*Ji/den
    k=(b+mass('ct')/den)/clock
    max_clock=nu+b
    phase_imag=R.pi()/T*a*max_clock
    caps={}
    for key,price in (('Q',Q),('q',q),('k',k),('a',R(1))):
        cap=price+sum(abs(z)*(j*phase_imag).exp() for j,z in enumerate(coefs[key]))
        check(cap<1000,'strip price')
        caps[key]=cap.upper()
    return a,err,caps,max_clock.upper(),dict(time=upper(dt),ray=upper(2*dx+dt/nu),
            den_lower=lower(den),clock_lower=lower(clock),clock_upper=upper(max_clock),
            costs={k:upper(v) for k,v in caps.items()})


def samples(rows,nu,err,n):
    values=[]
    for key in ('b','c','v','cx','vx','ct'):
        data=axis.samples(rows[key],int(key.startswith('v')),n,R(0))
        charge=R(0,err[key].upper())
        values.append([x+charge for x in data])
    u=[C(0)]+[z/C(0,k) for k,z in enumerate(rows['b']) if k]
    integral=axis.samples(u,0,n,R(0))
    increment=(nu-rows['b'][0].real)*2*R.pi()/n
    for j,field in enumerate(zip(*values,strict=True)):
        s=j*increment+integral[0]-integral[j]+R(0,7*EPS)
        yield s,geometry(nu,*field)


def projected(coef,angle):
    powers=[C(1)]
    r=C(0,angle).exp()
    for _ in range(34):
        powers.append(powers[-1]*r)
    return [sum((z*powers[k]).real for k,z in enumerate(row) if not z.is_zero())
            for row in coef.values()]


def tail(a,B,n,h):
    check(a>0 and B>0 and type(n) is int and n>0 and type(h) is int and h>0,'Fourier inputs')
    remainder=2*B*(-a*(h+1)/2).exp()/(1-(-a/2).exp())
    loss=(h*R.pi()/(2*n))**2/2
    check(loss<1,'undersampled')
    return remainder.upper(),loss.upper()


def strips(boxes,pad_Q,pad_q,pad_k):
    # boxes consist of independent, closed cells in the physical clock.
    out=[[] for _ in STRIPS]
    check(min(pad_Q,pad_q,pad_k)>=0,'negative physical error')
    low=R(1)
    high=R(0)
    seen=0
    for Q,q,k in boxes:
        lo=(k.lower()-pad_k).lower()
        hi=(k.upper()+pad_k).upper()
        low=min(low,lo)
        high=max(high,hi)
        check(lo>R('.25') and hi<R('.51') and q.abs_upper()+pad_q<R('.340'),'edge range')
        seen+=1
        for idx,(l,h,qmin,Qmax) in enumerate(STRIPS):
            if hi*1000<l or lo*1000>h:
                continue
            q0=max(R(0),(q.abs_lower()-pad_q).lower())
            Q0=(Q.abs_upper()+pad_Q).upper()
            check(q0*1000>=qmin and Q0*1000<=Qmax,f'strip {idx} at cell {seen}')
            out[idx].append((q0,Q0))
    check(seen and sum(map(len,out))>=seen,'strip cover')
    return dict(k=[lower(low),upper(high)],rows=[
        [len(L),lower(min(a for a,b in L)),upper(max(b for a,b in L))] if L else [0,None,None]
        for L in out])


def verify(rows,nu,T,n=STEPS,h=BAND):
    payload=REF.read_bytes()
    check(sha256(payload).hexdigest()==REF_SHA,'proposal identity')
    coef=trial(json.loads(gzip.decompress(payload)))
    a,err,caps,cmax,report=strip_caps(rows,coef,nu,T)
    keys=list(coef)
    check(keys==['Q','q','k','a'],'proposal order')
    maxima=[R(0)]*4
    trials=[]
    omega=R.pi()/T
    for s,edge in samples(rows,nu,err,n):
        values=projected(coef,s*omega)
        maxima=[max(v,(x-y).abs_upper()) for v,x,y in zip(maxima,values,edge,strict=True)]
        trials.append(values[:3])
    check(len(trials)==n,'sample count')
    diff=[]
    for key,grid in zip(keys,maxima,strict=True):
        remainder,loss=tail(a,caps[key],n,h)
        v=(grid+remainder)/(1-loss)+remainder
        check(v<R('2e-14'),f'face {key} {v}')
        diff.append(v.upper())
    # Each true time lies within cmax*pi/n of a point, with scalar reversal
    # allowed across the seam. Recover true values via the face estimate.
    phase_gap=omega*cmax*R.pi()/n
    variation=[phase_gap*sum(j*abs(z) for j,z in enumerate(coef[key])) for key in keys[:3]]
    balls=[R(0,(cost+e).upper()) for cost,e in zip(variation,diff[:3],strict=True)]
    cells=[tuple(y+r for y,r in zip(row,balls,strict=True)) for row in trials]
    physical=strips(cells,R('1.7e-7'),R('8.5e-8'),R('1.1e-6'))
    upper_caps={}
    for idx,(key,cap) in enumerate(zip(keys[:3],('.187464','.327648','.503382'),strict=True)):
        trial_sup=max(row[idx].abs_upper() for row in trials)/(1-(34*phase_gap)**2/2)
        bound=trial_sup+diff[idx]
        check((34*phase_gap)**2/2<1 and bound<R(cap),f'critical global {key} {bound}')
        upper_caps[key]=upper(bound)
    return dict(proposal=REF_SHA,steps_per_half=n,band=h,strip=report,
                grid_errors={k:upper(v,40) for k,v in zip(keys,maxima,strict=True)},
                mismatch={k:upper(v,40) for k,v in zip(keys,diff,strict=True)},
                critical=upper_caps,padded=physical,thresholds=STRIPS)


if __name__=='__main__':
    with ctx.workprec(384):
        raw=phase.read()
        nu,T,phi=phase.run(raw)
        rows=traces(raw,nu,phi)
        with ctx.workprec(176):
            print(json.dumps(verify(rows,nu,T),indent=2))
