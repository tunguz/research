"""Independent standard-library integer comparison of all slabs and return windows."""
import argparse
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from hashlib import sha256
import json

HERE=Path(__file__).resolve().parent
RT='db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
MODE='02cf6b1db42259bf997f7b5268712dada586768a2b50c47d91ff2a57f5503018'
STAGE2='ae2e9996562fb643a861caa2a0a24a75347f3c5d1fa59bbf86a5be6f252805d1'
ORDER=('c','k','lambda','v','wU','wV','dU','dW','axisU','axisSlope','curvU','curvW','curvD','suffix')
UNIT=1<<144
P=14
ZERO=Q(0)
ONE=Q(1)


def check(ok,label):
    if not ok:
        raise ValueError(label)


def ceil(x):
    return -(-x.numerator//x.denominator)


def decimal(x,places=26,down=False):
    x=Q(x)*10**places
    n=-ceil(-x) if down else ceil(x)
    s=str(abs(n)).zfill(places+1)
    return ('-' if n<0 else '')+s[:-places]+'.'+s[-places:]


def pi():
    def atan(q):
        seq=[Q((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(60)]
        return sum(seq),sum(seq)-seq[-1]
    l,h=atan(5)
    a,b=atan(239)
    return 16*l-4*b,16*h-4*a


def step(B,x,p=P):
    """B is the nonnegative time-scaled matrix in UNIT ticks. x in UNIT ticks."""
    check(len(x)==len(B)==5 and all(len(row)==5 for row in B),'five rows')
    check(all(type(z) is int and z>=0 for row in B for z in row) and
          all(type(z) is int and z>=0 for z in x),'positive comparison')
    def apply(v):
        return [sum(t*w for t,w in zip(row,v,strict=True)) for row in B]
    result=list(x)
    term=x
    for k in range(1,p+1):
        scale=k*UNIT
        term=[(v+scale-1)//scale for v in apply(term)]
        result=[u+v for u,v in zip(result,term)]
    check(all(2*w<=(p+1)*UNIT*v for v,w in zip(term,apply(term))), 'Taylor remainder')
    return [u+v for u,v in zip(result,term)]


def data_axis(axis):
    check(axis['rt']==RT and axis['mode']==MODE,'axis data')
    n=axis['cells']
    dep,mid,arr,before,after=axis['counts']
    check(n>=32768 and min(dep,mid,arr,before,after)>0 and dep+mid+arr>=n,'time windows')
    left,right=map(Q,axis['phi'])
    Tlo,Thi=map(Q,axis['T'])
    slopes=axis['windows']
    check(0<left<right<6 and Q('1.72')<Tlo<Thi<Q('1.73'),'time coordinates')
    c=Q(slopes['clock'])
    speed=min(Q(slopes['departure']),Q(slopes['arrival']))
    floor=Q(slopes['interior'])
    check(c>Q('.24709') and speed>Q('15.592') and floor>Q('1.404'),'turn estimates')
    check(Q(slopes['before'])>Q('1.441') and Q(slopes['after'])>Q('1.404'),'arrival edges')
    return left,right,c,speed,floor,Tlo,Thi


def gains(data,axis,extra=Q('1e-4')):
    l,r,cmin,speed,floor,_,Thi=data_axis(axis)
    n=data['phases']
    rows=data['rows']
    scale=data['scale']
    check(data['raw']==RT and list(data['columns'])==list(ORDER) and
          scale==10**18 and Q(data['wave_limit'])==Q('.002'),'comparison units')
    check(type(data['radial']) is int and data['radial']>=64 and data['bits']>=100,'mesh')
    check(type(n) is int and n>0 and n==len(rows) and
          all(len(row)==15 and all(type(x) is int and x>=0 for x in row) and
              row[0]==i and min(row[1:])>0 for i,row in enumerate(rows)), 'cell cover')
    check(max(row[-1] for row in rows)<scale,'inward speed')
    lo,hi=pi()
    hmin,hmax=2*lo/n,2*hi/n
    check(0<extra<=Q('.08'),'end window')
    first=l//hmax
    end=ceil((r+extra/cmin)/hmin)+n
    # From now on L2 and sup norms are in units of the input radius.
    X=[isqrt(UNIT**2//45)+1,(UNIT+2)//3,UNIT,UNIT,UNIT]
    price=ZERO
    duration=ZERO
    for j in range(first,end):
        c,k,rate,v,wU,wV,dU,dW,axisU,slope,tU,tW,tD,suffix=[Q(z,scale) for z in rows[j%n][1:]]
        check(c>=cmin and k>0,'speed')
        # Integer matrix after a nonnegative upper enclosure of each time step.
        step_size=c*hmax
        duration+=step_size
        A=[[rate,0,0,0,0],[v,k,0,0,0],[wU,wV,max(ZERO,2*k-1),0,0],
           [dU,0,dW,max(ZERO,3*k-2),0],[tU,0,tW,tD,max(ZERO,4*k-3)]]
        B=[[ceil(t*step_size*UNIT) for t in row] for row in A]
        X=step(B,X)
        price=max(price,(X[3]+X[2]+axisU*slope*X[0])/(2*UNIT))
    check(end-first>n and duration>Thi+extra,'insufficient duration')
    return dict(first=first,stop=end,gains=X,axis=price,cover=duration,extra=extra,
                inward=ONE-Q(max(row[-1] for row in rows),scale))


def event(state,axis,eps):
    _,_,_,speed,floor,lo,hi=data_axis(axis)
    extra=state['extra']
    check(eps>0 and 0<extra<=Q('.08'),'radius or duration')
    u,v,w,d,j=[Q(z,UNIT)*eps for z in state['gains']]
    n=w/2
    e=state['axis']*eps
    check(w<Q('.002') and n<floor and e<speed,'wave exit or slope')
    dt=n/(speed-e)
    check(dt<extra,'return outside controlled window')
    edges={} if extra<Q('.08') else {
        name+'_floor':decimal(Q(axis['windows'][name])-n,22,True) for name in ('before','after')}
    return dict(**edges,radius=decimal(eps,30),U=decimal(u,40),V=decimal(v,40),W=decimal(w,40),
                D=decimal(d,40),C2_only=decimal(j,40),velocity=decimal(n,40),slope_error=decimal(e,40),
                slope_floor=decimal(speed-e,22,True),interior_floor=decimal(floor-n,22,True),
                timing=decimal(dt,40),absolute=[decimal(lo-dt,32,True),decimal(hi+dt,32)])


def stored(path):
    raw=path.read_bytes()
    return json.loads(raw),sha256(raw).hexdigest()


def join(axis,spectral):
    """Exact comparisons against the independent spectral theorem at the same cut."""
    check(spectral['result']=='PASS_GIVEN_RT_AND_CONTINUUM_IDENTITIES' and
          spectral['cut']=='true rising turn','spectral cut')
    for name in ('nu','T','phi','q0'):
        l,h=map(Q,axis[name])
        L,H=map(Q,spectral[name])
        check(0<L<=l<h<=H,'spectral agreement '+name)
    c=spectral['circle']
    d=spectral['dominant']
    check(c['exterior_rank']==3 and 0<Q(c['feedback'])<1 and Q(d['mu'][0])>100,
          'rank or dominant line')
    price,error=Q(d['left']),Q(d['tangent'])
    eta=price*error
    check(0<price<Q('60.4') and 0<error<Q('1.85e-17') and eta<Q('1.12e-15'),'orientation')
    boxes={'J0':('3.03786','3.03787'),'J1':('.41433','.41434'),
           'f1':('160.54304','160.54305'),'a0':('37.45939','37.45940'),
           'det':('12027.68','12027.70'),'ca':('-.027775618312','-.027775618311'),
           'cb':('-.013371264772','-.013371264771')}
    for name,(low,high) in boxes.items():
        l,h=map(Q,axis['jets'][name])
        check(Q(low)<l<h<Q(high),'jet '+name)
    collar=axis['collar']
    check(Q(collar['J_lower'])>Q('.542') and Q(collar['Jx_upper'])<8689 and
          Q(collar['input_upper'])<Q('.7') and Q(collar['output_lower'])>Q('1.8')
          and Q(collar['growth_upper'])<4,'collar margins')
    r,R=map(Q,axis['rho'])
    a,b=map(Q,axis['q0'])
    L,H=map(Q,spectral['gauge'])
    check(Q('2.87')<L<=1/R<1/r<=H<Q('2.88') and b<Q('.676'),'gauge')
    check(b*b*R<Q('.40')**2 and b*R<Q('.24') and b*R**2<Q('.09'),'dilation')
    pl,ph=pi()
    old={'rho':(r,R,'0.3473214476856494','2.48e-17'),
         'a':(a/R,b/r,'1.944921537182412','3.80e-16'),
         'exponent':(Q(axis['T'][0])/(2*ph*Q(axis['nu'][1]))-1,
                     Q(axis['T'][1])/(2*pl*Q(axis['nu'][0]))-1,
                     '.6290484760937671','3.90e-17')}
    for name,(l,h,center,width) in old.items():
        check(Q(center)-Q(width)<=l<=h<=Q(center)+Q(width),'cone '+name)
    return dict(eta_error=decimal(eta,34),gauge=spectral['gauge'],jets=axis['jets'],
                collar=collar,dilation={k:[decimal(l,26,True),decimal(h,26)]
                                        for k,(l,h,_,_) in old.items()},
                H2_squared=decimal(b*b*R),C2=decimal(b*R),C3=decimal(b*R**2))


def history(long):
    for key,box,sl,mid,pre,dt,lo,hi in [
            ('2e-27',('8.9209102e-11','9.9190670e-4','4.7568061e-2'),'14.99365868',
             '1.317746592','1.340633039','3.307754043e-5','1.722693123573482','1.722759278654340'),
            ('3.5e-11',('5e-5','.005','.25','25'),'14.99584675',
             '1.317509159','1.340395606','4.890594634e-5','1.722677295167574','1.722775107060248')]:
        e=long[key]
        for name,value in zip(('U','W','D','C2_only')[:len(box)],box,strict=True):
            check(Q(e[name])<Q(value),'historical box '+name)
        check(Q(e['slope_floor'])>Q(sl) and Q(e['interior_floor'])>Q(mid) and
              Q(e['before_floor'])>Q(pre) and Q(e['after_floor'])>Q(mid),'historical signs')
        check(Q(e['timing'])<Q(dt) and Q(lo)<Q(e['absolute'][0])<Q(e['absolute'][1])<Q(hi),
              'historical time')


def returns(data,axis):
    result={}
    for extra in ('1e-4','.08'):
        state=gains(data,axis,Q(extra))
        check(state['inward']>Q('.04250887882'),'cone margin')
        events={r:event(state,axis,Q(r)) for r in ('2e-27','3.5e-11','1e-10','3e-10','4e-10')}
        result[extra]=dict(first=state['first'],stop_exclusive=state['stop'],
                           gains=[decimal(Q(v,UNIT)) for v in state['gains']],
                           axis_gain=decimal(state['axis']),duration_upper=decimal(state['cover']),
                           events=events)
    short=result['1e-4']['events']
    long=result['.08']['events']
    history(long)
    for key,dt,speed in [('2e-27','1.13e-21','15.59'),('3.5e-11','1.99e-5','15.42'),
                         ('1e-10','5.8e-5','15.11'),('4e-10','3.88e-5','15.50')]:
        e=short[key]
        check(Q(e['timing'])<Q(dt) and Q(e['slope_floor'])>Q(speed),'short return '+key)
    e=long['3e-10']
    check(Q(e['U'])<Q('5e-5') and Q(e['W'])<Q('.005') and Q(e['D'])<Q('.25')
          and Q(e['C2_only'])<25 and Q(e['timing'])<Q('4.89e-5'),'larger C2 ball')
    check(Q(long['4e-10']['slope_floor'])>Q('15.45'),'larger C1 ball')
    return dict(inward_floor=decimal(state['inward'],24,True),windows=result)


def run(coefs=HERE/'coefficients.json'):
    files={'coefficients':coefs,'axis':HERE/'axis.json','algebra':HERE/'algebra.json',
           'stage2':HERE.parent/'spectral-independent'/'certificate.json'}
    inputs,hashes={},{}
    for key,path in files.items():
        inputs[key],hashes[key]=stored(path)
    check(hashes['stage2']==STAGE2,'Stage 2 premise')
    algebra=inputs['algebra']
    check(algebra['status']=='PASS_EXACT_IDENTITIES' and
          set(algebra['groups'])==set('radial segment transport kernel centered curvature labels gauge'.split())
          and algebra['count']==sum(map(len,algebra['groups'].values()))==96,'algebra')
    axis=inputs['axis']
    data=inputs['coefficients']
    return dict(status='PASS_CONDITIONAL_STAGE_3_ENCLOSURES',sha256=hashes,rt=RT,mode=MODE,
                assumptions=['RT solution, weighted 2^-277 correction and chart identities',
                             'classical continuation and transport identities',
                             'independent Stage 2 theorem for splitting and orientation only'],
                scope='One core turn. C2_only requires the C2 input radius. No numerical retention radius.',
                mesh=[data['phases'],data['radial']],bits=data['bits'],order=P,
                background_windows=axis['windows'],T=axis['T'],section=join(axis,inputs['stage2']),
                **returns(data,axis))


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    cli.add_argument('--coefficients',type=Path,default=HERE/'coefficients.json')
    args=cli.parse_args()
    dest=HERE/'certificate.json'
    result=run(args.coefficients)
    raw=json.dumps(result,indent=2)+'\n'
    if args.coefficients==HERE/'coefficients.json':
        if args.write:
            dest.write_text(raw)
        else:
            check(dest.read_bytes()==raw.encode(),'certificate mismatch')
    else:
        check(not args.write,'alternate grid cannot replace the primary certificate')
    print(raw,end='')
