"""One physical turn by signed triangular comparison on waiting-time simplices."""
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, isqrt
from pathlib import Path
import argparse
import json

HERE=Path(__file__).resolve().parent
Q=1<<160
NAMES=('primitive_L2','primitive_sup','W','D','D2')
LONG=F('.08')
SHORT=F('.0001')
GUARD=F('.002')


def check(ok,msg):
    if not ok:
        raise ValueError(msg)


def ceil(a,b):
    check(b>0,'positive divisor')
    return -((-a)//b)


def exp_hi(k):
    """Upper integer for Q exp(k/Q) with |k| <= Q."""
    check(-Q<=k<=Q,'diagonal step')
    u=abs(k)
    if k<0:
        v=Q
        for j in range(32,0,-1):
            v=Q+u*v//(Q*j)
        return ceil(Q*Q,v)
    v=2*Q
    for j in range(32,0,-1):
        v=Q+ceil(u*v,Q*j)
    return v


def diagonal_and_edges(row,scale,duration):
    lo,hi=duration
    check(0<=lo<=hi and 3*hi<=1 and scale>0,'duration')
    _,k,l,v,w_u,w_v,d_u,d_w,_,_,t_u,t_w,t_d,_=row
    rates=(l,k,2*k-scale,3*k-2*scale,4*k-3*scale)
    e=[]
    for r in rates:
        h=hi if r>=0 else lo
        u=ceil(r*h.numerator*Q,scale*h.denominator)
        e.append(exp_hi(u))
    off=((),(v,),(w_u,w_v),(d_u,0,d_w),(t_u,0,t_w,t_d))
    edges=[[(j,ceil(Q*hi.numerator*x,scale*hi.denominator))
            for j,x in enumerate(line) if x] for line in off]
    return e,edges


def advance(start,e,edges):
    """All inputs and outputs use scale Q. Pure diagonal paths can damp."""
    table=[]
    peak=[]
    end=[]
    for i,arcs in enumerate(edges):
        # (path length, entering value times edge product, sum of vertex exponentials)
        paths=[(0,start[i],e[i])]
        incoming=0
        for j,mult in arcs:
            check(0<=j<i and mult>=0,'triangularity')
            for length,value,total in table[j]:
                r=length+1
                v=ceil(value*mult,Q)
                a=total+e[i]
                paths.append((r,v,a))
                incoming+=ceil(v*a,Q*factorial(r+1))
        table.append(paths)
        end.append(incoming+ceil(e[i]*start[i],Q))
        peak.append(incoming+ceil(max(e[i],Q)*start[i],Q))
    return end,peak


def read_inputs(slabs,axis):
    nt,nr,d=slabs['nt'],slabs['nr'],slabs['units']
    rows,low=slabs['rows'],slabs['clock_lower']
    check(all(type(x)==int and x>0 for x in (nt,nr,d)) and len(rows)==len(low)==nt,
          'grid geometry')
    for r,x in zip(rows,low,strict=True):
        check(len(r)==14 and all(type(z)==int and z>=0 for z in r)
              and type(x)==int and 0<x<=r[0] and r[-1]<d,'row or clock')
    check(axis['status']=='PASS_TURN_AXIS_GIVEN_RT','axis status')
    unit=axis['units']
    check(type(unit)==int and unit>0,'axis unit')
    p={}
    for name in ('pi','phi','T','rho','nu','q0'):
        a,b=axis['parameters'][name]
        check(type(a)==type(b)==int and 0<a<=b,'axis interval')
        p[name]=F(a,unit),F(b,unit)
    win={k:F(axis['windows'][k],unit) for k in
         ('clock','slope','tight','interior','before','after')}
    check(0<min(win.values()) and F('3.14')<p['pi'][0]<=p['pi'][1]<F('3.15') and
          0<p['phi'][0]<=p['phi'][1]<2*p['pi'][0],'phase or sign')
    return p,win


def cone(p):
    low,high=p['rho']
    q,r=p['q0']
    lo,hi=p['T']
    aa=(q/high,r/low)
    e=(lo/(2*p['pi'][1]*p['nu'][1])-1,hi/(2*p['pi'][0]*p['nu'][0])-1)
    for xy,x,u in [(p['rho'],'.3473214476856494','2.48e-17'),
                   (aa,'1.944921537182412','3.80e-16'),
                   (e,'.6290484760937671','3.90e-17')]:
        check(F(x)-F(u)<xy[0]<=xy[1]<F(x)+F(u),'historical cone constant '+x)
    check(F('1.7227262011139106749')<lo<=hi<F('1.7227262011139106750'),'physical period')
    check(r*r*high<F('.40')**2 and r*high<F('.24') and r*high**2<F('.09'),'cone')
    return dict(a=list(map(str,aa)),epsilon=list(map(str,e)),
                H2_factor_squared=str(r*r*high),C2_factor=str(r*high),C3_factor=str(r*high**2))


def schedule(slabs,p,win):
    """Yield guaranteed and possible physical times on a full turn and one more."""
    n,d=slabs['nt'],slabs['units']
    h0,h1=(2*x/n for x in p['pi'])
    x,y=p['phi']
    i=int(x//h1)
    check(i==y//h0 and 0<=i<n,'turn is contained in one closed optical slab')
    def part(j,left,right):
        k=j%n
        a=max(win['clock'],F(slabs['clock_lower'][k],d))
        b=F(slabs['rows'][k][0],d)
        check(0<=left<=right and 0<a<=b,'consistent speeds')
        return k,left*a,right*b
    start=part(i,(i+1)*h0-y,(i+1)*h1-x)
    finish=part(i,x-i*h1,y-i*h0)
    turn=[start]+[part(j,h0,h1) for j in range(i+1,i+n)]+[finish]
    l=sum(a for k,a,b in turn)
    r=sum(b for k,a,b in turn)
    check(l<=p['T'][0]<=p['T'][1]<=r and LONG<l,'turn length coverage')
    return turn


def extension(turn,delta):
    """Clip the next cyclic arc to exactly delta units of physical time."""
    check(delta>=0,'negative extension')
    left=right=delta
    out=[]
    for k,a,b in turn:
        if right<=0:
            break
        out.append((k,min(left,a),min(right,b)))
        left,right=max(0,left-b),max(0,right-a)
    check(not right,'insufficient extension')
    return out


def start_vector():
    # Enclose the initial vector divided by e on the fixed lattice.
    return [1+isqrt(Q*Q//45),ceil(Q,3),Q,Q,Q]


def propagate(slabs,plan,initial=None):
    d=slabs['units']
    current=start_vector() if initial is None else initial
    maximum=current[:]
    slope=0
    trace=[]
    for k,lo,hi in plan:
        row=slabs['rows'][k]
        e,edges=diagonal_and_edges(row,d,(lo,hi))
        current,peak=advance(current,e,edges)
        check(all(0<=x<=z for x,z in zip(current,peak,strict=True)),'slab bounds')
        maximum=list(map(max,maximum,peak))
        slope=max(slope,ceil((peak[3]+peak[2])*d*d+row[8]*row[9]*peak[0],2*d*d))
        trace.append([k,*current,*peak])
    return dict(end=current,peak=maximum,slope=slope,trace=trace)


def join(base,extra):
    return dict(peak=list(map(max,base['peak'],extra['peak'])),
                slope=max(base['slope'],extra['slope']),end=extra['end'])


def claims(e,turn,tail,short,win):
    y=[e*x/Q for x in turn['peak']]
    check(y[2]<GUARD,'wave bootstrap')
    # Additional timing uses the background derivative alone.
    speed=win['slope']-e*turn['slope']/Q
    interior=win['interior']-e*tail['peak'][2]/(2*Q)
    before=win['before']-e*tail['peak'][2]/(2*Q)
    after=win['after']-y[2]/2
    check(min(speed,interior,before,after)>0,'opposite signs and uniqueness')
    timing=e*short['peak'][2]/(2*Q*win['tight'])
    check(timing<SHORT,'timing bracket')
    return dict(zip(NAMES,y),slope=speed,interior=interior,before=before,after=after,
                time=timing,slope_error=e*turn['slope']/Q)


def expanded(base,long,short,win,p,angle):
    """Find additional decimal radii by direct inequalities on the fresh gains."""
    def below(x):
        # Largest multiple of 10^-13 strictly below a positive rational.
        return F((x*10**13).__ceil__()-1,10**13)
    def price(name,value):
        r=claims(value,long,base,short,win)
        check(value>F('4e-10') and r['slope']>15,name+' radius')
        return dict(radius=value,**r)
    one=below(GUARD*Q/long['peak'][2])
    box=below(min(GUARD*Q/long['peak'][2],F('.25')*Q/long['peak'][3],
                  F('5e-5')*Q/long['peak'][0],F(25*Q,long['peak'][4])))
    full=price('single',one)
    small=price('box',box)
    check(small['primitive_L2']<F('5e-5') and small['W']<F('.005') and
          small['D']<F('.25') and small['D2']<25,'extended C2 box')
    check(small['time']<F('4.890594634e-5') and p['T'][0]-small['time']>F('1.722677295167574')
          and p['T'][1]+small['time']<F('1.722775107060248') and angle>F('.03713829805')
          and small['slope']>F('14.99584675') and small['before']>F('1.340395606')
          and min(small['interior'],small['after'])>F('1.317509159'),'extended C2 turn')
    return dict(single=full,box=small)


def required(claim,p,angle):
    # Decimal targets entered exactly as printed in the manuscript.
    for e,delta,window,box,minimum in [
            ('2e-27','3.307754043e-5',('1.722693123573482','1.722759278654340'),
             ('8.9209102e-11','9.9190670e-4','4.7568061e-2'),
             ('.04250887882','14.99365868','1.317746592','1.340633039','1.317746592')),
            ('3.5e-11','4.890594634e-5',('1.722677295167574','1.722775107060248'),
             ('5e-5','.005','.25','25'),
             ('.03713829805','14.99584675','1.317509159','1.340395606','1.317509159'))]:
        s=claim[e]
        check(s['time']<F(delta) and F(window[0])<p['T'][0]-s['time'] and
              p['T'][1]+s['time']<F(window[1]),'historical timing '+e)
        check(all(s[k]<F(v) for k,v in zip(('primitive_L2','W','D','D2'),box)),
              'historical norm box '+e)
        check(all(a>F(b) for a,b in zip([angle,s['slope'],s['interior'],s['before'],s['after']],
                                       minimum,strict=True)),'historical transversality '+e)
    check(claim['3e-10']['primitive_L2']<F('1.103e-5') and
          claim['3e-10']['D']<F('.25') and claim['3e-10']['D2']<25,'larger C2 box')
    check(claim['4e-10']['slope']>F('15.451') and angle>F('.06324'),'review signs')
    targets=[('2e-27','1.93e-22','15.599','9.89e-21','1.47e-18','1.36e-16'),
             ('3.5e-11','3.38e-6','15.586','.000173','.02556','2.366'),
             ('1e-10','9.66e-6','15.562','.000495','.07301','6.758'),
             ('3e-10','2.91e-5','15.488','.001483','.2191','20.273'),
             ('4e-10','.000038768','15.451','.001977','.2921','27.030')]
    for e,t,s,w,d,d2 in targets:
        r=claim[e]
        check(r['time']<F(t) and r['slope']>F(s) and r['W']<F(w) and
              r['D']<F(d) and r['D2']<F(d2),'review table '+e)


def save(path,value):
    data=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
    path.write_bytes(data)
    return sha256(data).hexdigest()


def read(path):
    b=path.read_bytes()
    return json.loads(b),sha256(b).hexdigest()


def run(slabs,axis,out):
    grid,s_digest=read(slabs)
    signals,a_digest=read(axis)
    p,win=read_inputs(grid,signals)
    factors=cone(p)
    cycle=schedule(grid,p,win)
    tail1=extension(cycle,SHORT)
    tail2=extension(cycle,LONG)
    base=propagate(grid,cycle)
    near=propagate(grid,tail1,base['end'])
    far=propagate(grid,tail2,base['end'])
    long=join(base,far)
    short=join(base,near)
    angle=1-F(max(z[-1] for z in grid['rows']),grid['units'])
    records={x:claims(F(x),long,base,short,win) for x in
             ['2e-27','3.5e-11','1e-10','3e-10','4e-10']}
    required(records,p,angle)
    records.update(expanded(base,long,short,win,p,angle))
    out.mkdir(parents=True,exist_ok=True)
    plan={name:[[k,str(a),str(b)] for k,a,b in steps] for name,steps in
          [('full',cycle),('near',tail1),('far',tail2)]}
    phash=save(out/'plan.json',plan)
    trace={k:z.pop('trace') for k,z in [('full',base),('near',near),('far',far)]}
    path=save(out/'trace.json',trace)
    result=dict(status='PASS_RETURN_GIVEN_SLABS_AND_AXIS',units=Q,
                nt=grid['nt'],nr=grid['nr'],first=cycle[0][0],cone=factors,
                inward_lower=str(angle),visits={k:len(v) for k,v in trace.items()},
                norms=list(NAMES),gains=dict(full=base,short=short,long=long),
                enclosures={e:{k:str(v) for k,v in row.items()} for e,row in records.items()},
                sha256=dict(slabs=s_digest,axis=a_digest,trace=path,plan=phash,
                            source=sha256(Path(__file__).read_bytes()).hexdigest()))
    save(out/'certificate.json',result)
    print(result['status'])
    for e,r in records.items():
        print(e,{k:float(v) for k,v in r.items()})
    print('inward',float(angle))
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--slabs',type=Path,required=True)
    ap.add_argument('--axis',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    opts=ap.parse_args()
    run(opts.slabs,opts.axis,opts.out)
