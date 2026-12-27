"""Moving-section secants, interval derivatives and two-sided physical integrals."""
import argparse
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from itertools import zip_longest
import json
from math import comb, lcm
from pathlib import Path

from grid import Grid, Q, I, ONE, check, up, high, digest, dump, floor_weight, columns, local

WINDOWS={'predecessor':('.513137','.5131432','pred'),
         'positive':('.51284','.513151','plus'),
         'negative':('.51313','.51344','minus')}


def primitive(a,d):
    degree=len(a)
    m=lcm(*range(1,degree+1))*4
    b=[2*a[0],*a[1:],0,0]
    p=[0]+[(b[j-1]-b[j+1])*(m//(4*j)) for j in range(1,degree+1)]
    p[0]=sum(p[1::2])-sum(p[2::2])
    return p,m*d


def derivative(a):
    return [(2 if i==0 else 4)*sum(j*a[j] for j in range(i+1,len(a),2))
            for i in range(len(a)-1)]


def change(a,d,amp,t0,dt):
    """Substitute amp*v and t0+dt*u exactly, |u|,|v|<=1."""
    m=lcm(t0.denominator,dt.denominator)
    b,c=int(t0*m),int(dt*m)
    out={}
    for i,time in enumerate(a):
        end=len(time)-1
        p=list(zip_longest(*time,fillvalue=0))
        for j in range(end+1):
            row=[comb(k,j)*b**(k-j)*m**(end-k) for k in range(j,end+1)]
            scale=amp.numerator**i*c**j
            coeff=[scale*sum(t*w for t,w in zip(col[j:],row,strict=True)) for col in p]
            out[i,j]=(coeff,d*amp.denominator**i*m**end)
    return out


def time_derivative(rows,dt):
    return {(i,j-1):([x*500*j*dt.denominator for x in a],d*dt.numerator)
            for (i,j),(a,d) in rows.items() if j}


def fields(grid,case,data):
    lo,hi,key=WINDOWS[case]
    c=250*(F(lo)+F(hi))-257
    b=250*(F(hi)-F(lo))
    amp=F('3.63e-6')*16384 if key=='pred' else F(1)
    d=data['denominator']
    shape={name:change(data[name],d,amp,c,b) for name in ('L','M')}
    shape['Y']={k:primitive(*v) for k,v in shape['L'].items()}
    for name in ('L','M','Y'):
        shape[name+'t']=time_derivative(shape[name],b)
    shape['Gp']={(i,0):([x*amp.numerator**i for x in derivative(a)],d*amp.denominator**i)
                 for i,a in enumerate(data['G'])}
    out={}
    for name,rows in shape.items():
        if name in ('Y','Yt'):
            p,q=rows[0,0]
            err=sum(up(abs(sum(a))*Q,u) for k,(a,u) in rows.items() if k!=(0,0))
            out['E'+name[1:]]=I(sum(p)*Q//q-err,up(sum(p)*Q,q)+err)
        keep=[(a,u,0) for (i,j),(a,u) in rows.items() if i+j<=2]
        tail=sum(up(sum(map(abs,a))*Q,u) for (i,j),(a,u) in rows.items() if i+j>2)
        check(next(iter(rows))==(0,0),'series center')
        selected=grid.ranges(keep)
        out[name]=[mid.widen(tail+sum(v.mag() for v in rest)) for mid,*rest in zip(*selected,strict=True)]
    return out


def section(grid,case,data,work):
    n=grid.n
    lo,hi,key=WINDOWS[case]
    co=columns(work/'flow',key)
    t=fields(grid,case,data)
    E,Et=t['E'],t['Et']
    speed=ONE-Et/E
    density=min(v.l for v in t['L'])
    check(density>Q*F('.218') and E.l>Q*F('.298') and speed.l>Q*F('3.30'),'bracket '+key)

    # Along every segment through the terminal guard, |delta log L|, |delta M| <= r.
    r=high('1e-9')
    factor=ONE.widen(up(Q*r,Q-r))
    gap=high('3e-9')
    check((Q+r+up(r*r,Q-r))**2 <= (Q+gap)*Q,'radius displacement')
    starts=[p.l for p in grid.cells]
    ends=[p.h for p in grid.cells]
    ext=E*factor
    prices=[0]*len(co)
    left=[0]*len(co)
    right=[0]*len(co)
    arrays=[]
    for j,col in enumerate(co):
        row=[]
        for cell,L in zip(grid.cells,t['L'],strict=True):
            z,m=local(col,cell)
            amount=up(z*(L*factor).h*(cell.h-cell.l),ext.l*Q)
            right[j]+=amount
            row.append((z,m,amount))
        arrays.append(row)

    clock=xt_cap=0
    for i in range(n):
        l,m,y,lt,mt,yt=[t[k][i] for k in ('L','M','Y','Lt','Mt','Yt')]
        x=(y/E).unit()
        a=x.widen(gap).unit()
        first,last=bisect_left(ends,a.l),bisect_right(starts,a.h)
        touched=t['Gp'][first:last]
        gp=I(min(v.l for v in touched),max(v.h for v in touched))
        w=E*m/(l*l)
        xt=(yt-x*Et)/E
        xt_cap=max(xt_cap,xt.mag())
        wt=(Et*m+E*mt)/(l*l)-(w*lt/l).times(2)
        secant=(wt+gp*xt)/speed
        weight=floor_weight(a)
        clock=max(clock,up(secant.mag()*Q,weight))
        L=l*factor
        alpha=ext/(L*L)
        wave=alpha*m.widen(r)
        p=(wave+secant+(ONE-a)*gp).mag()
        q=(wave+secant-a*gp).mag()
        for j,row in enumerate(arrays):
            z,u,amount=row[i]
            left[j]+=amount
            price=up(alpha.h*u+2*wave.mag()*z+p*left[j]+q*right[j],weight)
            prices[j]=max(price,prices[j])
            right[j]-=amount
    check(not any(right),'cumulative charge')
    move=(F('1e-9')+F('1.43e-20'))/F(speed.l,Q)
    check(move < F('3.03e-10') and F(gap,Q)+F(xt_cap,Q)*move < F('1e-5'),
          'actual image beyond nominal denominator padding')
    print(case, 'L,E,speed,clock,columns', [v/Q for v in (density,E.l,speed.l,clock,*prices)],flush=True)
    caps={'pred':['2.949e-6','1412.895'],'plus':['9.55e-17','1.785e-11','1586'],
          'minus':['9.55e-17','1.782e-11','1582']}
    check(all(v<Q*F(a) for v,a in zip(prices,caps[key],strict=True)),case+' gains')
    return dict(window=[lo,hi],floor_L=density,floor_E=E.l,floor_speed=speed.l,
                clock=clock,columns=prices,X_tau=xt_cap,time_movement=high(move),
                terminal=digest(work/'flow'/(key+'.end')))


def run(work,n):
    grid=Grid(n)
    p=work/'templates/data.json'
    d=json.loads(p.read_bytes())
    out={k:section(grid,k,d[k],work) for k in WINDOWS}
    dump(work/'moving.json',dict(cells=n,units=Q,rows=out,templates=digest(p)))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--grid',type=int,default=16384)
    a=parser.parse_args()
    run(a.out,a.grid)
