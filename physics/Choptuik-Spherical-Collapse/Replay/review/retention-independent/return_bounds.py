"""Continuous nonlinear first-return bounds in physical radius and time."""
from __future__ import annotations
import argparse
import json
import multiprocessing as mp
from pathlib import Path
import sys
from flint import arb as R, ctx

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'spectral-independent'))
import high as rays  # Independent RT dyadic reader and analytic ray jets only
sys.path.pop(0)

ZERO,ONE=R(0),R(1)
SCALE=10**18
COLUMNS=('c','k','lambda','v','wU','wV','dU','dW','axisU','axisSlope','curvU','curvW','curvD','suffix')
WAVE_LIMIT='0.002'


def check(ok,why):
    if not ok:
        raise ArithmeticError(why)


def outward(v):
    check(v.is_finite() and v>=0,'invalid price')
    a,b=map(int,v.upper().man_exp())
    return -((-(a<<max(b,0))*SCALE)//(1<<max(0,-b)))


def root(x):
    v=x.upper()
    check(v>=0 and v.is_finite(),'invalid square')
    return v.sqrt().upper()


def norm(a,b):
    return root(a*a+b*b)


def physical_mean(grid,k,fun):
    """Bounds on y^(-k-1) integral_0^y z^k fun(z) dz, including the axis."""
    carry=None
    last=ZERO
    for v in grid:
        check(v.a.overlaps(last) and v.a>=0 and v.b>v.a and v.b<=1, 'radial mesh')
        last=v.b
        f=v.J*v.E**k*fun(v)
        if carry is None:
            carry=f
            cell=f
        else:
            fraction=(v.a/v.b)**(k+1)
            previous=carry
            carry=fraction*previous+(1-fraction)*f
            cell=previous.union(carry)
        yield cell/((k+1)*v.E**(k+1))


def fields(bg,q,psi,c):
    """Use the RT chart from the independent high-source proof, no stored grids."""
    total=ZERO
    data=[]
    dt=bg.log2/(bg.nu*bg.nrad)
    for i in reversed(range(bg.nrad)):
        part=q[i][0]*dt
        E=(-(total+ZERO.union(part))).exp()
        data.append(rays.chart(bg.cells[i],q[i],psi[i],E,bg.nu,bg.log2))
        total+=part
    data.reverse()
    lapse=bg.nu*(-total).exp()/c
    check(lapse>0,'axis lapse')
    return data,lapse


def segment(grid,base,r):
    """Enclose the whole chord between background and wave inside the tube."""
    check(grid and grid[0].a==0 and grid[-1].b==1,'mesh endpoints')
    energy=ZERO
    last=ZERO
    for v in grid:
        check(v.a.overlaps(last) and v.b>v.a and v.J>0 and v.E>0 and v.dt>0,
              'radial mesh')
        last=v.b
        v.dy=v.dt*v.J
        v.y=v.y.intersection(ZERO.union(ONE))
        v.w0=v.w
        v.n0=v.n
        energy+=v.square*v.E*v.J*r*(2*abs(v.n)+r/2)
    shift=energy.abs_upper()
    stretch=(-shift).exp().union(shift.exp())
    b0=base*stretch
    integral=ZERO
    for v in grid:
        part=2*v.square*v.E*v.J*v.n0**2
        v.G=b0*(integral+ZERO.union(part)).exp()
        integral+=part
        v.n=v.n0+R(0,r/2)
        v.w=v.w0+R(0,r)
    b=physical_mean(grid,0,lambda v:v.G)
    s=physical_mean(grid,2,lambda v:2*v.n**2*v.G)
    for v,B,S in zip(grid,b,s,strict=True):
        # b is an average of G, nondecreasing with b(1)=1.
        v.S=S
        v.by=v.y*S
        v.beta=B.intersection(v.G-v.y*v.by).intersection(b0.lower().union(ONE))
        v.F=v.y*v.beta
        v.nb=v.n*v.beta
        v.L=v.n*v.F
        v.M=v.n*(1-v.F)
        v.A=4*(v.y*v.n*v.G-(v.w0-v.n)*(1-v.F))  # y*a
        v.d=-4*(v.n*v.G+(v.w0-v.n)*v.beta)
    return b0


def moments(grid):
    """Integrate the lower-triangle covariance in the variables of the section."""
    suffix=logtail=ZERO
    for i in reversed(range(len(grid))):
        v=grid[i]
        p=v.M**2*v.dy
        v.rr=(suffix+ZERO.union(p)).upper()
        suffix+=p
        if i:
            part=v.M*v.J/v.E*v.logratio
            v.Q=logtail+ZERO.union(part)
            logtail+=part
    for v,x in zip(grid,physical_mean(grid,0,lambda v:v.d),strict=True):
        v.dm=x
    for v,x in zip(grid,physical_mean(grid,0,lambda v:v.d**2),strict=True):
        v.var=x-v.dm**2
    for v,x in zip(grid,physical_mean(grid,1,lambda v:v.nb*(v.d-v.dm)),strict=True):
        v.mix=v.y*x
    for v,x in zip(grid,physical_mean(grid,2,lambda v:v.nb**2),strict=True):
        v.ll=(v.y*x).upper()


def energy_row(v,i):
    """Full row norm of K and contribution of this radial strip to ||sym K||_HS^2."""
    main=v.A**2*v.ll + v.d**2*v.rr
    if i==0:
        # The entire first triangle lies inside the first square.
        row=root(main)+root(v.y*v.S**2)
        return row,(v.dy*row**2).upper()
    row=root(main+v.y*v.S**2+2*v.d*v.by*v.Q)
    g=v.M-v.Q
    centered=v.dm*g-v.d*v.Q-v.S
    square=v.A**2*v.ll + v.y*(g**2*v.var+centered**2)+2*v.A*g*v.mix
    return row,(v.dy*square/2).upper()


def pointwise(v,i,nbpeak):
    """Bounds multiplying U,V in the wave equation and U,W in its derivative."""
    y,w,n,G=v.y,v.w,v.n,v.G
    by,S=v.by,v.S
    n2=n*n
    Z=6*n2*G-3*S
    C=2*v.w0-3*n
    A=-(1-v.F)*v.wy + C*(y*by)+2*y**2*n**3*G
    B=-v.beta*v.wy-C*by-2*y*n**3*G
    if i:
        A+=C/y
        V=2*Z.abs_upper()
    else:
        V=2*Z.abs_upper()+4*C.abs_upper()*nbpeak
    WU=4*root(A**2*v.ll + B**2*v.rr)
    # Differentiate the wave once and keep the shared variations grouped.
    # dG, db use U. dn, dS use W. dS also controls the transported diagonal.
    Cu=6*n2*w-16*n**3+4*y**2*n**5+4*n2*v.w0
    AU=-(1-v.F)*v.wyy+Cu*G*y
    BU=-v.beta*v.wyy-Cu*G
    DU=4*root(AU**2*v.ll+BU**2*v.rr)
    Cn=(12*n*w-48*n2+20*y**2*n**4+8*n*v.w0)*G+12*S
    Cs=3*y*v.wy-4*v.w0-3*w+12*n
    b2=2*(n2*G-S)
    DW=2*b2.abs_upper()+Z.abs_upper()+Cn.abs_upper()/2+Cs.abs_upper()*v.ds
    return tuple(z.upper() for z in (WU,V,DU,DW))


def curvature(grid,nmax):
    """Cost for a C2 input. Split off the first-derivative errors exactly."""
    for v,u in zip(grid,physical_mean(grid,3,
            lambda v:4*v.G*v.n*(v.ny+v.y*v.n**3)),strict=True):
        v.sy0=u.abs_upper()
    def product_change(v):
        n=v.n.abs_upper()
        return 4*v.G*(abs(v.ny)*(ONE/2+n*nmax)+v.y*n**3*(2+n*nmax))
    for v,u in zip(grid,physical_mean(grid,3,product_change),strict=True):
        v.syW=u.abs_upper()
    for v,u in zip(grid,physical_mean(grid,3,
            lambda v:4*v.G*v.n.abs_upper()/3),strict=True):
        v.syD=u.abs_upper()
    U=W=D=ZERO
    for v in grid:
        y,n,w,G,ny,wy,S=v.y,v.n,v.w,v.G,v.ny,v.wy,v.S
        H=12*n-7*w
        P=(16*n**2*wy+20*n*ny*w-48*n**2*ny+20*y**2*n**4*ny+
           20*y*n**4*w-24*y*n**5+8*y**3*n**7)
        Pn=(32*n*wy+20*ny*w-96*n*ny+80*y**2*n**3*ny+
            80*y*n**3*w-120*y*n**4+56*y**3*n**6)
        Pw=20*n*ny+20*y*n**4
        Au=-(1-v.F)*v.wyyy+P*G*y
        Bu=-v.beta*v.wyyy-P*G
        U=max(U,4*root(Au**2*v.ll+Bu**2*v.rr))
        W=max(W,((abs(Pn)/2+abs(Pw))*G+13*v.sy0+
                 abs(12*ny-13*wy+4*y*v.wyy)*v.ds+abs(H)*v.syW).abs_upper())
        D=max(D,(abs(16*G*n**2-13*S)+abs((20*n*w-48*n**2+20*y**2*n**4)*G
                                          +12*S)/3+abs(H)*v.syD).abs_upper())
    return U.upper(),W,D


def suffix_bound(grid):
    """Supremum of the mean of b_y on [y,1], including the limiting endpoint."""
    mean=height=mass=ZERO
    for v in reversed(grid):
        h=v.by.abs_upper()
        check(v.dy>0,'cell mass')
        previous=mean
        if mass==0:
            mean=h
        else:
            m,s=(mass.upper(),v.dy.lower()) if mean>h else (mass.lower(),v.dy.upper())
            mean=((m*mean+s*h)/(m+s)).upper()
        # A partial suffix lies between the old and new bounds. The direct
        # b-value also bounds this cell, but only away from the cone.
        cell=max(mean,previous)
        if v.y.upper()<1:
            cell=min(cell,((1-v.beta.lower())/(1-v.y.upper())).upper())
        height=max(height,cell)
        mass+=v.dy
    return height


def comparison(grid,base,r):
    b0=segment(grid,base,r)
    nmax=max(v.n.abs_upper() for v in grid)
    moments(grid)
    for v,x in zip(grid,physical_mean(grid,2,
                  lambda v:2*v.G*(v.n.abs_upper()+v.n**2*nmax)),strict=True):
        v.ds=x.upper()
    k=max(v.by.abs_upper() for v in grid)
    mismatch=r*max((v.y*v.ds).abs_upper() for v in grid)
    H=nbpeak=V=ZERO
    rates=[ZERO]*4
    for i,v in enumerate(grid):
        nbpeak=max(nbpeak,v.nb.abs_upper())
        a,h=energy_row(v,i)
        V=max(V,a.upper())
        H+=h
        rates=[max(old,new) for old,new in zip(rates,pointwise(v,i,nbpeak),strict=True)]
    check(b0<1 and b0>0,'normalization')
    check((H-(1-b0)**2).upper()>=0,f'negative energy square {H}, {b0}')
    growth=(1+k+mismatch/2)/2+root(H-(1-b0)**2)
    axis=grid[0]
    price=4*b0.upper()*root(axis.rr)
    return [k,growth.upper(),V,*rates,price.upper(),axis.wy.abs_upper(),
            *curvature(grid,nmax),suffix_bound(grid)]


def batch(indices):
    f,g=(rays.boxes(_bg,data,indices) for data in _bg.fields)
    out=[]
    for j,(q,cone),(psi,_) in zip(indices,f,g,strict=True):
        c=_bg.nu-cone
        check(c>R('.24709'),'optical speed')
        data,lapse=fields(_bg,q,psi,c)
        try:
            costs=comparison(data,lapse,R(WAVE_LIMIT))
        except ArithmeticError as problem:
            raise ArithmeticError(f'{j}: {problem}') from problem
        out.append([j,outward(c.upper()),*(outward(a) for a in costs)])
    return out


def build(nr=1024,ns=2048,workers=16,bits=144):
    global _bg
    check(nr>=64 and ns>=64 and ns%16==0 and workers>=1 and bits>=100,'parameters')
    ctx.prec=bits
    ctx.threads=1
    _bg=rays.mesh(nr,ns)
    tasks=[list(range(i,i+16)) for i in range(0,ns,16)]
    table=[]
    if workers==1:
        for task in tasks:
            table.extend(batch(task))
    else:
        with mp.get_context('fork').Pool(workers) as pool:
            for chunk in pool.imap(batch,tasks):
                table.extend(chunk)
                if len(table)%256==0:
                    print('slabs',len(table),flush=True)
    check([a[0] for a in table]==list(range(ns)),'coverage')
    return dict(radial=nr,phases=ns,bits=bits,scale=SCALE,columns=COLUMNS,
                rows=table,raw=rays.dyadic.RAW_SHA256,wave_limit=WAVE_LIMIT)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--workers',type=int,default=16)
    p.add_argument('--radial',type=int,default=1024)
    p.add_argument('--phases',type=int,default=2048)
    p.add_argument('--bits',type=int,default=144)
    p.add_argument('--output',type=Path,default=HERE/'coefficients.json')
    opt=p.parse_args()
    data=build(opt.radial,opt.phases,opt.workers,opt.bits)
    opt.output.write_text(json.dumps(data,separators=(',',':'))+'\n')
