"""Uniform optical-to-physical bounds and the frozen weighted response."""
import argparse
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

from grid import (ROOT, Grid, ONE, Q, I, up, high, floor_weight, check, columns, local,
                  digest, dump, WFILE)

sys.path.insert(0,str(ROOT/'review/trial-reconstruction'))
from calculus import S, Model, scalar, from_ratio, exp_positive, minus_log, interval
from assembly import compose, M_TRIAL


def fields(work):
    trial=work/'trial'
    ray=json.loads((trial/'rays/rays.json').read_bytes())
    face=json.loads((trial/'packets/data.json').read_bytes())
    for p,q,key in [('rays','rays.json','sha256'),('packets','data.json','data_sha256')]:
        meta=json.loads((trial/p/'certificate.json').read_bytes())
        check(digest(trial/p/q)==meta[key],'fresh trial data')
    alpha=scalar(*ray['nu'])
    rho=scalar(*ray['rho'])
    growth=exp_positive(scalar(*ray['T']))
    x=Model([S//2,S//2])
    row=(alpha*(1+x)).inv()
    h=row*Model(*ray['q2'])
    s=(-h.primitive()).exp_integral(0)
    Y=(1-x)*s
    J=s*(1+(1-x)*h)
    Ji=J.inv()
    n=-(Model(*ray['q4'])*row*Ji)*scalar(isqrt(S*S//2),1)
    f=2*n-Y*Ji*n.dx()
    fy=-Ji*f.dx()
    g=(2*J*Y*n*n).primitive(1).exp_integral(1)
    si=s.inv()
    bg=(J*g).hardy(0)*si
    c=bg.at(0).inv()
    G=g*c
    b=bg*c
    by=(1-x)*si*si*(2*G*J*n*n*s*s).hardy(2)
    C=b*fy+by*(2*f-3*n)+2*G*Y*n*n*n
    A=C-(f+Y*fy)
    den=face['denominator']
    D=from_ratio(face['W'],den)
    base=ROOT/'plan/centre_cone/results/bondi_stage4_ray_initial.json'
    quadratic=base.with_name('bondi_stage4_quadratic_profile.json')
    p,q=[json.loads(v.read_bytes()) for v in (base,quadratic)]
    check(p['bits']==200 and q['bits']==54 and len(q['n_chebyshev'])==129
          and len(p['rt_w'])==257,'templates')
    P=from_ratio(p['rt_w'],2**200)
    u=from_ratio(q['n_chebyshev'],2**54)
    Q2=2*u+x*u.dx()
    Py,Dy=compose(Y,P,D)
    # Label y and physical return profiles. The image is the whole interval.
    check(0<rho.a[0]-rho.e[0] and rho.cap()<S,'affine contraction')
    Z,k=compose(x*rho,Y,J)
    a=1-Z.at(1)
    tau=minus_log(a)
    st=500*tau-257
    check(st.cap()*1000<430*S,'terminal time')
    label=(Z-Z.at(1))*a.inv()
    foot=rho*k*Ji
    li=foot*growth
    ei=growth*a
    amp=li*li*ei.inv()
    beta=2*f*li
    sig=fy*ei
    chi=-C*ei
    def end(key):
        out=scalar(0)
        for p in reversed(face['end'][key]):
            out=st*out+from_ratio(p,den)
        return out
    V=end('V')
    T=V.primitive()
    l,m,i=compose(label,V,end('U'),T)
    mm=F(M_TRIAL)
    r=amp*m+beta*l+sig*i+chi*T.at(1)+interval(mm,mm)*Dy
    # Derivative in physical x, separating the four sup errors.
    out=dict(A=A,C=C,f=f,fy=fy,J=J,Y=Y,foot=foot,label=label,amp=amp,D=D,Dy=D.dx(),
             Q2=Q2,Qy=Q2.dx(),init=Py-f,init_y=(Py-f).dx()*Ji,
             residual=r.dx()*Ji, U=amp.dx()*Ji,V=(beta.dx()+sig*label.dx())*Ji,
             Vy=beta*label.dx()*Ji,Uy=amp*label.dx()*Ji,
             prefix=sig.dx()*Ji,total=chi.dx()*Ji)
    return out, {p.name:digest(p) for p in (base,quadratic,trial/'certificate.json',WFILE)}


def bound(work,n):
    models,pins=fields(work)
    grid=Grid(n)
    vals=grid.ranges([(v.a,S,up(Q*v.e[0],S)) for v in models.values()])
    f=dict(zip(models,vals,strict=True))
    col=columns(work/'flow','base')[1]
    maxima={}
    def charge(k,x):
        maxima[k]=max(maxima.get(k,0),x)

    def cell(i):
        return {k:row[i] for k,row in f.items()}
    # Optical order increases while physical and label radii decrease.
    # Integrate the log-density column in physical radius.
    incident=[]
    for i in range(n):
        r=cell(i)
        z,m=local(col,r['label'].unit())
        incident.append((z,m,up(z*(r['Y'].unit().h-r['Y'].unit().l))))
    prefix=sum(x[2] for x in incident)
    suffix=0
    for i in range(n):
        r=cell(i)
        z,m,piece=incident[i]
        suffix+=piece
        W=floor_weight(r['Y'].unit())
        w=floor_weight(grid.cells[i])
        check(r['J'].l>0,'J floor')
        for k in ('D','Q2'):
            charge(k,up(r[k].mag()*Q,w))
        for k in ('A','C'):
            charge(k,up(r[k].mag()*Q,W))
        for k in ('Dy','Qy','foot','init','init_y'):
            charge(k,r[k].mag())
        charge('embed',up((isqrt(2*Q*Q)+1)*Q**3,r['J'].l**2*W))
        charge('trial_slope',r['residual'].mag()+
               up((r['V'].mag()+r['prefix'].mag()+r['total'].mag())*high('3.907e-22')
                  +r['U'].mag()*high('2.788e-21')+r['Vy'].mag()*high('6.564e-21')
                  +r['Uy'].mag()*high('9.981e-20')))
        cost=r['amp'].mag()*m+2*r['f'].mag()*z+(r['fy']-r['C']).mag()*prefix+r['C'].mag()*suffix
        charge('row',up(cost,W))
        prefix-=piece
    check(prefix==0,'prefix index')
    print({k:v/Q for k,v in maxima.items()},flush=True)
    ceilings=dict(A='132',C='77',D='3.0824',Q2='.192',Dy='29.4',Qy='6',foot='.817',
                  embed='105',init='2e-39',init_y='1e-34',row='1410',trial_slope='2.35e-13')
    for k,c in ceilings.items():
        check(maxima[k]<Q*F(c),k)
    dump(work/'profiles.json',dict(units=Q,cells=n,upper=maxima,ceilings=ceilings,inputs=pins,
                                   base_terminal=digest(work/'flow/base.end')))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--grid',type=int,default=65536)
    args=parser.parse_args()
    bound(args.out,args.grid)
