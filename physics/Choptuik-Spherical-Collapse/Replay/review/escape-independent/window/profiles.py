"""True-turn weighted norms, derivative residual and terminal signed functional."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import sys
from flint import arb as R, ctx

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent/'boundary'))
import face
from face import lower, upper, bounds, check, phase
import chart as ch
WEIGHT=HERE.parent/'weight.json'
D=ROOT/'plan/centre_cone/results'
PRIOR=ROOT/'review/trial-independent'
HASH={
 'weight':'56c8743b059f3082dbc2fd3428a45afa3e524bbdd68b40e697f6fc0ebd09ad3f',
 'quadratic':'6f19ecfc6da39cc0b96f043d0a56b014b98c33a2a184f883946116ab00033ed0',
 'base':'d4c3fc80d06f034dd9a482569efd451a52fa8a4e83b3f37e888f11b1ff546b57',
 'trial':'a40c5cda374f143203f1b7b4597151f2471a0867f12e2e8de35b52cb55730b16',
 'mode':ch.MODE_SHA256
}


def read(path,pin):
    payload=path.read_bytes()
    check(sha256(payload).hexdigest()==pin,'wrong input '+path.name)
    return json.loads(payload)


def poly(values):
    v=[R(z) for z in values['n_chebyshev']]
    den=values.get('denominator') or 2**values['bits']
    return [(2*x+y)/den for x,y in zip(v,ch.times_x(ch.diff(v)),strict=True)]


def knots():
    vals=read(WEIGHT,HASH['weight'])
    check(len(vals)==129 and all(type(x) is int and 10000<41*x and x<5300 for x in vals),
          'weight range')
    return vals


def limits(y,n):
    # Integer floor cells with coordinates scaled by 2^96.
    lo=max(0,int((y.lower()*n*2**96).floor().unique_fmpz()))
    hi=min(n*2**96,int((y.upper()*n*2**96).ceil().unique_fmpz()))
    check(lo<=hi,'coordinate outside domain')
    return lo,hi


def weight(y,vals):
    lo,hi=limits(y,128)
    def eval_int(x):
        j=min(127,x>>96)
        return (vals[j]<<96)+(x-(j<<96))*(vals[j+1]-vals[j])
    return R(min(eval_int(lo),eval_int(hi),*(v<<96 for v in vals[(lo>>96)+1:(hi>>96)+1])))/(10000<<96)


def angles(v,N):
    # Sample the midpoint polynomial then account for the sup uncertainty once.
    c,e=v.split()
    data=ch.samples(c,N)
    r=e+R.pi()**2*sum(j*j*abs(z) for j,z in enumerate(c))/(8*N*N)
    return data,R(0,r.upper())


def cell(row,i):
    d,e=row
    return d[i].union(d[i+1])+e


def norm_cost(v,N,kn):
    d,e=angles(ch.Band(v),N)
    worst=R(0)
    grid=ch.samples([R(1)/2,R(1)/2],N)
    for i in range(N):
        price=(d[i].union(d[i+1])+e).abs_upper()/weight(grid[i].union(grid[i+1]),kn)
        worst=max(worst,price.upper())
    return worst


def derivative_residual(info,direction,nu,T):
    """Direct sup derivative bound for the independently validated coherent variation."""
    Y,J,Jp,f,fx,fy,fyx,C,Cx=info
    witness=read(PRIOR/'certificate.json',HASH['trial'])
    header=read(PRIOR/'chart.json',witness['sha256']['chart.json'])
    hashes={}
    terminal=ch.read_slab(ch.SLABS,128,hashes)
    check(all(header['input_sha256'][k]==v for k,v in hashes.items()),'trial terminal inputs')
    rho=(-2*R.pi()*nu).exp()
    Yc,Jc,Jpc=ch.compress(rho,Y,J,Jp)
    a=1-Yc.val(1)
    coord=-500*a.log()-257
    check(-1<coord<1,'terminal time')
    E=(-T).exp()/a
    x=(Yc-Yc.val(1))*(1/a)
    xp=Jc*(-rho/a)
    v=ch.extract(terminal,0,coord,True)
    u=ch.extract(terminal,1,coord,True)
    iv=ch.primitive(v)
    V,U,I,Vp,Up=ch.compose(x,v,u,iv,ch.diff(v),ch.diff(u))
    i1=sum(iv)
    W,Wy=ch.compose(Y,direction,ch.diff(direction))
    # Physical (unconjugated) slope in optical labels. The result is
    # differentiated first in x then divided by the positive lower J.
    h=T.exp()*rho
    L_inv=h*Jc*J.inv()
    L_invp=(h*rho*Jpc-L_inv*Jp)*J.inv()
    alpha=E*L_inv*L_inv
    beta=2*f*L_inv
    p=2*E*L_invp*L_inv
    q=2*(fx*L_inv+f*L_invp)
    expr=(p*U+alpha*Up*xp+q*V+beta*Vp*xp+
          (fyx*I+fy*V*xp-Cx*i1)*(1/E))
    residual=expr-R(ch.TARGET)*Wy*J
    errs={k:R(v['sup_error_up']) for k,v in witness['terms'].items()}
    bound=(residual.norm()+p.norm()*errs['U']+alpha.norm()*xp.norm()*errs['U_eta']+
           q.norm()*errs['V']+beta.norm()*xp.norm()*errs['V_eta']+
           (fyx.norm()+fy.norm()*xp.norm()+Cx.norm())*errs['V']/E)/J.lower()
    check(bound<R('1e-8'),'derivative residual '+str(bound))
    return bound,Yc,Jc,a,E


def functions(raw,nu,T,phi):
    kn=knots()
    info=ch.chart(ch.pullback(raw,nu,phi),nu)
    Y,J,Jp,f,fx,fy,fyx,C,Cx=info
    base=read(D/'bondi_stage4_ray_initial.json',HASH['base'])
    P=[R(z)/2**base['bits'] for z in base['rt_w']]
    W=poly(read(ch.MODE,HASH['mode']))
    quadratic=poly(read(D/'bondi_stage4_quadratic_profile.json',HASH['quadratic']))
    value,deriv=ch.compose(Y,P,ch.diff(P))
    residual,Yc,Jc,a,E=derivative_residual(info,W,nu,T)
    return dict(kn=kn,Y=Y,J=J,C=C,fy=fy,f=f,A=C-f-Y*fy,rho=(-2*R.pi()*nu).exp(),
                W=W,Q=quadratic,base=(value-f).norm(),base_y=(deriv-fy).norm(),
                residual=residual,Yc=Yc,Jc=Jc,a=a,E=E)


def gauge(info,N):
    v=info
    kn=v['kn']
    prices=[R(0)]*5
    Y,J,C,A,Jc=(angles(v[key],N) for key in ('Y','J','C','A','Jc'))
    for i in range(N):
        y=cell(Y,i)
        price=weight(y,kn)
        j=cell(J,i)
        check(j>0,'positive Jacobian')
        vals=(cell(C,i).abs_upper()/price,cell(A,i).abs_upper()/price,
              R(2).sqrt()/(price*j*j),v['rho']*cell(Jc,i)/j,j)
        prices=[max(old,z.upper()) for z,old in zip(vals,prices,strict=True)]
    return dict(C=prices[0],A=prices[1],embedding=prices[2],foot=prices[3],J=prices[4],
                J_min_inverse=1/v['J'].lower(),
                W=norm_cost(v['W'],N,kn),Q=norm_cost(v['Q'],N,kn),
                Qy=ch.norm1(ch.diff(v['Q'])),Wy=ch.norm1(ch.diff(v['W'])),
                base=v['base'],base_y=v['base_y'],residual=v['residual'])


def signed(v,N,inputs):
    # Integrate the two sides of the physical homogeneous row separately.
    check(len(inputs)==2 and all(len(row)==1024 for row in inputs),'terminal shape')
    g=[[R(x).upper() for x in row] for row in inputs]
    check(all(x.is_finite() and x>=0 for a in g for x in a),'gain sign')
    z,m=g
    A=(v['Yc']-v['Yc'].val(1))*(1/v['a'])
    F=v['fy']-v['C']
    # exp(T)=1/(aE), hence L_inv=rho Jc/(a E J).
    L_inv=v['Jc']*v['J'].inv()*(v['rho']/(v['E']*v['a']))
    E_L2=v['E']*L_inv*L_inv
    Y,lab,f,c,r,h=[angles(b,N) for b in (v['Y'],A,v['f'],v['C'],F,E_L2)]
    charges=[]
    for i in range(N):
        lo,hi=limits(cell(lab,i),1024)
        # Closed incidences at mesh vertices.
        low=max(0,(lo-1)>>96)
        stop=min(1024,(hi>>96)+1)
        z0=max(z[low:stop])
        m0=max(m[low:stop])
        length=(Y[0][i+1]-Y[0][i]+2*Y[1]).upper()
        check(length>0,'physical order')
        charges.append((z0,m0,(length*z0).upper()))
    total=sum(rate for _,_,rate in charges)
    left=best=R(0)
    savings=R('1e-14')
    for i,(z0,m0,rate) in enumerate(charges):
        right=total-left
        left+=rate
        w=weight(cell(Y,i)+R(0,savings),v['kn'])
        gain=(cell(h,i).abs_upper()*m0+2*cell(f,i).abs_upper()*z0+
              cell(r,i).abs_upper()*left+cell(c,i).abs_upper()*right)
        best=max(best,(gain/w).upper())
    return best


def run(N=65536,flow=None):
    with ctx.workprec(384):
        raw=phase.read()
        nu,T,phi=phase.run(raw)
        info=functions(raw,nu,T,phi)
        with ctx.workprec(160):
            result=gauge(info,N)
            record={}
            if flow is not None:
                data=flow.read_bytes()
                result['terminal']=signed(info,N,json.loads(data)['input'])
                record['flow']=sha256(data).hexdigest()
        return dict(**record,status='PROFILE_BOUNDS',hashes=HASH,grid=N,time=bounds(-info['a'].log(),53),
                    bounds={k:upper(v,58) for k,v in result.items()})


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--flow',type=Path,default=HERE.parent/'flow'/'base.json')
    opts=parser.parse_args()
    record=run(flow=opts.flow)
    raw=json.dumps(record,indent=2)+'\n'
    out=HERE/'profiles.json'
    if opts.write:
        out.write_text(raw)
    else:
        check(out.read_text()==raw,'profiles changed')
    print(raw,end='')
