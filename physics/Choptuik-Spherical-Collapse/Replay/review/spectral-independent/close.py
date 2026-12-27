"""Continuum inequalities at the true cut. Run after the numerical proofs."""
from pathlib import Path
import json
import sys
from flint import arb as R, ctx
from temporal import HERE,TMP,digest
from strip import require,phase,up
from finite import down,matrix

TRIAL=HERE.parent/'trial-independent'
M='100.15346556405219474910905'
LAMBDA=('0.045','0.715')

def read(path):
    return json.loads(path.read_text())

def vector(v,n):
    require(len(v)==n,'length')
    result=list(map(R,v))
    require(all(t.is_finite() and t>0 for t in result),'positive costs')
    return result

def pairwise(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def norm(*x):
    return sum(t*t for t in x).sqrt()

def prices(rows,eps):
    require(len(rows)==3,'three observation bands')
    return [pairwise(eps,a) for a in zip(*(vector(s,2) for s in rows),strict=True)]

def interval(v,digits=24):
    return [down(v,digits),up(v,digits)]

def inner(data,nu,q,eps,Z,N):
    require(data['inside']==78 and data['outside']==3 and
            len(data['steps'])==81 and data['steps'].count('z')==78 and
            data['steps'].count('r')==3 and R(data['schur_gap_floor'])>0 and
            R(data['det_square_floor'])>0,'strict polynomial count')
    a=R(LAMBDA[0])+nu/2-Z
    z=R('0.9')
    require(a>0 and q<z,'high damping and endpoint')
    b,d=prices(data['gains'],eps)
    cost=(b**2+(Z*b**2+nu*d**2)/(2*a)).sqrt()
    require(cost<1,'circle not separated by this test')
    # Unit bulk force -> paths -> initial value. Retain the actual endpoint excess.
    g0,g1=prices(data['gains'],[R(1)]*3)
    path=(1/a+g0*(1+Z/a)+g1*(nu/(2*a)).sqrt())/(1-cost)
    initial=(2*(N*path**2+path)/((z/q)**2-1)).sqrt()
    h=R('0.002')
    lift=(h*N).exp()/(z*h.sqrt())
    resolvent=initial*lift+1/z
    require(resolvent<R('2e9'),'forced resolvent')
    return dict(inside=78,exterior_rank=3,bulk=up(b),trace=up(d),
                damping_floor=down(a),feedback=up(cost),gain_sums=[up(g0),up(g1)],
                forced_path=up(path),forced_initial=up(initial),
                resolvent=up(resolvent),inner_power_prefactor=up(z*resolvent))

def forward(data,nu,q,eps,Z):
    L=2*R.pi()
    a=R(LAMBDA[1])+nu/2-Z
    require(a>0,'forward damping')
    def free(b,d):
        return norm(b*Z/(2*a).sqrt(),d*nu.sqrt())
    def paid(b,d):
        p=b*Z/(2*a)
        return norm(b,p+norm(p,d*(nu/(2*a)).sqrt()))
    b,d=prices(data['causal'],eps)
    cost=paid(b,d)
    require(cost<1,'forward feedback')
    obs=pairwise(vector(data['observation'],3),eps)
    gain=vector(data['initial'],2)
    controls=[vector(row,2) for row in data['controls']]
    errors=[]
    columns=[]
    for p,h in [(1,0),(0,1)]:
        g=(p*obs+h*free(b,d))/(1-cost)
        errors.append(up(g))
        end=h*(-a*L).exp()+g/(2*a).sqrt()
        full,orth=[p*base+h*free(*pair)+g*paid(*pair) for base,pair in
                   zip(gain,controls,strict=True)]
        total=norm(full,end)
        tilt=R('4e-6')*total
        columns.append([q*total,q*(orth+tilt),q*(end+tilt)])
    rows=list(zip(*columns,strict=True))
    return dict(bulk=up(b),trace=up(d),feedback=up(cost),errors=errors,
                columns=matrix(rows),operator_norm=up(norm(*rows[0])))

def dominant(rows,delta,T):
    # Componentwise positive resolvent majorant on |z|>=100.
    (s,t),(a,b),(c,d)=[vector(v,2) for v in rows]
    r=R('48.15')
    w1,w2=r-d+b,r-a+c
    require(w1>0 and w2>0 and a*w1+b*w2<r*w1 and c*w1+d*w2<r*w2,'powers')
    amp=norm(w1,w2)/w1.min(w2)
    require(amp<42 and norm(s,t)<2103,'endpoint budget')
    det=(100-a)*(100-d)-b*c
    require(det>0 and a<100 and d<100,'positive inverse')
    K=norm(100-d,b,c,100-a)/det
    J=norm((100-d)*s+t*c,b*s+(100-a)*t)/det
    e=R('1e-18')
    U=(1+e)/(1-e)
    muerr=(1+J*U)*delta/(1-e)
    dv=K*U*delta
    require(2*e.sqrt()/(1-e)+dv/(1-e)<R('4e-6'),'tilt')
    mu=R(M)+R(0,muerr.upper())
    require(100<mu and mu<101,'fixed point interval')
    unorm=U+dv/(1-e)
    left=(1+J*unorm)/(1-e)
    overlap=left*dv
    proj=(1+e+dv)*left
    rem=(1+proj)*amp*unorm
    require(K<R('.04217') and J<R('87.53') and muerr<R('5.50e-14') and
            dv<R('2.62e-17') and left<R('88.54') and overlap<R('2.32e-15') and
            rem<3800 and rem+proj<3900,'dominant-line budget')
    # A second weight gives a stronger rate, retaining the original prefactors.
    rate=R('41.25')
    require(55*a+b<55*rate and 55*c+d<rate,'improved power rate')
    fast=(1+proj)*R(55**2+1).sqrt()*unorm
    require(fast<3800 and fast+proj<3900,'improved power budgets')
    gamma=T/mu.log()
    require(R('0.37396071601257403408')<gamma<R('0.37396071601257412325'),'gamma')
    return dict(radius='48.15',amp=up(amp),K=up(K),J=up(J),trial=M,
                residual=up(delta,32),mu_error=up(muerr,28),tangent=up(dv,30),
                mu=interval(mu),gamma=interval(gamma),left=up(left),
                overlap_error=up(overlap,28),remainder=up(rem),full=up(rem+proj),
                sharper_radius='41.25',sharper_remainder=up(fast),sharper_full=up(fast+proj))

def run(directory=HERE,trial=TRIAL):
    ctx.prec=352
    nu,T,phi=phase.run()
    ctx.prec=192
    rho=(-2*R.pi()*nu).exp()
    q0=T.exp()*rho**2
    require(R('2.87')<1/rho<R('2.88') and q0<R('0.9'),'free and gauge multipliers')
    docs=[directory/name for name in ('high.json','spatial.json','temporal.json','blocks.json','finite.json')]
    docs+=[trial/'certificate.json',trial/'normalization.json']
    high,space,time,blocks,finite,residual,unit=map(read,docs)
    require(space['raw']==high['rt']==phase.RAW_SHA256 and
            space['phase']=='true_turn' and space['degree']==256 and
            space['files']=={'spatial.npy':time['sha256']['spatial'],
                             'spatial_tail.npy':time['sha256']['tail']} and
            blocks['temporal_sha256']==time['sha256']['temporal'] and
            blocks['blocks_sha256']==finite['blocks_sha256'],'data chain')
    require(residual['result']=='PASS_GIVEN_RT' and residual['m']==M and
            residual['rt_radius']=='2^-277' and
            unit['anchor_sha256']==finite['anchor_sha256']==digest(TRIAL/'anchor.json') and
            R(unit['projection_error_up'])<R('1e-18') and
            R(unit['norm_up'])<1+R('1e-18'),'normalized trial')
    delta=R(residual['total_up'])
    require(0<delta<R('6.104e-16'),'residual')
    require([v['columns'] for v in time['bands']]==[[0,48],[49,64],[65,80]],'bands')
    eps=vector([v['epsilon'] for v in time['bands']],3)
    require(all(a<R(b) for a,b in zip(eps,['1.491869e-6','0.000188281','0.018734477'])),'band costs')
    Z,N=vector([high['NQ'],high['N_H_H']],2)
    require(Z<R('.12') and N<222 and
            N>R(high['N_L2_H'])*(R(3)/2).sqrt()>0,'full and high source bounds')
    q=[]
    for sec,lam in zip(('inner','forward'),LAMBDA):
        q.append(q0*(R(lam)*2*R.pi()).exp())
        require(finite[sec]['weight']==lam and q[-1]<R(finite[sec]['q']),'weight')
    circle=inner(finite['inner'],nu,q[0],eps,Z,N)
    path=forward(finite['forward'],nu,q[1],eps,Z)
    require(all(R(x)<R(y) for row,caps in zip(path['columns'],
             [('1967.33','740.90'),('43.82','179.64'),('.951','8.638')],strict=True)
             for x,y in zip(row,caps,strict=True)),'six forward caps')
    line=dominant(path['columns'],delta,T)
    answer=dict(result='PASS_GIVEN_RT_AND_CONTINUUM_IDENTITIES',
                cut='true rising turn',nu=interval(nu),T=interval(T),phi=interval(phi),
                q0=interval(q0),gauge=interval(1/rho),eps=[up(a) for a in eps],
                NQ=up(Z),N_H_H=up(N),circle=circle,forward=path,dominant=line,
                evidence={('trial/' if i>=5 else '')+p.name:digest(p) for i,p in enumerate(docs)})
    (directory/'certificate.json').write_text(json.dumps(answer,indent=2)+'\n')
    print(json.dumps(answer,indent=2))
    return answer

if __name__=='__main__':
    run()
