"""Check the inter-stage inequalities using integer and rational arithmetic only."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import lzma, json, struct

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
A,T,S,R,E=(HERE.parent/(k+'-independent') for k in ('rt','trial','spectral','retention','escape'))
def need(ok,what):
    if not ok:raise ValueError(what)

def get(d,n='certificate'):return json.loads((d/(n+'.json')).read_bytes())
def digest(path):return sha256(path.read_bytes()).hexdigest()

def bounds(v):
    l,h=map(Q,v)
    need(l<h,'reversed')
    return l,h

def subset(a,b,key):
    l,h=bounds(a)
    u,v=bounds(b)
    need(u<=l<h<=v,key)

def down(x,k=28):return str(Q(x)*10**k//1)+'e-'+str(k)
def up(x,k=28):return str(-(-Q(x)*10**k//1))+'e-'+str(k)
def ceil(x,k=46):return Q(-(-x*10**k//1),10**k)
def floor(x,k=46):return -ceil(-x,k)

def exp(x):
    # Nonnegative small arguments. A positive geometric tail from order 101.
    x=Q(x)
    need(0<=x<=12,'exp range')
    a=v=Q(1)
    for j in range(1,101):
        a*=x/j
        v+=a
    return floor(v),ceil(v+a*x/101/(1-x/102))

def unitlog(x):
    need(1<=x<=2,'reduced log')
    t=(x-1)/(x+1)
    v=2*sum(t**(2*j+1)/(2*j+1) for j in range(60))
    return floor(v),ceil(v+2*t**121/(121*(1-t*t)))

def log(x):
    q=Q(x)
    need(q>1,'positive log')
    n=0
    while q>2:
        q/=2
        n+=1
    return tuple(i+n*j for i,j in zip(unitlog(q),unitlog(Q(2)),strict=True))

def root():
    # The paired estimate is reduced a second time, here without a coordinate decoder.
    header=get(A)
    inv=get(A/'inverse')
    ext=get(A/'exterior')
    ans={}
    for tag,n,h,H in [('primary',34887,6,60),('sharp',2925,1,1)]:
        x=inv[tag]
        raw=lzma.decompress((A/'inverse'/(tag+'.xz')).read_bytes())
        need(sha256(raw).hexdigest()==x['hash'] and len(raw)==48*n,'RT stream')
        high=max(Q(v['bound']) for v in ext[tag]['families'])
        need(high==Q(ext[tag]['bound']) and 0<high<1,'RT high')
        unit=1<<40
        paired=1/(h*(1-high))
        peak=raw_norm=0
        samples=0
        for a,b,c,v,y,count in struct.iter_unpack('<6q',raw):
            defect=a+b+c
            need(min(a,b,c,count)>=0 and 0<=defect<unit and 0<y<=H*v and h*v-h<y,'column')
            paired=max(paired,Q(v,unit-defect))
            samples+=count
            peak=max(peak,defect)
            raw_norm=max(raw_norm,y)
        need(samples==x["products"] and Q(raw_norm,unit)==Q(x["candidate"]),"column totals")
        if tag=="sharp":need(raw_norm<14*unit,"sharp preconditioner")
        need(H*paired<=Q(header['inverse'][tag]['inverse']) and
             max(high,Q(peak,unit)) < Q('.924048' if tag=='primary' else '.794832'),'inverse')
        ans[tag]=up(H*paired,12)
    # Independent rounded constants, deliberately coarser than the RT checker.
    res=get(A/'residual')['norms']
    b,z,f=Q(43,2**40),Q(94,2**32),Q(15312135,2**320)
    need(all(0<Q(res[k])<=u for k,u in zip(['scalar_difference','field_difference','residual','coarse'],
        (b,z,f,16),strict=True)),'RT polynomial bounds')
    n=Q(722873400,2**32)
    q=Q(129,160)
    r=Q(1,2**277)
    need((11*n)**2>2*Q('1.307')**2,'transport')
    need(Q(3,2)*(1+q)/(n*(1-q))<84 and 4*q/(1-q*q)<10,'transport constants')
    need(Q(ans['primary'])<349,'operator choices')
    # 84 + 11*10 <= 194. The linear and quadratic coefficients are both enlarged.
    L=349
    lip=L*(194*(b+z)+194*r)
    image=L*11*f/r+lip
    relative=L*11*f/r/(1-lip)
    need(lip<Q('.0016') and image<Q('.009') and relative<Q(1,128),'joint ball')
    u=Q(128,129)
    theta=1-Q(1,2**36)
    coarse=1+14*u**(-102)*(1+11*(5*n+48))
    final=Q('.794832')+coarse*(1-theta)/(1-u)+14*theta**(-102)*(139*(b+r)+33*(z+r))
    need(final<Q('.795') and theta*Q(65,64)>1,'sharp at smaller width')
    need(header['endpoint_weights']==['65/64','5/4'] and header['strict_joint_error_upper']=='2^-284'
         and header['uniqueness_radius']=='2^-277','RT convention')
    return dict(inverse=ans,joint_ratio=up(relative),lipschitz=up(lip),image=up(image),sharp=up(final))

def spectral(a,t,s,r,phase,axis,edge):
    ref=a['reference']
    geom=a['geometry']
    chart=get(T,'chart')
    need(ref==axis['rt']==r['rt']==edge['rt']==chart['input_sha256']['RT'],'RT input')
    mode=digest(ROOT/'plan/centre_cone/results/bondi_stage4_refined_mode.json')
    need(mode==axis['mode']==r['mode']==edge['mode']==chart['input_sha256']['mode'],'trial identity')
    need(get(T,'normalization')['anchor_sha256']==digest(T/'anchor.json'),'anchor')
    for dst in (phase,s,axis,edge,r):
        for key in ('T','nu','rho','gauge'):
            if key in dst:subset(geom[key],dst[key],key)
    for dst in (s,axis,edge):subset(phase['phi'],dst['phi'],'turn')
    subset(axis['q0'],s['q0'],'free multiplier')
    subset(geom['gauge'],r['section']['gauge'],'projected gauge')
    need(axis['jets']==r['section']['jets'] and axis['windows']==r['background_windows'],'jets')
    lo,hi=bounds(geom['T'])
    ro,rh=bounds(geom['rho'])
    q0=(exp(lo)[0]*ro**2,exp(hi)[1]*rh**2)
    subset(q0,s['q0'],'q0 formula')
    need(0<ro<rh<1 and q0[1]<Q('.9')<1<1/rh<1/ro<3,'gauge separation')
    d=s['dominant']
    eps=Q(t['total_exact_upper_fraction'])
    need(t['rt_radius']=='2^-277' and chart['rt_error_exponent']==277 and
         Q(t['m'])==Q(chart['trial_m'])==Q(d['trial']) and
         0<eps<=Q(t['total_up'])<=Q(d['residual'])<Q('6.206e-16'),'trial budget')
    need(s['circle']['exterior_rank']==3 and s['circle']['inside']==78 and
         Q(s['circle']['feedback'])<1 and Q(d['radius'])>3,'count')
    ml,mh=bounds(d['mu'])
    need(100<ml<mh<Q('100.154') and Q(d['radius'])<ml,'growing multiplier')
    g1,g2=lo/log(mh)[1],hi/log(ml)[0]
    paper=['.37396071601257403408','.37396071601257412325']
    subset([g1,g2],paper,'paper gamma')
    subset(d['gamma'],paper,'spectral gamma')
    eta=max(Q(d['overlap_error']),Q(r['section']['eta_error']))
    need(0<eta<Q('1.12e-15') and 0<Q(d['tangent'])<Q('1.85e-17'),'orientation')
    return dict(gamma=[down(g1,24),up(g2,24)],trial=up(eps,36),eta_error=up(eta,36),
                q0=[down(q0[0],26),up(q0[1],26)],physical_rank=1)

def window(s,r,win,flow,transfer,launch):
    d=s['dominant']
    ml,mh=bounds(d['mu'])
    eta=Q('1.12e-15')
    a,b=1-eta,1+eta
    out={}
    for sign,p,U,k,base in [('positive','3.11e-90','.0003322',47,Q(7,32)),
                            ('negative','-3.39e-90','.0003624',14,Q(15,64))]:
        z=win[sign]
        need(Q(z['parameter'])==Q(p),'parameter')
        p=abs(Q(p))
        U=Q(U)
        slack=U-b*p*mh**43
        cut=Q('.0000151')
        x=U/(mh*cut)
        y=U/cut
        need(slack>0 and Q(z['step43'])<U<a*p*ml**44,'window endpoint')
        need(x>base and y==(22 if k==47 else 24),'phase interval')
        need(Q(z['seed'])<Q('.00734')<Q('.015'),'seed')
        z0=z['edges'][0]
        need(z0['through_n_minus']==4 and all(Q(z0[j])<Q(budget) for j,budget in
             zip(['Q','q','k'],['1.7e-7','8.5e-8','1.1e-6'],strict=True)),'matched edge')
        f=transfer['computed'][sign]
        ratio=max(Q(t)/Q(u)for t,u in zip(f,launch[sign],strict=True))
        need(len(f)==k and 0<ratio<Q('.734'),'restart')
        need(flow['late'][sign]['count']==(288 if k==47 else 112),'tiles')
        out[sign]=dict(endpoint_first_index=44,minimum_index=44,step43_margin=down(slack),left_slack=down(x-base),
                       right=str(y),reset_usage=up(ratio))
    return out

def global_bounds(s,r,edge,ext,flow,trap):
    y=ext['cylinder']['refined']
    T=Q(s['T'][1])
    g=Q(s['dominant']['gamma'][1])
    D,E,B=map(Q,[y[k] for k in ('D0','early','late')])
    cap=Q('.009279')
    # The producer rounds Y and its three ingredients separately. Enclose their
    # recombination by two exact squares without trusting a rounded square root.
    printed=Q(y['Y_max'])
    v=printed+Q('3e-24')
    t=printed+Q('2e-24')-D-B-E**2
    need(min(D,E,B,t)>0 and v<cap and t*t<4*E**2*D<(v-D-B-E**2)**2,'cylinder')
    need(Q(ext['flight']['time_upper'])<40*Q(s['T'][0]),'launch duration')
    need(Q(ext['launch']['Y_initial'])<Q('.00018') and Q(ext['launch']['defect'])<Q('.00031'),'launch')
    power=log((1+Q('2.32e-15'))/Q('.0003322'))[1]
    upper=1500*(1-1/exp(2*v)[1])*exp(4*T+g*power)[1]
    need(upper<542124<559000,'mass comparison')
    h=trap['hypotheses']
    need(Q(h['gamma_min'])<Q(s['dominant']['gamma'][0]) and Q(h['mu_max'])>Q(s['dominant']['mu'][1])
        and Q(h['eta_min'])<=1-Q('1.12e-15'),'mass floor inputs')
    need(Q(trap['radius_floor'])>Q('.00340118')>Q('.0028') and Q(trap['mass_floor'])>Q('.02510')>Q('.0219')
         and Q(trap['stop_J_upper'])<0,'positive floor')
    need(all(Q(x)<Q(h[k]) for x,k in zip(flow['late']['positive']['terminal'],
         ['log_L_error','M_error'],strict=True)),'restart tolerances')
    e=edge['initial']
    need(Q(e['max_parameter'])>=Q('4e-90') and Q(e['mass'])<Q('.1522') and Q(e['divided'])<Q('.0077')
         and Q(e['tail'])<Q('.035'),'initial')
    z=edge['face']
    L,H=bounds(z['padded']['k'])
    need(Q('.25')<L<H<Q('.51') and max(map(Q,z['mismatch'].values()))<Q('2e-14'),'padded gauge')
    c=ext['contact']
    need(z['thresholds']==c['strips'] and c['checked']==3391488 and
         max(Q(a['maximum'])for a in c['corners'])<Q('-.001'),'exterior')
    need(Q(flow['late']['negative']['weak_Q'])<Q('.109')<Q('.35') and
         Q('.35')**2<Q(8,65)<Q(1,8) and Q(129,16)>8,'dispersion barrier')
    duration=Q('3.02')*exp(Q('3.02')*Q(e['mass']))[1]/Q('.755')
    curvature=4*Q(r['background_windows']['interior'])**2
    need(duration<Q('6.34') and curvature>Q('7.88'),'critical')
    end=ext['end']['spacelike']
    need(end['V']==1024 and Q(end['d_floor'])>Q('.99') and Q(end['displacement'])<Q('.027')<Q(1,4)
         and Q(end['lip'])<Q('.171')<1 and Q(end['ADM_excess'])<Q('1e-6'),'spacelike')
    return dict(mass_upper=up(upper,12),mass_lower=trap['mass_floor'],cylinder_from_printed_parts=up(v),
        critical_duration=up(duration,12),critical_curvature=down(curvature,12))

def audit():
    a,t,s,r,e=map(get,[A,T,S,R,E])
    phase,axis,edge=get(T,'phase'),get(R,'axis'),get(E,'boundary/edge')
    flow=get(E,'flow/receipt')
    inv=root()
    line=spectral(a,t,s,r,phase,axis,edge)
    covers=window(s,r,get(E,'window/certificate'),flow,get(E,'reset/transfer'),get(E,'flow/launches'))
    futures=global_bounds(s,r,edge,get(E,'exterior/certificate'),flow,get(E,'trapping/certificate'))
    return dict(result='PASS_NUMERICAL_INTERFACES',scope='Reported bounds and interfaces only',
        rt=inv,growing=line,departures=covers,global_implications=futures,
        reports={p.name:digest(p/'certificate.json')for p in (A,T,S,R,E)})

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    dest=HERE/'joins.json'
    out=audit()
    if parser.parse_args().write:dest.write_text(json.dumps(out,indent=2)+'\n')
    need(get(HERE,'joins')==out,'audit changed')
    print(out['result'])
