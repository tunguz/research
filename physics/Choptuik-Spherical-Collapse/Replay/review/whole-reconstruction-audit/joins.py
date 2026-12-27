"""Independent cross-package checks on exact reported endpoints. No solver imports."""
from fractions import Fraction as F
from hashlib import file_digest
import argparse,json,lzma
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
R=ROOT/'review'
M=F('100.15346556405219474910905')
DM=F('5.5e-14')
DE=F('1.12e-15')
E=F('.0000151')
RT='db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
INPUT=ROOT/'output/verification/inputs/rt'
RULES=[[0,470,0,202],[470,490,124,178],[490,500,150,169],[500,510,165,162],[510,520,180,155]]


def need(ok,why):
    if not ok:
        raise ValueError(why)


def digest(path,compressed=False):
    with (lzma.open(path,'rb') if compressed else path.open('rb')) as f:
        if compressed:
            from hashlib import sha256
            return sha256(f.read()).hexdigest()
        return file_digest(f,'sha256').hexdigest()


def read(name):
    return json.loads((R/(name+'.json')).read_bytes())


def files(top,data):
    for k,v in data.items():
        need(digest(top/k)==v,'evidence '+k)


def background():
    inv=read('rt-reconstruction/join/certificate')
    c=read('rt-reconstruction/certificate')
    res=read('rt-independent/residual/certificate')
    geom=read('rt-independent/geometry/certificate')
    need(digest(INPUT/'RefAplusB.dat.xz',True)==res['hashes']['RefAplusB.dat']==RT==
         c['raw_refined_for_gap']==geom['reference_sha256'],'RT reference')
    need(digest(INPUT/'RefA.dat')==c['raw_coarse']==res['hashes']['RefA.dat'],'RT coarse')
    need(c['status']=='PASS_RECONSTRUCTED_STAGE1_OPERATORS' and
         res['result']=='PASS_EXACT_RT_POLYNOMIAL_BOUNDS' and
         geom['status']=='PASS_GIVEN_SELECTED_BALL_AND_SHARP_INJECTIVITY' and
         geom['radius_exp']==277,'H1 premises')
    need(c['conditional']==inv['conditional'],'inverse join')
    for key,n in [('primary',34887),('sharp',2925)]:
        u=inv['inverse'][key]
        need(u['low_columns']==n and max(F(u['low_max']),F(u['high_max']))<1,key)
    h=inv['conditional']
    z=h['hypotheses']
    rows=list(map(F,res['rows']))
    need(len(rows)==4 and all(0<x<F(y) for x,y in zip(rows,z['row_residuals'],strict=True))
         and F(res['norms']['residual'])<F(z['total_residual']),'row and total residuals')
    a=h['ball']
    need(F(h['sharp_on_joint_ball']['reduced_weight'])<1 and F(a['lipschitz'])<F('.000656')
         and F(a['row_residuals']['self_map'])<1 and
         F(a['row_residuals']['fraction_of_radius'])*512<1,'RT correction')
    return dict(reference=RT,rows=len(rows),joint_error='2^-286',used='2^-277')


def ball(s):
    # Displayed Arb bands give a compatibility check only.
    x,y=map(F,s.strip('[]').split(' +/- '))
    return x-y,x+y


def overlap(a,b,msg):
    need(max(a[0],b[0])<=min(a[1],b[1]),msg)


def scales():
    a=read('return-reconstruction/axis/certificate')
    b=read('turn-reconstruction/boundary/certificate')
    u=read('rt-independent/geometry/certificate')
    s=read('spectral-reconstruction/rays/certificate')
    t=read('trial-reconstruction/rays/certificate')
    need(s['table']==t['reference']==a['inputs']['rt']==b['inputs']['rt']==RT,'ray base')
    need(a['rt_parameter_units']==1<<400 and a['units']==b['scalar_denominator']==1<<176
         and t['export']==320,'ray units')
    p={}
    for name in ['T','phi','nu','rho']:
        x,y=p[name]=[F(z,1<<400) for z in a['rt_parameters'][name]]
        c,d=t['scalars'][name]
        need(F(c-d,1<<320)<=x<=y<=F(c+d,1<<320),'2A ray '+name)
        if name!='phi':
            overlap(p[name],list(map(F,u[name])),'geometry '+name)
        if name!='rho':
            lo,hi=ball(s[dict(T='period',phi='phase',nu='nu')[name]])
            need(lo<=x<=y<=hi,'2B ray '+name)
    j=b['taper']['jets']
    for k,l in [('J0','J0'),('J1','J1'),('ca','alpha'),('cb','beta'),('a0','axis_a'),
                ('a1','axis_ay'),('f1','axis_fy'),('f2','axis_fyy')]:
        overlap(a['section'][k],j[l],'section '+k)
    need(a['section']['det'][0]>F('12027.68')*a['units'] and
         a['collar']['reserved_lower']>F('1.43')*a['units'],'gauge and collar')
    return p


def log_interval(x):
    # Log x = 2 atanh((x-1)/(x+1)). Integer scaling uses 7 copies of log 2.
    def logsmall(y):
        z=(y-1)/(y+1)
        need(0<=z<=F(1,3),'log range')
        low=sum(2*z**i/i for i in range(1,112,2))
        return low, low+2*z**113/(113*(1-z*z))
    a,b=logsmall(F(2))
    c,d=logsmall(128/x)
    return 7*a-d,7*b-c


def decimal(x,up=False):
    k=10**28
    v=-((-x*k)//1) if up else (x*k)//1
    return str(v)+'e-28'


def spectrum(p):
    closure=read('gain-reconstruction/closure/certificate')
    g=closure['signed']
    t=read('trial-reconstruction/certificate')
    graph=read('return-reconstruction/graph')
    count=read('gain-reconstruction/count/certificate')
    line=g['growing']
    need(t['result']=='PASS_CHART_GIVEN_RT' and F(t['trial_m'])==M and
         F(t['conditional_on_transport']['ordinary_upper'])==F(graph['residual'])<
         F(closure['trial'])==F('6.104e-16'),'trial residual')
    need(closure['status']==count['status']=='PASS_CONDITIONAL' and
         (count['winding']['inside'],count['winding']['outside'])==(78,3)
         and 0<F(g['contour']['feedback'])<1 and 0<F(g['forward']['feedback'])<1,'count')
    need(F(g['forward']['operator'])<2010 and
         F('.9')*F(g['contour']['resolvent'])<136000000 and
         1+F(line['projector'])<3800 and F(line['rate'])<F('41.25'),'powers including j=0')
    need(0<F(line['vector'])<F('1.85e-17') and F(line['left'])<F('60.40') and
         F(line['left'])*F(line['vector'])==F(graph['eta_error'])<DE,'gauge projection')
    lo,hi=map(F,[line['mu_lower'],line['mu_upper']])
    need(M-DM<F('100.153465564052157888522280')<=lo<=hi<=
         F('100.153465564052231609695820')<M+DM,'mu')
    T0,T1=p['T']
    l=T0/log_interval(hi)[1]
    h=T1/log_interval(lo)[0]
    need(F(43,115)<F('.373960716012574048787209')<l<=h<
         F('.373960716012574108540519')<F('.374'),'gamma')
    need(F('2.87')<1/p['rho'][1]<=1/p['rho'][0]<F('2.88'),'gauge eigenvalue')
    return dict(mu=[line['mu_lower'],line['mu_upper']],gamma=[decimal(l),decimal(h,True)],
                eta_error=graph['eta_error'],rank=3,phase_and_jets='compatible')


def window():
    trial=read('trial-reconstruction/chart')
    transport=read('turn-reconstruction/certificate')['trial_transport']
    need(transport==read('return-reconstruction/graph')['bridge'] and
         transport['strict_slack_min']>0 and transport['slabs']==129,'common trial transport')
    def total(key,method):
        charge=sum(F(v)*trial['gains'][method if k=='V' else k]
                   for k,v in transport[key].items())
        return (trial['nominal'][1]+charge)/(1<<320)
    target=F('6.1031240077168128e-16')
    ordinary=total('unscaled','V')
    combined=total('limits','V_combined')
    need(combined<ordinary<target<total('limits','V')<F('6.104e-16'),'trial precision')
    profile=read('turn-reconstruction/profiles')
    boundary=read('turn-reconstruction/boundary/certificate')
    flow=read('turn-reconstruction/flow')
    win=read('turn-reconstruction/window/certificate')
    need(profile['units']==1<<172 and boundary['mesh']['denominator']==1<<34 and
         win['scale']==1<<44 and (flow['cells'],flow['slabs'],flow['splits'])==
         (1024,129,16),'grid conventions')
    for name,cap in dict(A='132',C='77',D='3.0824',Dy='29.4',Q2='.192',Qy='6',
                         embed='105',foot='.817',init='2e-39',init_y='1e-34',
                         row='1350.309',trial_slope='2.304e-13').items():
        need(0<=profile['upper'][name]<F(cap)*profile['units'],'profile '+name)
    mesh=dict(zip(boundary['mesh']['order'],boundary['mesh']['upper'],strict=True))
    for key,cap in dict(n='3.84',f=13,fy=445,fyy=18000,fyyy=1210000,radius=134,
                        G='1.65',by='1.6',S='5.19',time=168).items():
        need(0<=mesh[key]<F(cap)*(1<<34),'physical cap '+key)
    jets=boundary['taper']['jets']
    den=boundary['scalar_denominator']
    for key,cap in dict(alpha='.028',beta='.014',difference='.015').items():
        need(max(map(abs,jets[key]))<F(cap)*den,'section '+key)
    need(F('.513137')*den<jets['tau'][0]<=jets['tau'][1]<F('.513141')*den,'base crossing')
    a,h,g=map(F,flow['base']['peaks'])
    need(0<h<F('34.75')<38 and 0<g<198 and
         a+41*F('2e-39')*h+F('1e-9')<F(flow['base']['guard_min']),'base tube')
    need(0<F(flow['small']['peaks'][0])<F('5e-8'),'scaled error')
    for key in ['zero','first','small','base','pred','plus','minus']:
        need(0<=F(flow[key]['used_max'])<F(flow[key]['guard_min']),'strip guard '+key)
    for key,cap in dict(A_L=2,A_M=3,H_L=20,H_M=20,M_mixed=100,M_tau=24,M_tautau=250,
                        Z_mixed=100,Z_tau=5,Z_tautau=60,nominal='4.151',lambda_abs='.796').items():
        need(0<=F(win['raw'][key],1<<44)<F(cap),'window '+key)
    for key,cap in dict(L_min='.21',E_min='.29',speed_min='3.30').items():
        need(F(win['raw'][key],1<<44)>F(cap),'lower '+key)
    for key,cap in dict(V_slope=30,homogeneous_row=1412,unweighted_row=700,
                        with_displaced_weight=1500,source_Hessian=10**16,transient_tau=10**18,
                        physical_transient=10**5,z0_slope=10**7,slope_induction=400600000000000).items():
        need(0<=F(win['scalar'][key]['bound'])<cap,'scalar '+key)
    return dict(trial_ordinary_slack=str(target-ordinary),trial_combined_slack=str(target-combined),
                guards='seven positive margins',common_slabs=129)


def induction():
    # Plain rational comparison, one common seed for all j >= 23, no rounded recursion.
    m,d,c,q=map(F,['100.15','.15','.04','.0288'])
    win=read('turn-reconstruction/window/certificate')
    a=F(win['raw']['nominal'],win['scale'])+41*700*F('5e-8')
    need(0<a<F('4.153') and m<M-DM and q*m>F('2.88'),'quadratic recurrence')
    seed=F('.192')*d**23+2*10**9/(1-d)+10**26*d**23/(d-c)+4*q**23*(M+DM)**21/(22*E)
    need(seed<F('4.83e10'),'uniform relative index')
    out={}
    for name,n,x in [('positive',22,F('3.11e-90')),('negative',24,F('3.39e-90'))]:
        U=n*E
        frac=(1+DE)*x*(M+DM)**43/U
        need(0<frac<1 and U/m**20<F('4e-44'),'window '+name)
        for i in range(17):
            r=U/m**(20-i)
            k=F(1412)/(m*m)
            e=k**i*seed+a*(1-k**i)/(m*m-1412)
            err=r*(F('3.0824')+105*F('1.85e-17')+r*(F('.192')+e))
            need(err<r*F('3.083') and 38*err<F('1e-9'),'tube '+name)
            if i<16:
                need(r<F('3.63e-14') and (38*e+F('5e-8'))*r<F('4e-13'),'step '+name)
        need(e<F('.001632')<F('.015') and err<F('1.12e-11'),'entry '+name)
        out[name]=dict(t43_fraction=decimal(frac,True),E_upper=decimal(e,True))
    return out


def launches():
    turn=read('turn-reconstruction/certificate')
    h=read('turn-reconstruction/handoff')
    m=read('turn-reconstruction/moving')
    z=read('turn-reconstruction/templates/certificate')
    neg=read('negative-independent/certificate')
    pos=read('positive-reconstruction/paths')
    weight='review/escape-independent/weight.json'
    need(digest(ROOT/weight)==turn['definitions_sha256'][weight]==
         neg['input']['definitions'][weight],'weight definition')
    w=json.loads((ROOT/weight).read_bytes())
    need(len(w)==129 and all(type(x) is int and 10000<41*x<41*5300 for x in w)
         and 128*max(abs(x-y) for x,y in zip(w,w[1:]))<680000,'weight range')
    scale=m['units']
    need(scale==1<<172,'response grid')
    def gains(name):
        row=m['rows'][name]
        vals=[F(x,scale) for x in row['columns']+[row['clock']]]
        need(min(vals)>0,'positive gains')
        drift=(F('1e-9')+F('1.43e-20'))/F(row['floor_speed'],scale)
        need(0<drift<=F(row['time_movement'],scale)<F('3.03e-10') and
             F('3e-9')+drift*F(row['X_tau'],scale)<F('1e-5'),'clock movement')
        return vals
    def charge(key,x):
        wave,clock=0,0
        for name in ('wave','clock'):
            v=list(map(F,z[key][name]))
            need(min(v)>=0,'nonnegative charges')
            a=sum(c*x**i for i,c in enumerate(v))
            if name=='wave':
                wave=a
            else:
                clock=a
        return wave+gains(key)[-1]*clock
    forced,initial,_=gains('predecessor')
    B=41*F('2e-39')
    out={}
    for sign,count,small,cap in [('positive',47,F(7,32),22),('negative',14,F(15,64),24)]:
        const,linear,hom,_=gains(sign)
        data=h[sign]['groups']
        cover=sorted([list(map(F,item['x'])) for item in data])
        need(len(data)==count and cover[0][0]==small<cap/(M+DM) and cover[-1][1]==cap
             and all(a<b for a,b in cover) and all(a[1]==b[0] for a,b in zip(cover,cover[1:])),
             'first crossing and closed cover '+sign)
        maximum=0
        for j,row in enumerate(data):
            lo,x=map(F,row['x'])
            v=x*E
            # Positive expressions. Use exact polynomial evaluation and no rounded iterates.
            r=v/(M-DM)**4
            y=B+105*F('1.85e-17')*r+F('.015')*r*r
            for i in range(4):
                need(r<F('3.63e-6') and y+B<F('1e-11'),'predecessor tube')
                y=initial*(y+B)+forced*(r*r+F('2e-25'))+charge('predecessor',r)
                need(y<=F(row['steps'][i]['h_out']),'predecessor rounding')
                r*=M
            delta=v*max((M/(M-DM))**4-1,1-(M/(M+DM))**4)
            y+=B+delta*(F('3.0824')+F('.192')*(v+r))
            need(0<y<=F(row['h'])<F('1e-11'),'cut input')
            cost=const+linear*x/24+hom*y+charge(sign,F(1))+41*F('1e-14')
            if sign=='positive':
                i=int(lo//8)
                need(x<=8*(i+1) and 0<=i<3,'refit interval')
                cost+=F(z['refits'][i])
                available=F('1e-12')*(1+2*x+6*x*x)
                used=[F(value['launch']) for k,value in pos.items()
                      if k=='p'+str(j) or k.startswith('g'+str(j)+'b')]
                need(len(used)>1 and set(used)=={available},'positive launch')
                limit=F('.62')
            else:
                available=F('6e-12')*(1+x+x*x)
                cut=neg['launches'][j]
                need(x==F(cut['right']) and F(cut['budget'])==available,'negative launch')
                limit=F('.508863')
            need(0<cost<=F(row['need'])<limit*available,'launch '+sign+str(j))
            maximum=max(maximum,cost/available)
        out[sign]=dict(groups=count,fraction_upper=decimal(maximum,True))
    return out


def outcomes():
    p=read('positive-reconstruction/certificate')
    c=read('positive-reconstruction/crossing')
    l=read('positive-reconstruction/periodic/certificate')
    u=read('positive-reconstruction/cylinder/certificate')
    b=read('turn-reconstruction/boundary/certificate')
    d=read('turn-reconstruction/induction')
    n=read('negative-independent/certificate')
    early=read('negative-independent/early')
    tol=['1.1e-6','8.5e-8','1.7e-7']
    need(tol==early['matched_additions_k_q_Q'] and d['edge'][0]['i']==4,'edge tolerances')
    unit=b['scalar_denominator']
    for j,k in enumerate(['k','q','Q']):
        need(max(F(row[k]) for row in d['edge'])<F(tol[j])<=
             F(b['edge']['pads'][2-j],unit),'matched '+k)
    need(b['edge']['contacts'][4:]==[[0]]*4 and n['joint_rules_per_1000']==RULES,'high strips')
    for rows,scale in ((n['physical_joint'],10**12),(b['edge']['contacts'][:4],unit)):
        for (_,_,q,Q),(num,floor,ceil) in zip(RULES[:len(rows)],rows,strict=True):
            need(num>0 and q*scale<=1000*floor and 1000*ceil<Q*scale,'strip')
    need(n['terminal_order']==['R_min','R_max','abs_Q','scaled_abs_derivative'] and
         set(n['paths'])=={f'g{i}b{j}' for i in range(14) for j in range(8)},'cuts')
    for x in n['paths'].values():
        lo,hi,Q,D=[F(a,10**12) for a in x]
        need(F('.01055762')<lo<=hi<F('.048639') and 0<=Q<F('.108708')
             and 0<=D<F('.79316'),'negative terminal')
    a=read('positive-reconstruction/paths')
    need(p['comparison']['terminal_sha256']==c['data'] and len(a)==335 and
         c['leaves']==992 and c['accepted_boxes']==4329504330,'positive terminal')
    for key,row in a.items():
        need(F(row['min_L'])>F(1,61) and F(row['max_U'])<969 and F(row['max_G'])<67
             and F(row['max_N'])<88 and F(row['max_ratio'])<1,'guard '+key)
        if key.startswith('g'):
            x,y=map(F,row['terminal'])
            need(0<=x<F('.000222')<F('.000277') and 0<=y<F('.000175')<F('.000262'),'terminal')
    need(c['restart_errors']==['1/2000','1/2500'] and F(c['upper']['j_high'][0])<0 and
         F(c['lower']['r_A_over_R_n'][0])>F('.00411136') and
         F(c['lower']['mass_coefficient'][0])>F('.03010450'),'correlated crossing')
    need(l['clock']['periods']==40 and F(l['clock']['narrow_upper'])<
         40*F(l['T_320'][0]-l['T_320'][1],1<<320),'exterior time')
    for key,x in u['inputs']['launch']['enhanced'].items():
        k=dict(Q='Q_abs',defect='incident_defect').get(key,key)
        need(0<=l['narrow']['launch'][k]<F(x)*l['denominator'],'incident '+k)
    price=F(p['exterior']['upper_prices']['enhanced']['coefficient'])
    need(p['exterior']['contact_ordinates']==3391488 and 0<price<345755,'upper coefficient')
    return dict(cuts=len(n['paths']),paths=len(a),leaves=c['leaves'],mass=['.03010450','345755'],
                upper_coefficient=decimal(price,True))



def payloads(w):
    """Independent accounting from the streams, without the old atlas or manifest."""
    from hashlib import sha256
    nodes={}
    def append(name,sha):
        need(name.endswith('.gz') and nodes.setdefault('tmp/'+name,sha)==sha,'node '+name)
    with (w/'positive/products/nodes.jsonl').open() as f:
        for line in f:
            name,sha,v,charges=json.loads(line)
            need(len(charges)==7 and min(charges)>=0 and F(v)>0,'positive charges')
            append(name,sha)
    need(len(nodes)==59647,'positive products')
    other=set()
    with (w/'negative/negative.ndjson').open() as f:
        for line in f:
            name,h,b,one,sha,charges=json.loads(line)
            need(name not in other and len(charges)==7 and all(x>=0 and d>0 for x,d in charges),
                 'negative charges')
            other.add(name)
            append(name,sha)
    need(len(other)==35106 and len(nodes)==94633,'shared positive/negative products')
    for key,sign in [('minus',-1),('plus',1)]:
        path=w/'turn/flow'/key/'raw.json'
        need(read('turn-reconstruction/flow')['raw'][key]==digest(path),'turn hashes')
        z=json.loads(path.read_bytes())
        if sign<0:
            for i,sha in enumerate(z['pred']):
                append(f'stage4-shape/lin/{i%5-2}/{i//5:03}.gz',sha)
            need(len(z['pred'])==645,'central')
        need(len(z['cut'])==1161,'cut slabs')
        for i,sha in enumerate(z['cut']):
            append(f'stage4-late/{sign*453000000*(i%9)}/0/{i//9:04}.gz',sha)
        need(len(nodes)==(94633 if sign<0 else 95665),'turn coverage')
    pins=json.loads((w/'turn/templates/pins.json').read_bytes())
    cuts={k:v for k,v in pins.items() if k.endswith('/cut.json')}
    need(len(cuts)==33,'cut count')
    files(ROOT,cuts)
    data=nodes|cuts
    root=sha256(''.join(f'{v}  {k}\n' for k,v in sorted(data.items())).encode()).hexdigest()
    need(root=='71621ad5f61ddcf171daa90db809ff39c53d819001615c4bd0d25a7bea048960','packet root')
    p=read('positive-reconstruction/certificate')['comparison']
    ordinary=p['nodal_charges']+7*(len(other)-645+1161)
    need(ordinary==673155 and p['nodal_charges']==p['charts']*9*7 and
         len(nodes)==95020+645,'occurrences versus distinct inputs')
    return dict(logical_sha256=root,polynomials=len(nodes),definitions=len(cuts),
                unique_charges=len(nodes)*7,total=len(data),ordinary_occurrence_charges=ordinary,
                shape_charges=645*7)



def same(a,b):
    pin=digest(b)
    need(digest(a)==pin,f'{a} differs from {b}')
    return pin


def bind(w,primitives):
    # These are identities of outputs in this tree, separate from source-level reasoning.
    matches={}
    for fresh,record in {
        'rt/results/join/certificate':'rt-reconstruction/join/certificate',
        'turn/trial/certificate':'trial-reconstruction/certificate',
        'arbcheck/certificate':'trial-reconstruction/arbcheck/certificate',
        'gain/from-table/receipt':'gain-reconstruction/upstream',
        'gain/receipt':'gain-reconstruction/receipt',
        'return/output/certificate':'return-reconstruction/certificate',
        'return/output/axis/certificate':'return-reconstruction/axis/certificate',
        'return/output/algebra/certificate':'return-reconstruction/algebra/certificate',
        'return/output/full/time/certificate':'return-reconstruction/time/certificate',
        'return/output/check/time/certificate':'return-reconstruction/time/check',
        'graph':'return-reconstruction/graph',
        'turn/certificate':'turn-reconstruction/certificate',
        'negative/certificate':'negative-independent/certificate',
        'positive/certificate':'positive-reconstruction/certificate',
        'positive/paths':'positive-reconstruction/paths',
        'positive/crossing/certificate':'positive-reconstruction/crossing',
        'positive/launch/certificate':'positive-reconstruction/periodic/certificate',
        'positive/end/certificate':'positive-reconstruction/cylinder/certificate',
    }.items():
        matches[record]=same(w/(fresh+'.json'),R/(record+'.json'))
    matches['interval-independent/receipt']=same(primitives/'receipt.json',
                                               R/'interval-independent/receipt.json')
    files(w/'rt/results',read('rt-reconstruction/certificate')['fresh_files'])
    for name,path in [('trial','turn/trial'),('turn','turn')]:
        c=read(name+'-reconstruction/certificate')
        files(w/path,c['evidence_sha256'])
        files(R/(name+'-reconstruction'),c['source_sha256'])
    files(ROOT,read('turn-reconstruction/certificate')['definitions_sha256'])
    g=read('gain-reconstruction/receipt')
    f=read('gain-reconstruction/upstream')
    for cert,folder,path in [(f,'spectral','gain/from-table'),(g,'gain','gain/results')]:
        need(cert['differences']==[],'changed gain or spectral records')
        files(w/path,cert['regenerated'])
        files(R/(folder+'-reconstruction'),cert['sources'])
        files(ROOT,cert['inputs'])
    files(w/'gain/from-table',g['upstream'])
    same(R/'trial-independent/anchor.json',R/'trial-reconstruction/anchor.json')
    p=read('positive-reconstruction/certificate')
    need(p['turn_sha256']==matches['turn-reconstruction/certificate'],'positive dependency')
    files(w/'positive',p['sha256'])
    files(ROOT,p['sources'])
    n=read('negative-independent/certificate')
    files(w/'negative',{k:v for k,v in n['rebuild_sha256'].items() if '.' in k})
    same(w/'regen/negative.ndjson',w/'negative/negative.ndjson')
    for file in ['groups.json','nodes.jsonl']:
        same(w/'regen/products'/file,w/'positive/products'/file)
    old=read('escape-independent/flow/receipt')['sha256']
    for file in ['coeff.json','stencil.ndjson']:
        need(digest(w/'oldcentral'/file)==old[file],'published stencil')
    return matches


def controls(w):
    import recheck
    records=json.loads((w/'final/checks.json').read_bytes())
    commands=recheck.commands(w)
    need(set(records)==set(commands) and len(records)==56,'check inventory')
    data={}
    for name,row in records.items():
        log=w/'final'/(name+'.log')
        need(row['command']==commands[name] and row['code']==0 and
             digest(log)==row['sha256'],'local check '+name)
        data[name]=row['command'].replace(str(w),'$work')
    signs=json.loads((w/'signs.json').read_bytes())
    faces=json.loads((w/'faces.json').read_bytes())
    need(signs['status']=='PASS_FINITE_SIGN_PROBES' and signs['total']==175469 and
         faces['leaves']==992 and faces['restarted_intervals']==3446208,'added controls')
    return dict(commands=data,signs=signs,restart=faces)


def source_scope():
    from hashlib import sha256
    scope={}
    packages=['trial','rt','return','gain','turn','positive','spectral']
    dirs=['review/'+k+'-reconstruction' for k in packages]
    dirs+=['review/'+k+'-independent' for k in
           ['rt','trial','spectral','retention','escape','negative','trapping','interval']]
    dirs+=['paper/'+k for k in ['four_stage_review','stage3_graph','stage4_transfer',
                               'stage4_mass','stage4_trapping','stage4_dispersion','global_cauchy']]
    dirs+=['review/chain-audit','review/whole-reconstruction-audit']
    for name in dirs:
        paths=sorted(p for p in (ROOT/name).rglob('*') if p.is_file() and
                     p.suffix in {'.py','.cpp','.hpp','.h','.c','.cc','.tex','.bib','.md'})
        need(paths,'no sources '+name)
        lines=[]
        for path in paths:
            if name.endswith('-reconstruction') and path.suffix not in ('.tex','.bib','.md'):
                need(not any(t in path.read_bytes() for t in
                             [b'fast_null',b'osc_incoming']),str(path))
            lines.append(f'{digest(path)}  {path.relative_to(ROOT)}\n')
        scope[name]=dict(files=len(paths),sha256=sha256(''.join(lines).encode()).hexdigest())
    return scope


def exact():
    return dict(background=background(),spectrum=spectrum(scales()),window=window(),induction=induction(),
                launches=launches(),outcomes=outcomes())


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path)
    parser.add_argument('--primitives',type=Path)
    parser.add_argument('--out',type=Path)
    opts=parser.parse_args()
    report=dict(status='SAVED_SCALAR_CHECKS_ONLY',joins=exact())
    if opts.work:
        need(opts.primitives is not None,'primitive output required')
        report.update(matches=bind(opts.work,opts.primitives),payloads=payloads(opts.work),
                      controls=controls(opts.work),sources=source_scope(),
                      status='PASS_CONDITIONAL_RECONSTRUCTION_AUDIT',
                      scope='Theorem 1.1 in paper/four_stage_review and the specified supplements',
                      limits=['Human mathematical implications and gauge identifications',
                              'Correctness of the numerical enclosures and machine arithmetic',
                              'Smooth Einstein-scalar Cauchy theorem and its application',
                              'File matches attest identity, not truth or provenance'])
    s=json.dumps(report,sort_keys=True,indent=2)+'\n'
    if opts.out:
        need(opts.work is not None,'work required for receipt')
        with opts.out.open('x') as f:
            f.write(s)
        print(report['status'],opts.out)
    else:
        print(s,end='')

