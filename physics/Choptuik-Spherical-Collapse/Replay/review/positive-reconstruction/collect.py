"""Bind the four independent numerical arguments. Every gate compares rationals."""
import argparse,gzip,struct
from pathlib import Path
from math import isfinite
from hashlib import sha256
from atlas import HERE,ROOT,RAW,STEP,F,groups,check,read,dump,digest,terminal
import march,prices
from fields import plan

GATES=(F('.000277'),F('.000262'))
D=1<<112


def clock(t):
    """Bracket exp(-t) between the order 19 and 20 sums at t/4, raised to four."""
    p,q=t.numerator,4*t.denominator
    check(0<p<=q,'clock argument')
    lo,hi=0,D
    for k in range(20,0,-1):
        lo,hi=D-(p*hi+k*q-1)//(k*q),D-p*lo//(k*q)
    check(0<lo<=hi<=D,'Taylor bracketing')
    return lo**4,hi**4


def check_times(a,b,offsets,data):
    x,y=march.duration(a,b)
    pre=0 if b<0 else 240
    for i,(first,last) in enumerate(zip(offsets,offsets[1:])):
        n=last-first
        for s in range(1,n+1):
            rem=F(n*i+s,n)
            t,l=data[first+s-1][-2:]
            low=clock((pre+y*rem)/500)[0]
            high=clock((pre+x*rem)/500)[1]
            check(F(t)*(D**4)<=low<=high<=F(l)*(D**4),'absolute label clock')


def verify_path(w,a,b,n,offsets,cost,allowance):
    k=march.key(a,b)
    out=w/'sweep'
    ranges=w/'ranges'/(k+'.bin')
    ip=out/(k+'.plan')
    tr=out/(k+'.trace')
    end=out/(k+'.end')
    steps=[j-i for i,j in zip(offsets,offsets[1:])]
    check(len(steps)==(240 if b<0 else a['n']) and
          ip.read_bytes()==march.encode(a,b,steps,n,cost,allowance),k+' plan')
    check(ranges.stat().st_size==offsets[-1]*14*n*8,k+' fields')
    row=march.summary(tr,offsets)
    check(row['max_N']<88 and row['max_G']<67,(k,'additional bounds',row))
    if b>=0:
        check(all(F(x)<y for x,y in zip(row['terminal'],GATES,strict=True)),(k,'restart',row))
    data=list(struct.iter_unpack('<11d',tr.read_bytes()))
    check_times(a,b,offsets,data)
    state=struct.unpack(f'<{8*n+2}d',end.read_bytes())
    check(list(state[:2])==row['end_clock'] and all(isfinite(x) and x>=0 for x in state),k+' end')
    row['max_ratio']=str(max(F(max(t[1:3]))/F(t[0]) for t in data))
    for name in ['min_L','max_N','max_U','max_G']:
        row[name]=str(F(row[name]))
    for name in ['terminal','end_clock']:
        row[name]=[str(F(x)) for x in row[name]]
    row.update(speeds=list(map(str,march.duration(a,b))),launch=str(allowance),
               start=None if b<0 else digest(out/(march.key(a,-1)+'.end')),
               hashes={f.suffix[1:]:digest(f) for f in (ip,ranges,tr,end)})
    return row


def comparison(w,atlas,entrance):
    nodes=prices.load_nodes(w/'products/nodes.jsonl',atlas)
    face=terminal(atlas,nodes)
    check(face==prices.TERMINAL and atlas==read(w/'products/groups.json'),'terminal atlas')
    costs=march.prices(atlas,w/'prices.json')
    meta=read(w/'ranges/steps.json')
    n=meta['cells']
    steps,lines=plan(atlas,n)
    check(steps==meta['offsets'] and (w/'ranges/plan').read_text()=='\n'.join(lines)+'\n',
          'range atlas')
    rows={}
    for a in atlas:
        for b in range(-1,a['bins']):
            k=march.key(a,b)
            row=verify_path(w,a,b,n,steps[k],costs,march.launch(a))
            if b>=0:
                check(row['start']==rows[march.key(a,-1)]['hashes']['end'],'prefix link')
            rows[k]=row
    check(set(steps)==set(rows),'closed bins')
    dump(w/'paths.json',rows)
    bounds={}
    for field in ['min_L','max_U','max_N','max_G','max_ratio','log_error','momentum_error']:
        if field in ('log_error','momentum_error'):
            r={k:F(v['terminal'][int(field=='momentum_error')]) for k,v in rows.items() if k[0]=='g'}
        else:
            r={k:F(v[field]) for k,v in rows.items()}
        k=(min if field=='min_L' else max)(r,key=r.get)
        bounds[field]=[str(r[k]),k]
        print(field,k,float(r[k]),flush=True)
    return dict(cells=n,origins=4*n,entrance=entrance,terminal_sha256=face,distinct_packets=len(nodes),
                charts=len(costs),nodal_charges=len(costs)*9*7,prefixes=len(atlas),
                suffixes=len(rows)-len(atlas),slabs=sum(len(v)-1 for v in steps.values()),
                strips=sum(v[-1] for v in steps.values()),max_iterations=max(
                    r['max_iterations'] for r in rows.values()),
                extra_guards=sum(r['extra_guards'] for r in rows.values()),bounds=bounds)


def bind_turn(turn,raw):
    receipt=read(turn/'certificate.json')
    check(receipt['status']=='PASS_ONE_TURN_GIVEN_UPSTREAM','one turn')
    h=receipt['evidence_sha256']
    for name in ['moving','templates/certificate','induction','templates/pins',
                 'boundary/certificate','trial/certificate']:
        check(name+'.json' in h,name)
    for name,value in h.items():
        if name!='handoff.json':
            check(digest(turn/name)==value,name)
    check(digest(march.WEIGHT)==receipt['definitions_sha256']['review/escape-independent/weight.json'],
          'shared weight')
    pins=read(turn/'templates/pins.json')
    for j in range(25):
        file=f'stage4-late/{j*STEP}/cut.json'
        check(digest(raw/file)==pins['tmp/'+file],file)
    check(pins['review/escape-independent/weight.json']==digest(march.WEIGHT),'launch weight')
    trial=read(turn/'trial/certificate.json')
    check(trial['evidence_sha256']['rays/certificate.json']==digest(turn/'trial/rays/certificate.json')
          and read(turn/'trial/rays/certificate.json')['sha256']==digest(turn/'trial/rays/rays.json'),
          'trial chain')
    return march.entrance(turn)


def check_edge(boundary,history,contact):
    check(boundary['status']=='PASS_BOUNDARY_GIVEN_RT','boundary')
    d=boundary['scalar_denominator']
    r=boundary['edge']
    check(history[0]['i']==4 and all(0<F(history[0][key])<F(limit) for key,limit in
          [('Q','1.7e-7'),('q','8.5e-8'),('k','1.1e-6')]),'matched edge')
    check(len(r['mismatch'])==4 and all(0<=z[1]<d*F('2e-14') for z in r['mismatch']),
          'edge residuals')
    check(F('.26958')*d<r['k'][0]<=r['k'][1]<F('.50332')*d and
          0<=r['n_upper']<F('.340')*d,'metric and wave')
    check(contact['knots']==[0,470,490,500,510,520,525,530,536] and
          contact['limits']==[[0,202],[124,178],[150,169],[165,162],[180,155],
                              [197,144],[208,137],[221,128]],'metric partitions')
    for z,(l,h),u in zip(r['contacts'],contact['limits'],contact['upper_by_strip'],strict=True):
        check((z==[0] or (z[0]>0 and 1000*z[1]>=l*d and 1000*z[2]<h*d))
              and F(u)<-F(1,1000),'closed contact test')
    check(sum(z[0] for z in r['contacts'])>=r['phase_cells'] and
          contact['ordinates']==3391488,'contact coverage')
    for k,v in [('divided_difference','.0077'),('derivative','.019'),('mass','.1522'),
                ('scalar','.035'),('slope','.77')]:
        check(0<boundary['taper']['upper'][k]<F(v)*d,'taper '+k)


def check_launch(launch,end):
    reports={}
    for variant,name in [('standard','baseline'),('refined','baseline'),('enhanced','narrow')]:
        initial=launch[name]['launch']
        for lhs,rhs in [('Q','Q_abs'),('harmonic','harmonic'),('defect','incident_defect'),
                        ('energy','energy')]:
            check(0<F(initial[rhs],launch['denominator'])<
                  F(end['inputs']['launch'][variant][lhs]),variant+' '+lhs)
        bounds=end[variant]['current']
        caps=end['parameters'][variant]
        details={}
        for k in ['energy','coefficient']:
            price=F(bounds[k][1],end['units'])
            check(0<price<F(caps[k+'_gate']),variant+' '+k)
            details[k]=str(price)
        reports[variant]=details
    check(end['standard']['legacy']['coefficient'][1]<542130*end['units'],'paper coefficient')
    check(end['standard']['tighter']['coefficient'][1]<542124*end['units'] and
          end['standard']['previous']['coefficient'][1]<534000*end['units'],'prior refinements')
    return reports


def check_scales(rays,end,trap):
    d=end['units']
    pars=end['inputs']
    mu,delta=F(pars['trial_multiplier']),F(pars['multiplier_radius'])
    eta=F(pars['eta_radius'])
    check((mu,delta,eta)==(F('100.15346556405219474910905'),F('5.5e-14'),F('1.12e-15')),
          'spectral hypotheses')
    T,e=rays['T']
    eps=F('.0000151')
    threshold=22*eps
    check(22/F('100.154')>F(7,32) and threshold==F(pars['departure']) and
          (1+eta)*F('3.11e-90')*(mu+delta)**43<threshold,'phase and n>=44')
    check(40*(T-e)>F('68.887')*(1<<320),'launch clock')
    check(trap['minimal_exponent']=='43/115','exponent gate')
    for variant in ['standard','refined','enhanced']:
        s=end[variant]['spectral']
        check(s['T'][0]*(1<<320)<=(T-e)*d<=(T+e)*d<=s['T'][1]*(1<<320) and
              d<s['mu'][0]<=(mu-delta)*d<=(mu+delta)*d<=s['mu'][1]<F('100.154')*d and
              0<s['eta'][0]<=(1-eta)*d<=(1+eta)*d<=s['eta'][1] and
              d*F(43,115)<s['gamma'][0]<=s['gamma'][1]<d*F('.374'),'common scales')


def joins(w,turn,cmp):
    rays=read(turn/'trial/rays/rays.json')
    h=digest(turn/'trial/rays/rays.json')
    edge=read(turn/'boundary/certificate.json')
    tr=read(w/'crossing/certificate.json')
    la=read(w/'launch/certificate.json')
    end=read(w/'end/certificate.json')
    check(tr['result']=='PASS_GIVEN_SIGNED_RESTART' and la['status']=='PASS_PERIODIC_GIVEN_EDGE'
          and end['status']=='PASS_CYLINDER_GIVEN_LAUNCH_AND_TRAPPING','component status')
    check(edge['inputs']['trial_certificate']==digest(turn/'trial/certificate.json') and
          la['inputs']['periodic']==edge['inputs']['periodic'] and
          la['inputs']['trial']==h==end['trial_sha256'] and
          la['T_320']==rays['T'] and la['nu_320']==rays['nu'],'shared exterior data')
    check(la['mesh']['cells_sha256']==digest(w/'launch/cells.json') and
          la['clock']['maximum_label']==F(end['inputs']['V'])==2*10**17 and
          la['clock']['periods']==40 and F(la['clock']['narrow_upper'])<=F('68.887') and
          F(end['inputs']['c'])==3000,'cylinder launch domain')
    for k in ['baseline','narrow']:
        check(la[k]['transfer']['panels_sha256']==digest(w/'launch'/(k+'.json')),k)
    check_edge(edge,read(turn/'induction.json')['edge'],end['contact'])
    check_scales(rays,end,tr)
    check(tr['data']==cmp['terminal_sha256'] and
          sha256(gzip.decompress((w/'crossing/leaves.jsonl.gz').read_bytes())).hexdigest()
          ==tr['leaves_sha256'],'terminal identification')
    check(F(cmp['bounds']['log_error'][0])<GATES[0]<F(tr['restart_errors'][0])==F(1,2000)
          and F(cmp['bounds']['momentum_error'][0])<GATES[1]<F(tr['restart_errors'][1])==F(1,2500),
          'restart tube')
    check(F(tr['lower']['r_A_over_R_n'][0])>F(end['inputs']['radius_lower'])==F('.004') and
          F(tr['lower']['mass_coefficient'][0])>F(end['inputs']['mass_lower_coefficient'])==F('.030'),
          'radius and mass floors')
    variants=check_launch(la,end)
    for base,hashes in [(HERE/'periodic',la['sources']),(HERE/'cylinder',end['source_sha256']),
                        (HERE.parent/'trapping-independent',tr['sources'])]:
        for name,pin in hashes.items():
            check(digest(base/name)==pin,'component '+name)
    return dict(leaves=tr['leaves'],boxes=tr['accepted_boxes'],radius_floor=tr['lower']['r_A_over_R_n'],
                mass_floor=tr['lower']['mass_coefficient'],incident=la['narrow']['strict_upper'],
                contact_ordinates=end['contact']['ordinates'],upper_prices=variants)


def run(w,turn,raw):
    cmp=comparison(w,groups(raw),bind_turn(turn,raw))
    exterior=joins(w,turn,cmp)
    files=['products/groups.json','products/nodes.jsonl','prices.json','ranges/steps.json',
           'ranges/plan','paths.json','crossing/certificate.json','launch/certificate.json',
           'end/certificate.json']
    shared=HERE.parent/'negative-independent'
    sources=[HERE/f for f in ['atlas.py','collect.py','entry.py','nodes.py','nodes.cpp','prices.py','fields.py',
                              'fields.cpp','march.py','march.cpp','crossing.py','rebuild.py']]
    sources+=[shared/f for f in ['node_costs.cpp','defects.py','ranges.cpp','kernel.hpp','bounds.hpp']]
    result=dict(status='PASS_POSITIVE_GIVEN_UPSTREAM',comparison=cmp,exterior=exterior,
                turn_sha256=digest(turn/'certificate.json'),
                sha256={f:digest(w/f) for f in files},
                sources={str(f.relative_to(ROOT)):digest(f) for f in sources},
                hypotheses=['One-turn transfer including RT, spectral, gauge and signed-section premises',
                            'Regular characteristic equations, continuation, matching and barrier lemmas',
                            'Same-member physical escape, mass limits and Cauchy identification',
                            'Correct integer, GMP, NumPy, strict binary64, compiler and file operations'])
    dump(w/'certificate.json',result)
    print(result['status'],flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--turn',type=Path,default=march.TURN)
    p.add_argument('--raw',type=Path,default=RAW)
    opts=p.parse_args()
    run(opts.work,opts.turn,opts.raw)

