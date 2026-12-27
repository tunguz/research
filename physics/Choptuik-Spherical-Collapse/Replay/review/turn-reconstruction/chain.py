"""Exact budget joins. The only postcut data used are the intended launch budgets."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from grid import Q, ROOT, WFILE, digest, check, dump, knots
from moving import WINDOWS
import transport_bridge

M = F('100.15346556405219474910905')
LO = M-F('5.5e-14')
HI = M+F('5.5e-14')
ETA = F('1.12e-15')
D = F('.0000151')
DELTA = F('2e-25')
RA = F('3.63e-6')
SUP = F('3.63e-14')
EPS = F('1.85e-17')
B = 41*F('2e-39')
BUDGET = WFILE.parent/'flow/launches.json'


def read(path):
    return json.loads(path.read_bytes())


def round_up(x,bits=200):
    return F((x*(1<<bits)).__ceil__(),1<<bits)


def upper(x,n=40):
    return str((x*10**n).__ceil__())+'e-'+str(n)


def exponential(x):
    check(0<=x<=6,'exponential domain')
    a=round_up(1/(1-F(x,2**70)))
    for _ in range(70):
        a=round_up(a*a)
    return a


def steps(nominal):
    m=F('100.15')
    q=F('.0288')
    check(m<LO<=HI<F('100.16') and F('2.88')<q*m,'multiplier')
    dp=136000000+(4020+F('3.88'))*(3800+136000000)/F('1.87')
    transient=(105*EPS*dp+F('.015')*132+F('.014')*77)/(1-ETA)
    check(transient<4 and 38*4<=152,'transient')
    t=F('4e-44')
    check(24*D/m**20<t and F('3.0824')+105*EPS+4+t*(F('.192')+3*10**26)<8,
          'early input')
    check(38*8<456 and 456*t<F('1e-9') and 456<140*F('3.30') and 140*t<F('1e-13'),
          'base clock')
    check(F(20)/F('.20')+9/(2*F('.19')**2)+F('5e-8')<300,'log change')
    z,w=1200,4000
    check(456+140*5 < z and 456+140*24 < w,'shifted states')
    c1=300+140*100+125*140**2
    c2=198*10**16*456*152+140*10**18
    H=(150+18000+445*6+170)*z*z+138*z*w
    a,b=F('.15'),F('.04')
    check(1500<=a*m*m and 41*(700*c1+F(H,2)+HI*z*30+HI**2)<2*10**9*m*m and
          41*(700*c2+HI*z*10**14)<10**26*m*m,'bootstrap coefficients')
    check(F('.192')+2*10**9/(1-a)+10**26*a/(a-b)<3*10**26,'bootstrap')
    # Drop the subtractive terms, then use j >= 23 in the decreasing powers.
    bj=F('.192')*a**23+2*10**9/(1-a)+10**26*a**23/(a-b)
    seed=bj+4*q**23*F('100.16')**21/(22*D)
    check(bj<F('2.455e9') and seed<F('4.83e10'),'seed')
    check(0<nominal<F('52.732'),'nominal quotient')
    forcing=nominal+41*700*F('5e-8')
    check(forcing<F('4.153'),'sharper forcing')
    runs={}
    for sign,U,p in [('positive',22*D,F('3.11e-90')),('negative',24*D,F('3.39e-90'))]:
        last=(1+ETA)*p*HI**43
        check(last<U,'departure index')
        e=F('4.83e10')
        sharp=seed
        rows=[]
        for k in range(17):
            r=U*m**(k-20)
            h=r*(F('3.0824')+105*EPS+r*(F('.192')+e))
            check(sharp<=e and h<F('3.083')*r and 38*h<F('1e-9'),'input or path')
            rows.append(dict(r=upper(r,60),e=upper(e),sharper=upper(sharp),h=upper(h,60)))
            if k<16:
                check(r<SUP and (38*e+F('5e-8'))*r<F('4e-13'),'small bootstrap')
                e=round_up((53+1412*e)/(m*m))
                sharp=round_up((forcing+1412*sharp)/(m*m))
        check(e<F('.00730') and h<F('1.12e-11') and
              (sign=='negative' or h<F('1.018e-11')),'reset entry')
        runs[sign]=dict(t43=upper(last),steps=rows)
    edge=[]
    for i in range(4,11):
        scale=100**(i-4)
        delta=F('34.75')*F('1.12e-11')/scale
        check(8*t < F('1.12e-11')/scale and delta<F('1e-9') and
              delta<F('.21')*(F('.516')-F('.513141')),'clock room')
        dw=delta*(exponential(F('.516')+F('2.2')*(F('1.723')+delta)+3*delta)+134+168)
        dw+=13*(exponential(3*delta)-1)
        dk=F('1.65')*(exponential((F('3.84')+dw/4)*dw)-1)
        check(dw*scale < F('1.616e-7') and dk*scale < F('1.024e-6'),'edge')
        edge.append(dict(i=i,Q=upper(dw),q=upper(dw/2),k=upper(dk)))
    return dict(transient=upper(transient),seed=upper(seed),directions=runs,edge=edge,
                nominal_plus_forcing=upper(forcing),entry=upper(e),sharper_entry=upper(sharp))


def partitions():
    hi=F(22)
    positive=[]
    for count,den in [(6,F(1,2)),(2,1),(10,2),(4,4),(8,8),(8,16),(9,32)]:
        for _ in range(count):
            lo=hi-F(1,den)
            positive.append((lo,hi))
            hi=lo
    check(hi==F(7,32) and hi*HI<22,'positive endpoints')
    neg=[F(x,64) for x in (15,20,24,32,48,64,96,128,192,256,384,512,768,1024,1536)]
    check(neg[0]*HI<24,'negative endpoints')
    return {'positive':positive,'negative':list(zip(neg,neg[1:]))}


def polynomial(bounds,x):
    check(bounds and all(F(v)>=0 for v in bounds),'polynomial charges')
    return sum(F(v)*x**i for i,v in enumerate(bounds))


def budgets(moving,template):
    data=read(BUDGET)
    check(moving['units']==Q,'moving unit')
    rows=moving['rows']
    pred=template['predecessor']
    gains=rows['predecessor']
    forced,initial=[F(r,Q) for r in gains['columns']]
    clock=F(gains['clock'],Q)
    check(0<forced<F('2.949e-6') and 0<initial<F('1412.895') and 0<clock<200,
          'predecessor responses')
    result={}
    for sign,groups in partitions().items():
        pos=sign=='positive'
        row=rows[sign]
        constant,normalized,homogeneous=[F(r,Q) for r in row['columns']]
        timing=F(row['clock'],Q)
        check(0<constant<F('9.55e-17') and 0<normalized<F('1.785e-11' if pos else '1.782e-11')
              and 0<homogeneous<(1586 if pos else 1582) and 0<timing<200,'cut gains')
        cut=template[sign]
        final_wave=polynomial(cut['wave'],F(1))
        final_clock=polynomial(cut['clock'],F(1))
        check(final_clock<F('1.43e-20') and final_wave<F('2e-23'),'cut residual')
        check(final_clock+F('1e-9')<F('3.30')*F('9e-6'),'cut bracket')
        entries=[]
        for j,((lo,hi),cap) in enumerate(zip(groups,data[sign],strict=True)):
            v=hi*D
            r=v/LO**4
            h=B+105*EPS*r+F('.015')*r*r
            trace=[]
            for _ in range(4):
                check(r<RA and h+B<F('1e-11'),'predecessor input')
                jc=polynomial(pred['clock'],r)
                jw=polynomial(pred['wave'],r)
                check(jc+F('1e-9')<F('3.30')*F('1e-7'),'predecessor bracket')
                h=round_up(initial*(h+B)+forced*(r*r+DELTA)+jw+clock*jc)
                trace.append(dict(r=upper(r),h_out=upper(h),wave=upper(jw,62),clock=upper(jc,62)))
                r*=M
            h+=B+v*max((M/LO)**4-1,1-(M/HI)**4)*(F('3.0824')+F('.192')*(v+r))
            check(0<h<F('1e-11') and 0<v<=24*D,'cut inputs')
            fee=0
            if pos:
                fit=int(lo//8)
                check(0<=fit<=2 and hi<=8*(fit+1),'refit cover')
                fee=F(template['refits'][fit])
                check(0<=fee<F('2.20e-22'),'refit charge')
            need=(constant+hi*normalized/24+homogeneous*h+final_wave+timing*final_clock+
                  fee+41*F('1e-14'))
            check(need<F(cap),'launch allowance '+sign+' '+str(j))
            entries.append(dict(x=[str(lo),str(hi)],steps=trace,h=upper(h),need=upper(need),
                                budget=cap,fraction=upper(need/F(cap),14)))
            # The separate negative comparison uses this formula instead of the list.
            simple=F('6e-12')*(1+hi+hi**2)
            check(need<simple,'simple budget '+sign+' '+str(j))
            entries[-1].update(simple_budget=str(simple),simple_fraction=upper(need/simple,14))
        used=max(F(x['fraction']) for x in entries)
        alternative=max(F(x['simple_fraction']) for x in entries)
        print(sign,'requirements',max(float(x['need']) for x in entries),'fraction',float(used))
        check(used<F('.734'),'budget usage')
        check(alternative<F('.508863'),'polynomial budget usage')
        result[sign]=dict(max_fraction=str(used),simple_max_fraction=str(alternative),groups=entries)
    return result


HERE=Path(__file__).resolve().parent


def link_inputs(w,trial,window,boundary,template,flow,profiles,moving):
    from hashlib import sha256
    check(trial['result']=='PASS_CHART_GIVEN_RT' and F(trial['trial_m'])==M,'trial convention')
    for path,pin in trial['evidence_sha256'].items():
        check(digest(w/'trial'/path)==pin,'trial evidence '+path)
    charges=trial['conditional_on_transport']['terminal_hypotheses']
    check(charges==dict(V='3.907e-22',U='2.788e-21',Vy='6.564e-21',Uy='9.981e-20'),
          'terminal transport premise')
    pins=read(w/'templates/pins.json')
    sha=sha256(json.dumps({k:v for k,v in pins.items() if k!='data.json'},sort_keys=True,
                          separators=(',',':')).encode()).hexdigest()
    check(sha==template['raw_sha256'] and pins['data.json']==moving['templates']==
          template['data_sha256']==digest(w/'templates/data.json'),'template links')
    check(window['trial_chart_sha256']==digest(w/'trial/chart.json') and
          profiles['inputs']['certificate.json']==boundary['inputs']['trial_certificate']==
          digest(w/'trial/certificate.json'),'trial links')
    ray=read(w/'trial/rays/rays.json')
    tau,err=ray['T']
    rho,de=ray['rho']
    check(template['clock_320']==ray['T'] and 0<=err<tau and
          tau+err<F('1.723')*(1<<320) and 0<=de<rho and
          (rho-de)*F('2.88')>(1<<320)>(rho+de)*F('2.87'),'clock/optical drift')
    packets=read(w/'trial/packets/certificate.json')
    ray_cert=read(w/'trial/rays/certificate.json')
    check(boundary['inputs']['rt']==ray_cert['reference'] and
          digest(w/'trial/rays/rays.json')==ray_cert['sha256']
          and digest(w/'trial/packets/data.json')==packets['data_sha256'],'fresh trial files')
    check(len(knots())==129 and digest(WFILE)==window['inputs']['weight']==
          profiles['inputs']['weight.json']==pins[str(WFILE.relative_to(ROOT))],'weight')
    for key in ['quadratic_profile','refined_mode','ray_initial']:
        name='bondi_stage4_'+key+'.json'
        path='plan/centre_cone/results/'+name
        check(pins[path]==digest(ROOT/path),'profile '+key)
        if key!='ray_initial':
            check(pins[path]==window['inputs'][key],'window '+key)
        if key!='refined_mode':
            check(pins[path]==profiles['inputs'][name],'chart '+key)
        else:
            check(pins[path]==packets['mode_sha256'],'mode link')
    raw={}
    for sign,mult in [('plus',1),('minus',-1)]:
        p=w/'flow'/sign/'raw.json'
        check(digest(p)==flow['raw'][sign] and digest(p.parent/'defects.json')==
              flow['defects'][sign],'flow list')
        raw[sign]=read(p)
        cut=raw[sign]['cut']
        check(len(cut)==1161 and all(v==pins[f'tmp/stage4-late/{mult*i*453000000}/0/0128.gz']
              for i,v in enumerate(cut[-9:])),'signed terminal '+sign)
    check(raw['plus']['cut'][::9]==raw['minus']['cut'][::9],'common zero nodes')
    pred=raw['minus']['pred']
    check(len(pred)==645 and pred==sum(packets['packet_sha256'],[]),'645 trial nodes')
    for i,v in enumerate(pred[-5:],-2):
        check(v==pins[f'tmp/stage4-shape/lin/{i}/128.gz']==window['inputs'][str(i)],
              'terminal stencil')
    for key in ['base','pred','plus','minus','zero','first','small']:
        for ext,name in [('trace','trace'),('end','terminal'),('plan','plan')]:
            check(flow[key][name]==digest(w/'flow'/(key+'.'+ext)),'flow data '+key)
    for key in WINDOWS:
        check(digest(w/'templates'/(key+'.json'))==template[key]['residual_sha256'],
              'wave residual '+key)
    check(profiles['base_terminal']==flow['base']['terminal'],'base link')
    check(digest(BUDGET)=='a6371c96ec37c728365b7622992591a404656552dae0aa5db0ffbd5ebb7dda39',
          'budget definitions')


def check_flow(flow):
    check((flow['slabs'],flow['splits'],flow['cells'])==(129,16,1024),'comparison geometry')
    peaks={}
    for name in ['base','pred','plus','minus','zero','first','small']:
        row=flow[name]
        peaks[name]=list(map(F,row['peaks']))
        check(min(peaks[name])>0 and 0<F(row['used_max'])<F('1e-9')<=F(row['guard_min']),
              'path '+name)
    b,h,g=peaks['base']
    check(h<F('34.75') and g<198 and b+B*h<F('1e-17') and
          F(flow['base']['guard_min'])>F('1e-9')+b+B*h,'base tube')
    f,a=peaks['small']
    check(f<F('4.8e-8') and a<38 and
          F(flow['zero']['used_max'])<F('2e-32') and
          F(flow['first']['used_max'])<F('7e-14'),'shape')
    check((RA**2+DELTA)*peaks['pred'][0]+F('1e-11')*peaks['pred'][1]<F('1e-9') and
          4*DELTA>F('8e-13')**2,'predecessor scaling')
    for sign in ('plus','minus'):
        a,b,c=peaks[sign]
        check(a+b+F('1e-11')*c<F('1e-9'),'signed scaling')


def check_sections(moving,template,flow):
    check(template['status']=='PASS_GIVEN_CLOCK' and moving['units']==Q,'reset status')
    for key,(l,u,name) in WINDOWS.items():
        row=moving['rows'][key]
        t=template[key]
        check(row['terminal']==flow[name]['terminal'] and row['window']==[l,u] and
              list(map(F,t['window']))==[F(l),F(u)],'moving section link')
        check(row['floor_L']>Q*F('.218') and row['floor_E']>Q*F('.298') and
              row['floor_speed']>Q*F('3.30'),'regular bracket')
        early=key=='predecessor'
        cap=RA if early else F(1)
        pad=F('1e-7') if early else F('9e-6')
        lo,hi=map(F,t['time_bounds'])
        check(F(l)+pad<lo<=hi<F(u)-pad,'time proposal')
        clock=polynomial(t['clock'],cap)
        check(clock<F('4.637e-46' if early else '1.425e-20') and
              polynomial(t['wave'],cap)<F('6.431e-13' if early else '9.741e-24'),'full nominal')
        move=F(row['time_movement'],Q)
        check((clock+F('1e-9'))<=F(row['floor_speed'],Q)*move and
              move<F('3.03e-10')<pad and 0<=row['X_tau'] and
              F('3.0001e-9')+F(row['X_tau'],Q)*move<F('1e-5'),'image padding')


def check_boundary(b):
    check(b['status']=='PASS_BOUNDARY_GIVEN_RT','boundary status')
    mesh=b['mesh']
    s=b['scalar_denominator']
    m=mesh['denominator']
    check(s==1<<176 and m==1<<34 and 3*mesh['J_floor']>m,'boundary scales')
    limits=dict(n='3.84',f='13',fy='445',fyy='18000',fyyy='1210000',radius='134',
                G='1.65',by='1.6',S='5.19',time='168')
    actual=dict(zip(mesh['order'],mesh['upper'],strict=True))
    for k,x in limits.items():
        check(0<actual[k]<m*F(x),'background '+k)
    check(actual['b']==m and 0<actual['clock_inverse']*F('.24709')<m,'normalization')
    edge=b['edge']
    check(edge['phase_cells']==32768 and len(edge['mismatch'])==4 and
          all(0<=x<=y<s*F('2e-14') for x,y in edge['mismatch']),'uniform face')
    check(F('.26958')*s<edge['k'][0]<=edge['k'][1]<F('.50332')*s
          and edge['n_upper']<s*F('.340') and 4*edge['axis_lower']**2>F('7.88')*s*s,
          'joint edge and curvature')
    t=b['taper']
    for k,v in dict(alpha='.028',beta='.014',difference='.015').items():
        check(max(map(abs,t['jets'][k]))<s*F(v),'gauge '+k)
    a,c=t['jets']['tau']
    check(F('.513137')*s<a<=c<F('.513141')*s,'return')
    for k,v in dict(mass='.1522',scalar='.035',tail='.00031',slope='.77',duration='6.34',
                    divided_difference='.0077',cancellation='.01821',derivative='.019').items():
        check(0<t['upper'][k]<s*F(v),'taper '+k)


def check_window(profiles,window):
    check(profiles['units']==Q and window['scale']==1<<44 and
          window['status']=='PASS_WINDOW_SECTION_GIVEN_INPUTS','window certificate')
    caps=dict(A='132',C='77',D='3.0824',Q2='.192',Dy='29.4',Qy='6',foot='.817',
              embed='105',init='2e-39',init_y='1e-34',row='1410',trial_slope='2.35e-13')
    for k,v in caps.items():
        check(0<profiles['upper'][k]<F(v)*Q,'physical '+k)
    scale=window['scale']
    raw=window['raw']
    for k,v in window['upper'].items():
        check(0<=raw[k]<scale*F(v),'upper '+k)
    for k,v in window['lower'].items():
        check(raw[k]>scale*F(v),'lower '+k)
    for k,v in window['scalar'].items():
        check(0<=F(v['bound'])<F(v['strict_threshold']),'auxiliary '+k)
    check(F(window['scalar']['homogeneous_row']['bound'])<1412 and
          F(window['scalar']['unweighted_row']['bound'])<700,'section extension')
    nominal=F(raw['nominal'],scale)
    check(nominal<F('4.151') and 0<raw['lambda_abs']<scale*F('.796'),'moving quotient')
    induction=steps(nominal)
    check(F(induction['nominal_plus_forcing'])>=
          F(window['scalar']['nominal_plus_forcing']['bound']) and
          F(induction['sharper_entry'])<F('.001632'),'improved recurrence')
    return induction


def verify(w):
    reports=['trial/certificate.json','window/certificate.json','boundary/certificate.json',
             'templates/certificate.json','flow/flow.json','profiles.json','moving.json']
    data=[read(w/k) for k in reports]
    trial,window,boundary,template,flow,profiles,moving=data
    link_inputs(w,*data)
    transport=transport_bridge.verify(w/'trial')
    check_flow(flow)
    check_sections(moving,template,flow)
    check_boundary(boundary)
    induction=check_window(profiles,window)
    handoff=budgets(moving,template)
    for sign,n,gate in [('positive',47,'.578712'),('negative',14,'.586155')]:
        check(len(handoff[sign]['groups'])==n and F(handoff[sign]['max_fraction'])<F(gate),
              'launch coverage')
    dump(w/'induction.json',induction)
    dump(w/'handoff.json',handoff)
    reports+=['trial/defects.json','trial/transport.json','templates/pins.json',
              'induction.json','handoff.json']
    sources=['chain.py','grid.py','moving.py','profiles.py','flow.py','rebuild.py',
             'transport_bridge.py']
    sources += ['templates/'+k for k in ['angular.py','build.py','engine.py','jets.py',
                                          'kernel.cpp','raw.py']]
    result=dict(status='PASS_ONE_TURN_GIVEN_UPSTREAM',
        evidence_sha256={k:digest(w/k) for k in reports},
        source_sha256={k:digest(HERE/k) for k in sources},
        definitions_sha256={str(k.relative_to(ROOT)):digest(k) for k in (WFILE,BUDGET)},
        hypotheses=['RT solution, parities, gauge and weighted 2^-277 correction',
                    'Regular optical and physical identities, first variations, comparison and continuation',
                    'Spectral and gauge inputs of the induction supplement, including j=0 powers',
                    'Integer, decimal and GMP arithmetic, NumPy, compiler and directed binary64'],
        trial_transport=transport,
        strict_upper=dict(uniform_face='2e-14',initial_mass='.1522',frozen_row='1350.309',
            trial_slope='2.304e-13',nominal='4.151',with_forcing='4.153',entry='.001632',
            positive_fraction='.578712',negative_fraction='.586155',simple_fraction='.508863'),
        reset_entry_allowance='.015',
        groups={k:len(v['groups']) for k,v in handoff.items()})
    check(profiles['upper']['row']<Q*F('1350.309') and
          profiles['upper']['trial_slope']<Q*F('2.304e-13'),'reported profile ceilings')
    dump(w/'certificate.json',result)
    print(result['status'],w/'certificate.json')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    verify(parser.parse_args().out)
