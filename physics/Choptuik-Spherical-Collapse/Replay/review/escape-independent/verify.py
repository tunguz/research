"""Check interfaces, strict bounds, full coverage and identity of the Stage 4 receipts.
To regenerate the calculations themselves run rebuild.py.
"""
from pathlib import Path
from fractions import Fraction as Q
import argparse,json,sys
HOME=Path(__file__).resolve().parent
sys.path.insert(0,str(HOME/'flow'))
from collect import OUTPUTS,verify_rows
from nodes import ROOT,check,digest


def get(name):
    return json.loads((HOME/(name+'.json')).read_bytes())


def auth(root,records):
    for path,h in records.items():
        check(digest(root/path)==h,'input mismatch '+path)


def verify_launch(rows,launch,transfer,window):
    late=verify_rows(rows,launch)
    for sign,u,p0,count in [('positive','.0003322','3.11e-90',47),('negative','.0003624','-3.39e-90',14)]:
        v=window[sign]
        check(Q(v['parameter'])==Q(p0) and Q(v['step43'])<Q(u),'parameter window')
        check(Q(v['seed'])<Q('.00734')<Q('.015'),'small family')
        edge=v['edges'][0]
        check(edge['through_n_minus']==4 and Q(edge['Q'])<Q('1.7e-7') and Q(edge['q'])<Q('8.5e-8')
              and Q(edge['k'])<Q('1.1e-6'),'matched edge')
        actual=transfer['computed'][sign]
        check(len(actual)==count,'reset coverage')
        ratios=[Q(a)/Q(b)for a,b in zip(actual,launch[sign],strict=True)]
        check(0<min(ratios)<=max(ratios)<1,'launch understates error')
        late[sign]['usage_ceiling_e6']=-(-max(ratios)*10**6//1)
    return late


def join():
    auth(ROOT,get("dependencies"))
    stage2='../spectral-independent/certificate'
    stage3='../retention-independent/certificate'
    s,t=get(stage2),get(stage3)
    prior={k:digest(HOME.parent/k)for k in ['trial-independent/certificate.json',
                     'spectral-independent/certificate.json','retention-independent/certificate.json']}
    ext=get('exterior/certificate')
    check(ext['stage2']==prior['spectral-independent/certificate.json']==t['sha256']['stage2'] and
          prior['trial-independent/certificate.json']==s['evidence']['trial/certificate.json'],'prior')
    win=get('window/certificate')
    auth(HOME.parent,win['sha256'])
    transfer=get('reset/transfer')
    for a in [transfer,get('reset/proposal')]:auth(ROOT,a['inputs'])
    flow=get('flow/receipt')
    auth(HOME/'flow',{k+'.json':h for k,h in flow['outputs'].items()})
    launch=get('flow/launches')
    late=verify_launch(get('flow/paths'),launch,transfer,win)
    for name in OUTPUTS:
        slab=get('flow/'+name)
        d=list(map(Q,slab['domain']))
        check(d[0]<Q(slab['guard']) and d[1]>Q('.21') and d[2]<13 and d[3]<30 and d[4]<7
              and d[9]==0 and d[14]<170,'early continuity and joint edge '+name)
        for key in ['input','constant','normalized']+(['forcing'] if 'forcing' in slab else []):
            a,b=slab[key]
            check(len(a)==len(b)==1024 and min(map(Q,a+b))>=0,'response shape')
    small=get('flow/small')
    check(max(map(Q,small['tangent'][:2]))<Q('8e-14') and max(map(Q,small['base'][:2]))<Q('2e-32'),
          'first and zero jets')
    check(max(map(Q,small['peaks'][4:6]))<Q('4.8e-8'),'quadratic forcing')
    edge=get('boundary/edge')
    check(edge['rt']==t['rt'] and edge['mode']==t['mode'],'chart inputs')
    contact=ext['contact']
    face=edge['face']
    check(face['proposal']==ext['trial'] and max(map(Q,face['mismatch'].values()))<Q('2e-14'),'periodic trial')
    strips=[[0,470,0,202],[470,490,124,178],[490,500,150,169],[500,510,165,162],
            [510,520,180,155],[520,525,197,144],[525,530,208,137],[530,536,221,128]]
    check(strips==face['thresholds']==contact['strips'] and contact['checked']==3391488 and
          all(Q(x['maximum'])<Q('-.001') for x in contact['corners']),'joint strips')
    lo,hi=map(Q,face['padded']['k'])
    check(Q('.25')<lo<hi<Q('.51'),'exterior speed')
    check(Q(edge['initial']['mass'])<Q('.1522') and Q(edge['initial']['divided'])<Q('.0077') and
          Q(edge['initial']['max_parameter'])>=Q('4e-90'),'initial taper')
    trap=get('trapping/certificate')
    auth(HOME/'trapping',trap['inputs'])
    check(trap['leaves_sha256']==digest(HOME/'trapping/leaves.json') and
          (trap['group_count'],trap['leaf_count'])==(47,994),'crossing leaves')
    a=trap['hypotheses']
    h=s['dominant']
    check(Q(a['eta_min'])<1-Q(h['overlap_error']) and Q(a['eta_min'])<1-Q(t['section']['eta_error'])
          and Q(a['mu_max'])>Q(h['mu'][1]) and Q(a['gamma_min'])<Q(h['gamma'][0]),'mass scaling')
    check(Q(a['log_L_error'])==Q(1,2000) and Q(a['M_error'])==Q(1,2500) and
          Q(trap['stop_J_upper'])<0 and Q(trap['radius_floor'])>Q('.00340118')>Q('.0028') and
          Q(trap['mass_floor'])>Q('.02510'),'strict trapping')
    start=ext['launch']
    high=ext['cylinder']['refined']
    check(Q(start['defect'])<Q('.00031') and Q(start['Y_initial'])<Q('.00018')
          and Q(high['Y_max'])<Q('.011') and Q(high['mass'])<542124,'mass upper')
    z,m=late['positive']['terminal']
    weak=late['negative']['weak_Q']
    check(z<Q('.000277') and m<Q('.000262') and weak<Q('.109'),'terminal maxima')
    files=sorted(p for p in HOME.rglob('*') if p.suffix in {'.py','.cpp','.hpp','.json'}
                 and p!=HOME/'certificate.json')
    return dict(status='PASS_CONDITIONAL_STAGE_4_ENCLOSURES',
        scope='Reconstructed reduced numerical enclosures. Full regeneration requires rebuild.py.',
        hypotheses=['Stage 1 RT existence, weighted correction and physical chart identities',
          'Independent Stage 2 spectral and trial results and Stage 3 gauge and section results',
          'Analytic comparison, regularity, matching, continuation, dispersion, horizon and Cauchy arguments',
          'Exact-integer libraries, Arb enclosures, compiler, ABI and IEEE rounding as documented'],
        parameters=['-3.39e-90','3.11e-90'],minimum_nonzero_index=44,
        counts={k:flow[k] for k in ['raw_nodes','node_incidences','charges','shape_nodes','shape_charges']},
        ordinary_charts=10685,shape_charts=129,small_forcing_upper='4.8e-8',seed_upper='.00734',
        launches={name:dict(groups=len(launch[name]),tiles=v['count'],budget_use_ppm=v['usage_ceiling_e6'])
                  for name,v in late.items()},
        positive=dict(log_L_error_upper='.000277',M_error_upper='.000262',leaves=trap['leaf_count'],
                      radius_over_Rn_lower='.00340118',mass_over_R0_p_gamma=['.02510','542124']),
        negative=dict(weak_core_abs_Q_upper='.109',complete_cone_abs_Q_upper='.35',
                      contact_ordinates=contact['checked']),
        upstream=prior,files={str(f.relative_to(HOME)):digest(f)for f in files})


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    opts=ap.parse_args()
    record=join()
    raw=json.dumps(record,indent=2)+'\n'
    p=HOME/'certificate.json'
    if opts.write:p.write_text(raw)
    check(p.read_bytes()==raw.encode(),'certificate changed')
    print(record['status'])
    print('Receipt and interface check only. Run rebuild.py to repeat the numerical proofs.')
