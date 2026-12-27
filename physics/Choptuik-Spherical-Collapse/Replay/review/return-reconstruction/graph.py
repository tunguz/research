"""Optional interface check at the Stage 3 graph theorem, separate from the first turn."""
from fractions import Fraction as F
from pathlib import Path
import argparse
import sys

from grid import HERE, ROOT, TABLE, PIN, digest, read, check, dump
from rebuild import MODE, verify_files

sys.path.append(str(HERE.parent/'turn-reconstruction'))
import transport_bridge


def geometry(a):
    check(a['status']=='PASS_TURN_AXIS_GIVEN_RT' and
          a['inputs']==dict(rt=PIN,trial=digest(MODE)),'reference')
    verify_files(ROOT,a['source_sha256'])
    d=a['units']
    check(d==1<<176 and min(a['windows'].values())>0,'reference turn')
    for name,lo,hi in [('a0','37.45','38'),('f1','160.54','161'),
                       ('det','12027.68','12028'),('J0','3.037863','3.037864'),
                       ('rho_inv','2.87','2.88'),('q0','0','.676')]:
        v,w=(a['section'] if name in a['section'] else a['parameters'])[name]
        check(F(lo)*d<v<=w<F(hi)*d,'section '+name)
    c=a['collar']
    check(c['Jx_upper']<200*d and c['J_lower']>F('3.03773393')*d and
          c['launch_upper']<F('.667')*d and c['reserved_lower']>F('1.439588')*d and
          c['output_lower']>F('1.919451')*d,'collar')


def verify(axis,trial,gain):
    a=read(axis)
    geometry(a)
    # Match the signed trial, normalization, anchor, and physical scalars.
    b=read(trial/'certificate.json')
    r=read(gain/'receipt.json')
    g=gain/'results'
    check(r['differences']==[] and len(r['regenerated'])==9,'gain receipt')
    verify_files(ROOT,r['inputs'])
    verify_files(HERE.parent/'gain-reconstruction',r['sources'])
    verify_files(g,r['regenerated'])
    verify_files(gain/'isolated/data',r['upstream'])
    check(r['inputs'][str(TABLE.relative_to(ROOT))]==digest(TABLE) and
          read(gain/'isolated/data/high/certificate.json')['reference_sha256']==PIN,
          'Stage 2B reference')
    verify_files(trial,b['evidence_sha256'])
    verify_files(HERE.parent/'trial-reconstruction',b['source_sha256'])
    check(b['result']=='PASS_CHART_GIVEN_RT' and b['anchor_sha256']==
          r['inputs']['review/trial-independent/anchor.json'] and
          read(trial/'packets/certificate.json')['mode_sha256']==a['inputs']['trial'],'trial')
    rays=read(trial/'rays/certificate.json')
    d=b['chart_denominator']
    h=a['rt_parameter_units']
    check(d==1<<rays['export']==1<<320 and h==1<<rays['bits']==1<<400 and
          rays['reference']==PIN and rays['sha256']==digest(trial/'rays/rays.json'),'rays')
    for name in ('T','nu','phi','rho'):
        mid,rad=rays['scalars'][name]
        x,y=a['rt_parameters'][name]
        check((mid-rad)*h<=d*x<=d*y<=(mid+rad)*h,'trial scalar '+name)
    gains=read(g/'gains.json')
    for name in ('T','nu','q0'):
        lo,hi=map(F,gains[name])
        x,y=a['parameters'][name]
        check(lo<=F(x,a['units'])<=F(y,a['units'])<=hi,'gain scalar '+name)
    transport=transport_bridge.verify(trial)
    ch=read(trial/'chart.json')
    line=read(g/'closure/certificate.json')
    check(line['inputs']==dict(gains=digest(g/'gains.json'),high=r['upstream']['high/certificate.json'],
          time=r['upstream']['time/certificate.json']),'feedback inputs')
    e=F(line['normalization'])
    m=F(b['trial_m'])
    residual=F(b['conditional_on_transport']['ordinary_upper'])
    check(m==F('100.15346556405219474910905') and
          0<residual<F(line['trial'])==F('6.104e-16') and e==F('1e-18') and
          0<ch['norm_D'][0]<=ch['norm_D'][1]<=d*(1+e) and
          d*(1-e)<=ch['ell_D'][0]<=ch['ell_D'][1]<=d*(1+e),'trial hypotheses')
    count=read(g/'count/certificate.json')
    check(count['polys_sha256']==digest(g/'polys.json') and
          count['status']==line['status']=='PASS_CONDITIONAL' and
          count['winding']['inside']==78 and count['winding']['outside']==3,'rank')
    signed=line['signed']
    feedback=F(signed['contour']['feedback'])
    check(0<feedback<F('.313') and 0<F(signed['forward']['feedback'])<1,'continuum')
    l=signed['growing']
    left,err,shift=map(F,[l['left'],l['vector'],l['shift']])
    check(100<F(l['mu_lower'])==m-shift<m+shift==F(l['mu_upper'])<101,'multiplier')
    check(0<left<F('57.577') and 0<err<F('1.800e-17') and left*err<F('1.037e-15'),
          'section transversality')
    return dict(status='PASS_GRAPH_INTERFACE_GIVEN_STAGE2_AND_GAUGE_IDENTITIES',
                inputs=dict(axis=digest(axis),trial=digest(trial/'certificate.json'),
                     defects=digest(trial/'defects.json'),transport=digest(trial/'transport.json'),
                     gain=digest(gain/'receipt.json')),
                sources={k:digest(HERE/k) for k in ['graph.py','rebuild.py','grid.py',
                                                      '../turn-reconstruction/transport_bridge.py']},
                bridge=transport,residual=str(residual),feedback=str(feedback),rank=3,
                mu_lower=l['mu_lower'],mu_upper=l['mu_upper'],left=str(left),
                vector_error=str(err),eta_error=str(left*err),
                conditions=['Stage 2A and 2B reconstructions and their mathematical hypotheses',
                            'Gauge and section identities in the Stage 3 graph supplement'])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['axis','trial','gain','out']:
        p.add_argument('--'+k,required=True,type=Path)
    o=p.parse_args()
    result=verify(o.axis,o.trial,o.gain)
    dump(o.out,result)
    print(result['status'])
