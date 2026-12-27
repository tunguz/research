"""Verify record integrity and re-evaluate the rational part of the gain certificate."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import json
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from rebuild import HERE, ROOT, RAW, ANCHOR, SPECTRAL, SOURCES, RECORDS, UPSTREAM, digest, check
from compare_targets import compare


def read(name):
    return json.loads((HERE/name).read_text())


def recompute():
    with TemporaryDirectory() as tmp:
        t=Path(tmp)
        def run(name,*args):
            subprocess.run([sys.executable,'-B','-E','-s',HERE/name,*map(str,args)],cwd=t,
                           stdout=subprocess.DEVNULL,check=True)
        for k in ('polys.json','reduction.json'):
            shutil.copyfile(HERE/k,t/k)
        run('circle.py','--out',t)
        run('count/wind.py','--polys',t/'polys.json','--out',t/'count')
        run('closure/certify.py','--gains',t/'gains.json','--upstream',SPECTRAL,'--out',t/'closure')
        (t/'control').mkdir()
        run('control/compare.py','--polys',t/'polys.json','--control',HERE/'control',
            '--reduction',t/'reduction.json','--out',t/'control/comparison.json')
        for k in ('circle.json','gains.json','count/certificate.json',
                  'closure/certificate.json','control/comparison.json'):
            check(digest(t/k)==digest(HERE/k),'rational check changed '+k)


def summary():
    receipt=read('receipt.json')
    rec=read('reduction.json')
    upstream=receipt['upstream']
    check(receipt['sources']=={k:digest(HERE/k) for k in SOURCES},'gain source hashes')
    check(receipt['inputs']=={k:digest(ROOT/k) for k in (RAW,ANCHOR)},'raw inputs')
    check(receipt['regenerated']=={k:digest(HERE/k) for k in RECORDS} and not receipt['differences'],
          'rebuild hashes')
    check(all(upstream[k]==digest(SPECTRAL/k) for k in UPSTREAM[:-1]),'upstream records')
    gram=json.loads((SPECTRAL/'gram/certificate.json').read_text())
    check(rec['blocks']==gram['blocks_sha256']==upstream['gram/blocks.bin']==read('control/certificate.json')['blocks']
          and rec['anchor']==receipt['inputs'][ANCHOR] and gram['reference']==rec['reference'],'gram data')
    full=read('upstream.json')
    check(not full['differences'] and full['inputs'][RAW]==receipt['inputs'][RAW]
          and all(full['regenerated'][k]==upstream[k] for k in UPSTREAM[:-1]),'raw rebuild')
    for group in ['sources','regenerated']:
        check(all(v==digest(SPECTRAL/k) for k,v in full[group].items()),'upstream '+group)
    circle=read('circle.json')
    n=read('count/certificate.json')
    marks=[circle['D_mark']]+[row['mark'] for row in circle['channels']]
    check(len(marks)==7,'channel count')
    for m in marks:
        z=m['bernstein']
        check(len(z)==20 and min(z)>0 and m['pieces']==1 and
              F(m['lower'])==F(min(z),m['scale']),'Bernstein certificate')
    check(F(circle['minimum'])>F('1300.434826963502') and F(circle['deflated'])>F('1300.3886039123917'),
          'denominator')
    check(n['winding']['outside']==n['model']['schur']['outside']==3 and
          n['winding']['inside']==n['model']['schur']['inside']==78,'count')
    g=read('gains.json')
    for j,x in enumerate(g['observation']+sum(g['endpoint'],[])):
        t=rec['forward']['shifts_112'][j]
        check(F(x)>0 and F(x)**2>=F(t,1<<112)>0,'positive eigenvalue witness')
    x=read('closure/certificate.json')
    check(x['inputs']['gains']==digest(HERE/'gains.json') and
          x['inputs']['high']==upstream['high/certificate.json'] and
          x['inputs']['time']==upstream['time/certificate.json'],'closure inputs')
    checks=read('targets.json')
    check(len(checks['strict_margins'])==34 and min(map(F,checks['strict_margins'].values()))>0,
          'post-run margins')
    quantitative={}
    for mode in ('published','fresh','signed'):
        v=x[mode]
        q=v['contour']
        f=v['forward']
        e=v['growing']
        check(F(q['feedback'])<1 and F(f['feedback'])<1,'contraction')
        quantitative[mode]=dict(feedback=q['feedback'],forward=f['feedback'],resolvent=q['resolvent'],
              interior_prefactor=q['interior'],multiplier=[e['mu_lower'],e['mu_upper']],
              gamma=[e['gamma_lower'],e['gamma_upper']],complement_prefactor=e['sharp_complement'],
              complement_rate=e['perron'],full_power_prefactor=e['sharp_full_power'])
    return dict(status='PASS_CONDITIONAL',scope='Stage 2B gains, exterior count and continuum scalar bounds',
          assumptions=['RT correction theorem, scale, parity and fixed-clock identification',
                       'source and finite-panel enclosures from spectral-reconstruction',
                       'continuum mapping properties and trace identities',
                       'trial residual and normalization for the growing-line bounds',
                       'Python integer and rational arithmetic, FLINT and Arb, serialization and host'],
          sha256={k:digest(HERE/k) for k in ('receipt.json','upstream.json','compare_targets.py',
                                           'targets.json','rebuild.py','verify.py')},
          bands=[[0,48],[49,64],[65,80]],columns=['bulk','trace'],
          twisted=g['twisted'],causal=g['causal'],observation=g['observation'],endpoint=g['endpoint'],
          denominator_lower=circle['minimum'],interpolation_lower=circle['deflated'],
          count=dict(interior=78,exterior=3,reciprocal_winding=n['winding']['outside']),
          control=read('control/comparison.json'),scalar=quantitative)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--prior',type=Path,help='optional comparison with earlier finite.json')
    args=p.parse_args()
    check(summary()==read('certificate.json'),'summary')
    recompute()
    if args.prior:
        check(compare(HERE,args.prior)==read('targets.json'),'published margin mismatch')
    print('PASS_CONDITIONAL hashes, Bernstein coefficients, winding, cyclic comparisons and spectral closure')
