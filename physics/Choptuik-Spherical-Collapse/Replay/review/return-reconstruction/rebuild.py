"""Fresh two-mesh Stage 3 first-return comparison. Read pins only on --compare."""
from fractions import Fraction as F
import argparse
from pathlib import Path
import subprocess
import sys

from grid import HERE, ROOT, TABLE, PIN, D, check, digest, read, dump

MODE=ROOT/'plan/centre_cone/results/bondi_stage4_refined_mode.json'
FLAGS=['-std=c++20','-O3','-Wall','-Wextra','-ftrapv','-pthread']


def launch(rel,*args):
    subprocess.run([sys.executable,'-E','-B','-S',HERE/rel,*args],check=True)


def verify_files(root,pins):
    for name,h in pins.items():
        check(digest(root/name)==h,'inconsistent '+name)


def verify_reports(out):
    algebra=read(out/'algebra/certificate.json')
    check(algebra['status']=='PASS_RETURN_ALGEBRA' and len(algebra['identities'])==65,'algebra')
    verify_files(HERE/'algebra',algebra['sources'])
    axis=read(out/'axis/certificate.json')
    check(axis['status']=='PASS_TURN_AXIS_GIVEN_RT' and
          axis['inputs']==dict(rt=PIN,trial=digest(MODE)),'axis')
    check(digest(out/'axis/cells.json')==axis['partitions']['sha256'],'partition')
    verify_files(ROOT,axis['source_sha256'])


def mesh(label,nt,nr,out,jobs):
    w=out/label
    axis=out/'axis/certificate.json'
    launch('grid.py','--nt',str(nt),'--nr',str(nr),'--out',w)
    g=read(w/'grid.json')
    check(g['raw_sha256']==PIN and g['synthesis_sha256']==digest(w/'synthesis.bin')
          and (g['nt'],g['nr'],g['scale'])==(nt,nr,D),'mesh')
    with (w/'slabs.json').open('xb') as f:
        subprocess.run([out/'slabs',w/'synthesis.bin',str(jobs)],stdout=f,check=True)
    common=['--slabs',w/'slabs.json','--axis',axis]
    launch('time/verify.py',*common,'--out',w/'time')
    launch('time/audit.py',*common,'--proof',w/'time')
    t=read(w/'time/certificate.json')
    check(t['status']=='PASS_RETURN_GIVEN_SLABS_AND_AXIS' and
          (t['nt'],t['nr'],t['visits']['full'])==(nt,nr,nt+1),'turn')
    check(t['sha256']==dict(axis=digest(axis),slabs=digest(w/'slabs.json'),
          plan=digest(w/'time/plan.json'),trace=digest(w/'time/trace.json'),
          source=digest(HERE/'time/verify.py')),'comparison pins')
    if label=='full':
        check(F(t['inward_lower'])>F('.06976755'),'cone margin')
        for key,e,limits,slope in [
                ('single','9.422e-10',['.002','.28955','27.012','3.629e-5'],'15.45251'),
                ('box','8.135e-10',['.001727','.25','23.322','3.134e-5'],'15.47266'),
                ('4e-10',None,['.000850','.12293','11.468','1.541e-5'],'15.5374'),
                ('1e-10',None,['.000213','.03074','2.867','3.852e-6'],'15.5844')]:
            row=t['enclosures'][key]
            check((not e or F(row['radius'])>=F(e)) and F(row['slope'])>F(slope) and
                  all(0<F(row[name])<F(bound) for name,bound in
                      zip(['W','D','D2','time'],limits,strict=True)),'rounded claim '+key)
    return dict(nt=nt,nr=nr,rectangles=nt*nr,steps=sum(t['visits'].values()),
                grid=g,slabs_sha256=t['sha256']['slabs'],
                inward_lower=t['inward_lower'],time_sha256=digest(w/'time/certificate.json'),
                radii={k:t['enclosures'][k]['radius'] for k in ('single','box')})


def run(out,jobs,compiler,controls,compare):
    out=out.resolve()
    check(1<=jobs<=64,'workers')
    out.mkdir(parents=True,exist_ok=False)
    subprocess.run([compiler,*FLAGS,HERE/'slabs.cpp','-o',out/'slabs'],check=True)
    launch('algebra/verify.py','--out',out/'algebra')
    launch('axis/verify.py','--jobs',str(min(jobs,6)),'--out',out/'axis')
    verify_reports(out)
    results={key:mesh(key,n,m,out,jobs) for key,n,m in
             [('check',2048,1024),('full',16384,8192)]}
    if controls:
        for k in ['algebra','time','axis']:
            launch(k+'/test_'+k+'.py','-v')
        launch('test_grid.py','--work',out,'--compiler',compiler,'-v')
    report=dict(status='PASS_STAGE3_RETURN_GIVEN_RT',meshes=results,
                algebra_sha256=digest(out/'algebra/certificate.json'),
                axis_sha256=digest(out/'axis/certificate.json'),
                inputs={str(f.relative_to(ROOT)):digest(f) for f in [TABLE,MODE]},
                sources={k:digest(HERE/k) for k in ('grid.py','interval.hpp','rays.hpp',
                        'bounds.hpp','slabs.cpp','time/audit.py','rebuild.py')},
                compilation=FLAGS,
                assumptions=['Analytic RT solution with weighted error <= 2^-277 and parities',
                             'Normalized Bondi and optical identities and the hand proofs',
                             'Python integers, C++ signed arithmetic with overflow traps, compiler and input integrity'],
                scope='One core return only. No spectral input or quantitative retention claim.')
    dump(out/'certificate.json',report)
    if compare:
        for pin,file in [('axis/certificate.json','axis/certificate.json'),
                         ('algebra/certificate.json','algebra/certificate.json'),
                         ('time/certificate.json','full/time/certificate.json'),
                         ('time/check.json','check/time/certificate.json'),
                         ('certificate.json','certificate.json')]:
            check(digest(HERE/pin)==digest(out/file),'pin mismatch '+pin)
        print('All five reports match byte for byte.')
    print(report['status'])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=16)
    p.add_argument('--compiler',default='clang++')
    p.add_argument('--controls',action='store_true')
    p.add_argument('--compare',action='store_true')
    run(**vars(p.parse_args()))
