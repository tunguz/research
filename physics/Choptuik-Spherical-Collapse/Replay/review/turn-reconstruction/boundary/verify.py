"""Reconstruct all-phase background, edge, clock, collar, taper and mass."""
import argparse
from pathlib import Path
import subprocess
import sys
import json
from fractions import Fraction as F

from coefficients import rt, encode_grid, ROOT, HERE, check
from fixed import A,Box
from taper import read_trial, digest, taper
import edges

KEYS=('n','f','fy','fyy','fyyy','radius','G','by','S','time','b','clock_inverse')
CAPS=dict(f='13',fy='445',fyy='18000',fyyy='1210000',n='3.84',G='1.65',by='1.6',S='5.19',
          radius='134',time='168',invJ='3',alpha='.028',beta='.014',difference='.015',
          tau_low='.513137',tau_high='.513141')
OPTIONS=['-std=c++20','-O3','-Wall','-Wextra','-fsanitize=signed-integer-overflow',
         '-fno-sanitize-recover=all']


def check_mesh(d,nt,nr):
    check(d['grid']==[nt,nr] and d['denominator']==1<<34,'mesh geometry')
    scale=d['denominator']
    check(3*d['J_floor']>scale,'inverse Jacobian')
    for name,x in zip(KEYS,d['upper'],strict=True):
        if name=='b':
            check(x==scale,'normalization')
        elif name=='clock_inverse':
            check(0<x and F(x,scale)*F('.24709')<1,'clock lower')
        else:
            check(0<x<F(CAPS[name])*scale,'physical '+name)


def run(out,trial,jobs,nt,nr,compiler):
    check(jobs>=1 and sys.byteorder=='little','system or jobs')
    out.mkdir(parents=True,exist_ok=True)
    check(out.resolve()!=HERE,'use a separate scratch directory')
    subprocess.run([compiler,*OPTIONS,str(HERE/'mesh.cpp'),'-o',str(out/'mesh')],check=True)
    encode_grid(out,nr,nt)
    result=subprocess.run([str(out/'mesh'),str(out/'synthesis.bin')],check=True,capture_output=True)
    mesh=json.loads(result.stdout)
    check_mesh(mesh,nt,nr)
    mesh['order']=KEYS
    mesh['coefficients']=json.loads((out/'coefficients.json').read_bytes())
    mesh['grid_sha256']=digest(out/'synthesis.bin')
    print('PASS all phases',mesh['grid'],flush=True)
    params,jets,magnitudes=read_trial(trial)
    _,fields=rt.read()
    face=edges.run(fields,params,jobs)
    print('PASS face and metric strips',face['phase_cells'],flush=True)
    final=taper(fields,jets,magnitudes,face)
    report=dict(status='PASS_BOUNDARY_GIVEN_RT',caps=CAPS,mesh=mesh,edge=face,taper=final,
                scalar_denominator=A,inputs=dict(rt=rt.PIN,periodic=edges.PIN,
                trial_certificate=digest(trial/'certificate.json')),
                flags=OPTIONS,source_sha256={f:digest(HERE/f) for f in
                        ['coefficients.py','mesh.cpp','fixed.py','edges.py','taper.py','verify.py']},
                assumptions=['RT weighted correction, gauge, parities, physical chart identities',
                             'single-phase trial reconstruction',
                             'matched edge errors only for the nonlinear strip conclusion'])
    (out/'certificate.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
    print(report['status'])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--trial',type=Path,default=ROOT/'tmp/turn-reconstruction/trial')
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--nt',type=int,default=2048)
    p.add_argument('--nr',type=int,default=1024)
    p.add_argument('--compiler',default='clang++')
    run(**vars(p.parse_args()))
