"""Rebuild the periodic exterior estimates and harmonic launch with no ball arithmetic."""
import argparse
from fractions import Fraction as F
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from laurent import require, residuals
from mesh import Q, bound
from comparison import comparison, travel, endpoint, upper, exp_bound

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
PROPOSAL=ROOT/'plan/centre_cone/results/bondi_stage4_periodic_residual.json.gz'
PIN='97ecbc5132ac6cd877acd44eda080a77b168968f36bbf5a6be2f8108220ef7f8'
TRIAL=ROOT/'tmp/turn-reconstruction/all/trial/rays/rays.json'


def write(file,data,indent=None):
    raw=(json.dumps(data,sort_keys=True,indent=indent)+'\n').encode()
    file.write_bytes(raw)
    return sha256(raw).hexdigest()


def scalar_pi():
    def atan(d):
        total=sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(48))
        return total,total+F(1,97*d**97)
    return tuple(8*x+4*y for x,y in zip(atan(3),atan(7),strict=True))


def intervals(ray):
    def decode(key):
        x,e=ray[key]
        require(type(x)==int and type(e)==int and 0<=e<1<<80,'ray units')
        return F(x-e,1<<320),F(x+e,1<<320)
    T,nu=decode('T'),decode('nu')
    require(F('1.72')<T[0]<=T[1]<F('1.723') and F('.168')<nu[0]<=nu[1]<F('.169'),
            'clock range')
    pi=scalar_pi()
    frequency=pi[0]/T[1],pi[1]/T[0]
    return T,nu,pi,frequency


def fields(raw):
    require(len(raw)==5,'periodic arrays')
    for i,field in enumerate(raw[1:]):
        require(len(field)==61 and all(len(r)==69 and all(type(x)==int for x in r)
                for r in field),'Fourier array')
        require(all(not x or (k%2==int(i<2)) for row in field for k,x in enumerate(row)),
                'temporal parity')
    return raw[1:]


def compile_helper(out,gmp=None):
    if not gmp:
        gmp=next((p for p in [ROOT.parent/'h3-ffmpeg',Path('/opt/homebrew/opt/gmp'),
                              Path('/usr/local/opt/gmp')] if (p/'include/gmp.h').exists()),None)
    opts=[]
    if gmp:
        prefix=gmp.resolve()
        opts=['-isystem',str(prefix/'include'),'-L'+str(prefix/'lib'),
              '-Wl,-rpath,'+str(prefix/'lib')]
    exe=(out/'multiply').resolve()
    subprocess.run(['clang++','-std=c++17','-O3','-Wall','-Wextra',*opts,HERE/'multiply.cpp',
                    '-lgmp','-o',exe],check=True)
    return exe


def residual_gates(report):
    bounds=list(map(F,report['residual']))
    limits=['4.186e-14','8.686e-12','4.851e-12','3.629e-12']
    require(all(0<=x<F(u) for x,u in zip(bounds,limits,strict=True)),'residual thresholds')
    r0,r1=upper('8.686e-12'),upper('3.629e-12')
    require(F('.26958')-F('1.1e-6')-F('2e-14')>F('.25') and
            F('.25')/exp_bound(8*F('1.51'))>8*F(r0,Q) and
            (1-F('2e-14'))/exp_bound(8)>8*F(r0,Q),'trial positivity')
    return r0,r1


def run(out,trial=TRIAL,gmp=None,nr=4096,nt=1024,panels=16384):
    require(out.resolve()!=HERE,'use scratch output')
    out.mkdir(parents=True,exist_ok=True)
    data=PROPOSAL.read_bytes()
    require(sha256(data).hexdigest()==PIN,'periodic polynomial identity')
    raw=fields(json.loads(gzip.decompress(data)))
    raybytes=trial.read_bytes()
    ray=json.loads(raybytes)
    T,nu,pi,frequency=intervals(ray)
    clock=travel(T,nu,pi)
    exe=compile_helper(out,gmp)
    norm=residuals(exe,raw,frequency)
    r0,r1=residual_gates(norm)
    print('all four Laurent residuals accepted',flush=True)
    values,mesh=bound(raw,nr,nt)
    mesh['cells_sha256']=write(out/'cells.json',values)
    print('uniform phase and radial range',nr,nt,flush=True)
    report={}
    for key,start in [('baseline','6e-6'),('narrow','4.8e-6')]:
        transfer,cells=comparison(values,panels,r0,r1,start)
        transfer['panels_sha256']=write(out/(key+'.json'),cells)
        launch=endpoint(raw,frequency,transfer)
        print(key,[v/Q for v in transfer['end']],{k:v/Q for k,v in launch.items()},flush=True)
        limits=dict(harmonic='.002524',harmonic_slope='.004603',
                    Q_abs='.002824',incident_defect='.000300',energy='.000172')
        if key=='narrow':
            limits.update(Q_abs='.002770',incident_defect='.000246',energy='.000159')
        for k,value in limits.items():
            require(launch[k]<Q*F(value),'refined '+k)
        report[key]=dict(transfer=transfer,launch=launch,strict_upper=limits)
    report.update(status='PASS_PERIODIC_GIVEN_EDGE',denominator=Q,
        T_320=ray['T'],nu_320=ray['nu'],clock=clock,mesh=mesh,norm=norm,
        inputs=dict(periodic=PIN,trial=sha256(raybytes).hexdigest()),
        sources={k:sha256((HERE/k).read_bytes()).hexdigest() for k in
                 ('laurent.py','mesh.py','comparison.py','verify.py','multiply.cpp')},
        hypotheses=['Regular solution and divided barrier to s=iT for i>=40',
          'RT clock, parity and backward foot identity',
          'Uniform face mismatch below 2e-14 for Q, q, k, a',
          'Matched edge tolerances (1.7e-7, 8.5e-8, 1.1e-6) in Q, q, k',
          '.26958<k_b<.50332, |Q_b|<=.202, |q_b|<=.340',
          'Correct Python, GMP, C++ compiler and bounded signed NumPy operations'])
    write(out/'certificate.json',report,2)
    print(report['status'])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--trial',type=Path,default=TRIAL)
    p.add_argument('--gmp',type=Path)
    p.add_argument('--nr',type=int,default=4096)
    p.add_argument('--nt',type=int,default=1024)
    p.add_argument('--panels',type=int,default=16384)
    run(**vars(p.parse_args()))
