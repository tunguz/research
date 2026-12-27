"""Arb-free reset proposal theorem using only raw stencils and a clock interval."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from angular import angular_bounds,refits,N
from engine import composition,residual
from jets import prepare_jet,S,up
from raw import CAP,ROOT,TRIAL,WINDOW,prepare,time_window,write,check

HERE=Path(__file__).resolve().parent
SPAN=820
RAW_PIN='edc6a275ba9b87ee3c241546fb1639c8c8a3227822a68d3246917539baf75367'


def compile_kernel(out,prefix=None):
    if not prefix:
        prefix=os.environ.get('GMP_PREFIX')
    if not prefix:
        prefix=next((p for p in (ROOT.parent/'h3-ffmpeg',Path('/opt/homebrew/opt/gmp'),
                                 Path('/usr/local/opt/gmp'))
                     if (p/'include/gmpxx.h').exists()),None)
    cmd=[os.environ.get('CXX','c++'),'-std=c++17','-O3']
    if prefix:
        p=Path(prefix).resolve()
        cmd.extend(['-isystem',str(p/'include'),'-L'+str(p/'lib'),'-Wl,-rpath,'+str(p/'lib')])
    cmd.extend([str(HERE/'kernel.cpp'),'-lgmpxx','-lgmp','-o',str(out/'kernel')])
    subprocess.run(cmd,check=True)


def convert(key,items):
    # Round upwards in units 2^-230 and return coefficients of physical |r|.
    if key!='predecessor':
        return [str(F(up(sum(items)*S),S))]
    return [str(F(up(S*x/F('3.63e-6')**j),S)) for j,x in enumerate(items)]


def one(args):
    key,data,knots,TC,out,span,n=args
    K=10 if key=='predecessor' else 14
    lo,hi=time_window(data['a'],key)
    wlo,whi=WINDOW[key]
    pad=F('1e-7') if key=='predecessor' else F('9e-6')
    check(wlo+pad<lo<=hi<whi-pad,key+' proposed time')
    jet=prepare_jet(key,data,TC,K)
    q,fees=composition(jet,span,out/'kernel')
    h,e=residual(jet,q,fees)
    w,o=angular_bounds(key,jet,knots,h,e,n)
    clock=jet['clock']
    if key=='predecessor':
        check(sum(w)<F('6.6e-13')*S and sum(clock)<F('5e-46'),'predecessor')
    else:
        check(sum(w)<F('1.04e-23')*S and sum(clock)<F('1.43e-20'),'final')
    result=dict(wave=convert(key,[F(x,S) for x in w]),
                unweighted=convert(key,[F(x,S) for x in o]),
                clock=convert(key,clock),
                time_bounds=list(map(str,[lo,hi])),window=list(map(str,[wlo,whi])),
                Z_error=jet['zr'],H_error=e,
                composition_error=[up(x,S*S) for x in fees],
                residual_sha256=write(out/(key+'.json'),h))
    print(key,'weighted upper',sum(w)/S,'clock upper',float(sum(clock)),flush=True)
    return key,result


def run(out,trial,jobs=3,prefix=None,span=SPAN,grid=N):
    out.mkdir(exist_ok=True,parents=True)
    data,inputs,knots,cuts,T=prepare(out,trial)
    h=sha256(json.dumps({k:v for k,v in inputs.items() if k!='data.json'},
                        sort_keys=True,separators=(',',':')).encode()).hexdigest()
    check(h==RAW_PIN,'input digest')
    check(span>=256 and span<=2048 and grid>=2048 and 1<=jobs<=3,'ranges')
    g,caps=refits(cuts)
    compile_kernel(out,prefix)
    tasks=[(k,data[k],knots,T,out,span,grid) for k in CAP]
    if jobs==1:
        bounds=dict(map(one,tasks))
    else:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            bounds=dict(pool.map(one,tasks))
    bounds.update(dict(status='PASS_GIVEN_CLOCK',clock_320=T,denominator=S,
                       grid=grid,span=span,raw_sha256=h,data_sha256=inputs['data.json'],
                       cardinal=str(g),refits=list(map(str,caps))))
    (out/'certificate.json').write_text(json.dumps(bounds,sort_keys=True,indent=2)+'\n')
    print('PASS_GIVEN_CLOCK',out/'certificate.json')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--trial',type=Path,default=TRIAL)
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--prefix',type=Path)
    p.add_argument('--span',type=int,default=SPAN)
    p.add_argument('--grid',type=int,default=N)
    run(**vars(p.parse_args()))
