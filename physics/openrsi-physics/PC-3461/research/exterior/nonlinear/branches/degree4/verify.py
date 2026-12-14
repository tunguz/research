"""Replay the degree-four certificates and check the separate numerical experiments."""
import argparse
import csv
from fractions import Fraction
import math
import os
from pathlib import Path
from subprocess import run
import sys

HERE = Path(__file__).resolve().parent


def read(name,n):
    with (HERE/name).open() as stream:
        rows = [{k:float(v) for k,v in r.items()} for r in csv.DictReader(stream)]
    assert len(rows)==n and all(math.isfinite(v) for r in rows for v in r.values())
    return rows


def tests():
    Q=Fraction
    assert (Q("3.848")-Q("3.79"))*9 == Q(".522")
    assert (Q("3.8339")-Q("3.75"))*27/7 > Q(".3236")
    for name,n in [('flux.csv',20),('flux.mean.csv',18)]:
        data=read(name,n)
        for tau in (-6,4):
            vals=[]
            for root in range(3):
                r,=[d for d in data if d['tau']==tau and d['n']==52 and d['root']==root]
                psi=r['bound']+r['kin']-r['spatial']
                assert abs(psi-r['kin']-r['weighted_jump']-r['electric'])<2.e-6
                assert r['electric']>=0 and r['Rlow']>-2
                assert r['kin']>(3.848 if tau==-6 else 3.8339)
                assert psi < (3.79 if tau==-6 else 3.75)
                if name=='flux.mean.csv':
                    assert abs(r['mean_jump'])<2.e-10
                    assert r['ein']<9.e-5 and r['metric']<7.e-12
                    assert (r['c4']>.61 if tau==-6 else r['c4']<-.35)
                vals.append(psi)
            print(name,tau,'weighted outer values',*[round(v,7) for v in vals])
        if name=='flux.csv':
            assert all(abs(r['c4'])<1.e-10 for r in data if r['tau']==0)
    # Compare against slopes computed independently of the Einstein-DeTurck solver.
    data=read("calibration.csv",36)
    for D,expected in [(3,-.085076217540226),(6,-.094754591998683),(7.2,-.095115173730048)]:
        errors=[]
        for n in (22,32,44):
            d={r['tau']:r['trace_P4'] for r in data if r['depth']==D and r['radial']==n}
            assert all(v*t<0 for t,v in d.items())
            small=(d[.1]-d[-.1])/.2
            large=(d[.6]-d[-.6])/1.2
            ext=(36*small-large)/35
            errors.append(abs(ext-expected))
        assert errors[0]>errors[1]>errors[2] and errors[2]<4.e-8
        print('D',D,'extrapolation differences by grid',*[f'{x:.2e}' for x in errors])
    print('PASS  numerical tables, separate from the analytic and interval results')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--solve',action='store_true',help='rerun numerical studies and regenerate saved data')
    args=p.parse_args()
    commands=['response_bound.py','boundary.py','flux.py --exact']
    if args.solve:
        commands+=['tube.py --fit','flux.py','flux.py --mean','calibration.py']
    else:
        commands+=['tube.py']
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1',
             OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
    for cmd in commands:
        print('Running',cmd,flush=True)
        run([sys.executable,'-B',*cmd.split()],cwd=HERE,check=True,env=env)
    tests()


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
