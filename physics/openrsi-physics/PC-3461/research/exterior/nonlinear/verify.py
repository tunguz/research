"""Run the numerical checks from this directory, with Python assertions on."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent


def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--solve',action='store_true',help='also rerun the two-sided nonlinear solve')
    args.add_argument('--deeper',action='store_true',help='also redo the exploratory continuations')
    args.add_argument('--plot',action='store_true',help='render the plot using Matplotlib')
    options=args.parse_args()
    scripts=['axes_check','gram_check','gram_direct','axes_transfer',
             'shoot_check','shoot_match','shoot_pade']
    if options.solve:
        scripts.append('experiment')
    if options.deeper:
        scripts.append('deeper')
    scripts.append('audit')
    if options.plot:
        scripts.append('plot')
    with TemporaryDirectory() as temp:
        env=dict(os.environ,OPENBLAS_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1',
                 OMP_NUM_THREADS='1',MPLCONFIGDIR=temp)
        for name in scripts:
            print('Running',name,flush=True)
            subprocess.run([sys.executable,'-B',name+'.py'],env=env,cwd=HERE,check=True)
    print('PASS  numerical exterior checks')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
