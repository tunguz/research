"""Regenerate every numerical component in a new directory. Compare only after acceptance."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import transport_bridge

HERE=Path(__file__).resolve().parent
TRIAL=HERE.parent/'trial-reconstruction'


def compare(out):
    for k in ['flow/flow.json','trial/certificate.json','window/certificate.json',
              'boundary/certificate.json','templates/certificate.json','templates/pins.json',
              'profiles.json','moving.json','induction.json','handoff.json','certificate.json']:
        issued={'flow/flow.json':HERE/'flow.json','trial/certificate.json':TRIAL/'certificate.json'}
        if (out/k).read_bytes()!=issued.get(k,HERE/k).read_bytes():
            raise ValueError('pinned comparison differs at '+k)
    print('PASS identical to all pinned outputs')


def run(out,jobs,gmp,match):
    if jobs<1 or sys.byteorder!='little':
        raise ValueError('positive jobs and little-endian host required')
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    if not gmp:
        gmp=next((p for p in (HERE.parents[2]/'h3-ffmpeg',Path('/opt/homebrew/opt/gmp'),
                              Path('/usr/local/opt/gmp')) if (p/'include/gmpxx.h').exists()),None)
    def call(path,target=out,*args,site=False):
        subprocess.run([sys.executable,'-E','-B',*(() if site else ('-S',)),HERE/path,
                        '--out',target,*args],check=True)
    def rebuild_flow():
        call('flow.py',out/'flow','--jobs',str(jobs),*(['--gmp',gmp] if gmp else []))
    with ThreadPoolExecutor(1) as pool:
        flow=pool.submit(rebuild_flow)
        call(TRIAL/'verify.py',out/'trial','--jobs',str(jobs))
        call('window/build.py',out/'window','--chart',out/'trial/chart.json')
        call('boundary/verify.py',out/'boundary','--trial',out/'trial','--jobs',str(jobs))
        call('templates/build.py',out/'templates','--trial',out/'trial/rays/rays.json',
             '--jobs',str(min(jobs,3)),*(['--prefix',gmp] if gmp else []))
        transport_bridge.build(out/'trial',jobs)
        flow.result()
    call('profiles.py',site=True)
    call('moving.py',site=True)
    call('chain.py')
    if match:
        compare(out)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=12)
    p.add_argument('--gmp',type=Path)
    p.add_argument('--compare',action='store_true')
    opts=p.parse_args()
    run(opts.out,opts.jobs,opts.gmp,opts.compare)
