"""Positive comparisons from raw proposals in a new tree, with optional output comparison."""
import argparse
from pathlib import Path
import os,subprocess,sys

HERE=Path(__file__).resolve().parent


def call(script,*args,site=False):
    subprocess.run([sys.executable,'-E','-B',*(() if site else ('-S',)),
                    HERE/script,*args],check=True)


def downstream(w,turn,jobs,gmp):
    call('prices.py','--folder',w/'products','--out',w/'prices.json','--jobs',jobs)
    call('fields.py','--out',w/'ranges','--jobs',str(min(12,int(jobs))))
    call('march.py','--work',w,'--out',w/'sweep','--turn',turn,'--jobs',jobs)
    call('crossing.py','--out',w/'crossing','--jobs',jobs)
    trial=turn/'trial/rays/rays.json'
    call('periodic/verify.py','--trial',trial,'--out',w/'launch',*gmp,site=True)
    call('cylinder/verify.py','--trial',trial,'--out',w/'end')
    call('collect.py','--work',w,'--turn',turn)


def compare(w):
    for fresh,pin in [('certificate.json','certificate.json'),('paths.json','paths.json'),
                      ('crossing/certificate.json','crossing.json'),
                      ('launch/certificate.json','periodic/certificate.json'),
                      ('end/certificate.json','cylinder/certificate.json')]:
        if (w/fresh).read_bytes()!=(HERE/pin).read_bytes():
            raise ValueError('post-run comparison failed at '+fresh)
    print('PASS all five pinned outputs identical')


def run(opts):
    if not 1<=opts.jobs<=64 or sys.byteorder!='little':
        raise ValueError('requires 1 through 64 workers on a little-endian host')
    jobs=str(opts.jobs)
    g=opts.gmp or next((p for p in [HERE.parents[2]/'h3-ffmpeg',Path('/opt/homebrew/opt/gmp'),
                                    Path('/usr/local/opt/gmp')] if (p/'include/gmpxx.h').exists()),None)
    gmp=['--gmp',g.resolve()] if g else []
    w=opts.out.resolve()
    w.mkdir(exist_ok=False,parents=True)
    if opts.turn:
        turn=opts.turn.resolve()
    else:
        turn=w/'turn'
        call('../turn-reconstruction/rebuild.py','--out',turn,'--jobs',jobs,*gmp)
    call('nodes.py','--out',w/'products','--jobs',jobs,*gmp)
    downstream(w,turn,jobs,gmp)
    if opts.controls:
        call('test_proposals.py','--work',w)
        call('test_sweep.py','--work',w,'--turn',turn)
        if gmp:
            os.environ['POSITIVE_GMP_PREFIX']=str(gmp[1])
        call('periodic/test_periodic.py','-v',site=True)
        call('cylinder/test_cylinder.py','-v')
        call('../negative-independent/test_kernel.py','-v')
    if opts.compare:
        compare(w)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--turn',type=Path,help='reuse a complete independent one-turn calculation')
    p.add_argument('--jobs',type=int,default=12)
    p.add_argument('--gmp',type=Path)
    p.add_argument('--compare',action='store_true')
    p.add_argument('--controls',action='store_true')
    run(p.parse_args())
