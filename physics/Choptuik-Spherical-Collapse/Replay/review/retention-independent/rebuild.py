"""Rebuild both proofs of the numerical margins from an explicit file list."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
WHERE=HERE.relative_to(ROOT)
SCRIPTS=('algebra.py','axis.py','axis_cross.py','return_bounds.py','propagate.py')
BASE=('review/trial-independent/phase.py','review/spectral-independent/high.py',
      'review/spectral-independent/certificate.json',
      'output/verification/inputs/rt/RefAplusB.dat.xz',
      'plan/centre_cone/results/bondi_stage4_refined_mode.json')
REPORTS=('algebra.json','axis.json','coefficients.json','certificate.json','refinement.json')


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def stage(root):
    files=[Path(p) for p in BASE]+[WHERE/name for name in SCRIPTS]
    for name in files:
        dest=root/name
        dest.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(ROOT/name,dest)
    return {str(name):digest(root/name) for name in files}


def rebuild(root,workers):
    inputs=stage(root)
    folder=root/WHERE

    def call(name,*arguments):
        opts=['-S'] if name=='propagate.py' else []
        print('Running',name,*arguments,flush=True)
        return subprocess.run([sys.executable,'-E','-s','-B',*opts,name,*arguments],
                              check=True,cwd=folder,stdout=subprocess.PIPE).stdout

    with ThreadPoolExecutor(4) as pool:
        aux=[pool.submit(call,name,'--write') for name in ('algebra.py','axis.py')]
        modes=pool.submit(call,'axis_cross.py')
        call('return_bounds.py','--workers',str(workers))
        for job in aux:
            job.result()
        message=modes.result().decode().strip()
    print(message,flush=True)
    call('propagate.py','--write')
    call('return_bounds.py','--workers',str(workers),'--radial','1152','--phases','2560',
         '--bits','176','--output','fine.json')
    fine=call('propagate.py','--coefficients','fine.json')
    (folder/'refinement.json').write_bytes(fine)
    for name in REPORTS:
        if (folder/name).read_bytes()!=(HERE/name).read_bytes():
            raise ArithmeticError('rebuild differs in '+name)
    if any(digest(root/name)!=val for name,val in inputs.items()):
        raise ArithmeticError('an input changed')
    return dict(result='PASS_ISOLATED_BYTE_COMPARISON',driver=digest(HERE/'rebuild.py'),
                inputs=inputs,reports={name:digest(folder/name) for name in REPORTS},
                axis_cross=message,stage2_scope='pinned premise, no Stage 2 rebuild')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--workers',type=int,default=16)
    cli.add_argument('--write',action='store_true',help='save receipt after all comparisons')
    opt=cli.parse_args()
    with TemporaryDirectory(prefix='stage-three-') as temp:
        record=rebuild(Path(temp),opt.workers)
    dest=HERE/'receipt.json'
    raw=json.dumps(record,indent=2)+'\n'
    if opt.write:
        dest.write_text(raw)
    elif raw.encode()!=dest.read_bytes():
        raise ArithmeticError('receipt changed')
    print(raw,end='')
