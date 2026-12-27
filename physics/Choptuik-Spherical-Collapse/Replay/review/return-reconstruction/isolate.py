"""Rebuild in a minimal source tree, without copies of any proof outputs or pins."""
from hashlib import file_digest
from pathlib import Path
import argparse
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
RAW=['output/verification/inputs/rt/RefAplusB.dat.xz',
     'plan/centre_cone/results/bondi_stage4_refined_mode.json']
SHARED=['review/trial-reconstruction/rays/build.py',
        'review/turn-reconstruction/boundary/coefficients.py',
        'review/turn-reconstruction/boundary/fixed.py']
SOURCES=['rebuild.py','grid.py','bounds.hpp','interval.hpp','rays.hpp','slabs.cpp',
         'algebra/verify.py','algebra/laurent.py','axis/verify.py','time/verify.py','time/audit.py']
CONTROLS=['axis/cross.py','test_grid.py','probe.cpp','axis/test_axis.py',
          'time/test_time.py','algebra/test_algebra.py']


def digest(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def run(work,jobs):
    work=work.resolve()
    top=work/'tree'
    top.mkdir(parents=True,exist_ok=False)
    out=work/'output'
    sources=[ROOT/k for k in RAW+SHARED]+[HERE/k for k in SOURCES+CONTROLS]
    for src in sources:
        target=top/src.relative_to(ROOT)
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,target)
    exe=top/HERE.relative_to(ROOT)/'rebuild.py'
    subprocess.run([sys.executable,'-B','-E','-S',exe,'--out',out,
                    '--jobs',str(jobs),'--controls'],check=True,cwd=top)
    for src in sources:
        if digest(src)!=digest(top/src.relative_to(ROOT)):
            raise ValueError('source mismatch '+str(src))
    for receipt,file in [('axis/certificate.json','axis/certificate.json'),
                         ('algebra/certificate.json','algebra/certificate.json'),
                         ('time/certificate.json','full/time/certificate.json'),
                         ('time/check.json','check/time/certificate.json'),
                         ('certificate.json','certificate.json')]:
        if digest(HERE/receipt)!=digest(out/file):
            raise ValueError('pin mismatch '+receipt)
    print('PASS isolated tree with',len(sources),'files, five byte-identical reports')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=16)
    run(**vars(p.parse_args()))
