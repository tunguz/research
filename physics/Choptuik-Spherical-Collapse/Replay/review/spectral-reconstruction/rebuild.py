"""Cold rebuild in a tree containing only the new sources and a copy of the raw table."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TABLE = Path('output/verification/inputs/rt/RefAplusB.dat.xz')
SOURCES = ('rays/rays.py','rays/control.py','high/build.py','high/optics.py','high/radial.py',
           'space/build.py','space/calculus.py','space/optical.py','time/panels.py',
           'time/rational_strip.py','gram/build.py')
RECORDS = ('rays/certificate.json','rays/control.json','high/certificate.json','high/phase.csv',
           'high/hardy.csv','high/profile.json','space/certificate.json','space/knots.jsonl',
           'time/certificate.json','time/rows.json','gram/certificate.json','gram/panels.jsonl')


def digest(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def rebuild(out,jobs,previous):
    if jobs<1:
        raise ValueError('workers')
    out.mkdir(parents=True,exist_ok=False)
    cold = out/'isolated'
    src = cold/HERE.relative_to(ROOT)
    for name in SOURCES:
        (src/name).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(HERE/name,src/name)
    (cold/TABLE).parent.mkdir(parents=True)
    shutil.copyfile(ROOT/TABLE,cold/TABLE)

    def run(script,*args):
        print(script,flush=True)
        subprocess.run([sys.executable,'-E','-s','-B',script,*map(str,args)],cwd=cold,check=True)

    run(src/'rays/rays.py','--out',out/'rays','--jobs',min(jobs,6))
    run(src/'rays/control.py','--out',out/'rays')
    run(src/'space/build.py','--rays',out/'rays','--out',out/'space','--jobs',jobs)
    run(src/'time/panels.py','--out',out/'time','--spatial',out/'space')
    run(src/'high/build.py','--out',out/'high','--jobs',jobs)
    run(src/'gram/build.py','--temporal',out/'time/temporal.npy','--out',out/'gram','--jobs',jobs)
    receipt = dict(inputs={str(TABLE):digest(cold/TABLE)},sources={f:digest(src/f) for f in SOURCES},
                   regenerated={f:digest(out/f) for f in RECORDS})
    # All earlier packets and published receipts are outside the production tree.
    if previous is not None:
        run(HERE/'compare_samples.py','--space',out/'space','--time',out/'time',
            '--previous',previous,'--out',out/'transfer.json')
        run(HERE/'compare_blocks.py','--gram',out/'gram','--previous',previous/'blocks.bin',
            '--out',out/'block_transfer.json')
        for report in ('transfer.json','block_transfer.json'):
            receipt['regenerated'][report] = digest(out/report)
    mismatch=[f for f,d in receipt['regenerated'].items() if digest(HERE/f)!=d]
    receipt['differences']=mismatch
    (out/'receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    if mismatch:
        raise ValueError(('changed records',mismatch))
    print('PASS_CONDITIONAL fresh reconstruction and exact record comparison')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=12)
    p.add_argument('--previous',type=Path,help='Optional post-run comparison directory')
    args=p.parse_args()
    rebuild(args.out.resolve(),args.jobs,args.previous.resolve() if args.previous else None)
