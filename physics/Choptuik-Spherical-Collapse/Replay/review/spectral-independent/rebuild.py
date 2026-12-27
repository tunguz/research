"""Build in a fresh tree containing only the independent code and defining data."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
TRIAL=HERE.parent/'trial-independent'
SCRIPTS=('high.py','spatial.py','strip.py','temporal.py','evolution.py','finite.py','close.py')
AUX=('phase.py','chart.py','boxes.py','transport.py','defects.py','normalization.py','verify.py','anchor.json')
INPUTS=('output/verification/inputs/rt/RefAplusB.dat.xz',
        'plan/centre_cone/results/bondi_stage4_refined_mode.json')

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def run(out,workers,archive=None):
    out=out.resolve()
    if workers<3:
        raise ValueError('choose at least three worker slots')
    out.mkdir(parents=True,exist_ok=False)
    trial=out/'trial'
    with tempfile.TemporaryDirectory(dir=out) as fresh:
        root=Path(fresh)
        paths=[HERE/k for k in SCRIPTS]+[TRIAL/k for k in AUX]+[ROOT/k for k in INPUTS]
        ids={}
        for path in paths:
            rel=path.relative_to(ROOT)
            dst=root/rel
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(path,dst)
            ids[str(rel)]=digest(dst)
        ids[str(Path(__file__).resolve().relative_to(ROOT))]=digest(Path(__file__).resolve())
        source=root/'review/spectral-independent'
        previous=root/'review/trial-independent'
        scratch=root/'tmp/spectral-independent'
        if archive is None:
            base=Path('tmp/stage4-shape/lin')
            for j in range(-2,3):
                (root/base/str(j)).mkdir(parents=True,exist_ok=True)
                for i in range(129):
                    p=base/str(j)/f'{i:03d}.gz'
                    shutil.copyfile(ROOT/p,root/p)
        def launch(path,*args,save=None):
            print('Running',path.name,flush=True)
            cmd=[sys.executable,'-E','-s','-B',str(path),*map(str,args)]
            if save:
                with save.open('xb') as f:
                    subprocess.run(cmd,cwd=root,stdout=f,check=True)
            else:
                subprocess.run(cmd,cwd=root,check=True)

        def trial_job():
            extra=['--archive',archive.resolve()] if archive else []
            launch(previous/'verify.py','--out',trial,'--workers',max(1,workers//4),*extra)
            launch(previous/'normalization.py',save=trial/'normalization.json')
            for p in ('certificate.json','normalization.json'):
                shutil.copyfile(trial/p,previous/p)

        def finite_job():
            launch(source/'spatial.py','--workers',max(1,workers//2))
            launch(source/'temporal.py')
            launch(source/'evolution.py','--workers',max(1,workers//2))
            shutil.copyfile(scratch/'blocks.json',source/'blocks.json')
            launch(source/'finite.py')

        with ThreadPoolExecutor(3) as pool:
            tasks=[pool.submit(trial_job),pool.submit(finite_job),
                   pool.submit(launch,source/'high.py','--write','--workers',max(1,workers//4))]
            for job in tasks:
                job.result()
        launch(source/'close.py')
        for name in ('high','spatial','temporal','blocks','finite','certificate'):
            f=source/(name+'.json')
            shutil.copyfile(f,out/f.name)
        receipt=dict(code_and_inputs=ids,trial_proposals=json.loads(
            (trial/'certificate.json').read_text())['sha256']['proposal_list'],
            result_sha256=digest(out/'certificate.json'),python=sys.version)
        (out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--out',type=Path,required=True)
    cli.add_argument('--workers',type=int,default=16)
    cli.add_argument('--archive',type=Path)
    opt=cli.parse_args()
    run(opt.out,opt.workers,opt.archive)
