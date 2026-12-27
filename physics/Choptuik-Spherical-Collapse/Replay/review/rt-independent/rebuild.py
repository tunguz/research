"""Rebuild the RT proof in an empty tree using two numerical inputs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,os,sys,shutil,subprocess,lzma,json,time
from hashlib import sha256

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
TABLES=['output/verification/inputs/rt/'+s for s in ['RefA.dat','RefAplusB.dat.xz']]
CODE=['inverse/'+p for p in ['matrix.cpp','matrix.py','dot.cpp','check.py','propose.py','fresh.py']]
CODE+=['residual/res.cpp','residual/proof.py','exterior/proof.py','exterior/box.cpp',
       'geometry/echo.py','geometry/tensors.py','geometry/verify_geometry.py']
OUTPUTS=['inverse/certificate.json','inverse/sharp.xz','inverse/primary.xz',
         'residual/certificate.json','exterior/certificate.json','exterior/leaves.json','geometry/certificate.json']

def check(test,s):
    if not test:raise RuntimeError(s)

def stage(root):
    for f in TABLES+['review/rt-independent/'+p for p in CODE]:
        (root/f).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/f,root/f)
    return root/'review/rt-independent'

def rebuild(root,workers):
    start=time.monotonic()
    env=os.environ.copy()
    env.pop('PYTHONPATH',None)
    if 'GMP_PREFIX' in env:env['GMP_PREFIX']=str(Path(env['GMP_PREFIX']).resolve())
    env['TMPDIR']=str(root.resolve())
    work=stage(root)
    def call(f,*args,stdlib=False):
        print(f,round(time.monotonic()-start,2),flush=True)
        subprocess.run([sys.executable,'-B',*(['-S'] if stdlib else []),str(work/f),*map(str,args)],
                       env=env,check=True,cwd=root)
    call('inverse/fresh.py','--workers',workers,'--write')
    call('residual/proof.py','--workers',min(workers,16),'--write',stdlib=True)
    call('exterior/proof.py','--workers',min(workers,10),'--write',stdlib=True)
    call('geometry/verify_geometry.py','--write')
    # Only now add the scalar checker and compare against the earlier run.
    shutil.copyfile(HERE/'verify.py',work/'verify.py')
    call('verify.py','--write',stdlib=True)
    for rel in OUTPUTS+['certificate.json']:
        decode=lzma.decompress if rel.endswith('.xz') else bytes
        check(decode((HERE/rel).read_bytes())==decode((work/rel).read_bytes()),'reproduction differs '+rel)
    print('PASS_ISOLATED_RT_REBUILD',round(time.monotonic()-start,2),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,default=20)
    parser.add_argument('--tree',type=Path,help='keep staged sources and fresh reports in this new directory')
    args=parser.parse_args()
    if args.tree:
        args.tree.mkdir(parents=True,exist_ok=False)
        rebuild(args.tree.resolve(),args.workers)
    else:
        with TemporaryDirectory(prefix='isolated-rt-') as directory:
            rebuild(Path(directory),args.workers)
