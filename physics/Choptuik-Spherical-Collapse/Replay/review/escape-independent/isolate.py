"""Run the checks in a fresh file tree with only the declared dependencies."""
import argparse,os,sys,shutil,subprocess,json
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256

HOME=Path(__file__).resolve().parent
ROOT=HOME.parents[1]
sys.path.insert(0,str(HOME/'flow'))
from nodes import check,paths
from shape_nodes import path as stencil


def stage(dest):
    pins=json.loads((HOME/'dependencies.json').read_bytes())
    target=dest/'review'/HOME.name
    shutil.copytree(HOME,target,ignore=shutil.ignore_patterns('__pycache__','.pytest_cache'))
    for key,h in pins.items():
        f=ROOT/key
        check(sha256(f.read_bytes()).hexdigest()==h,key)
        (dest/key).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(f,dest/key)
    # Individual proposal links avoid making another copy of several GiB.
    candidates={name for name,_,_,_ in paths()}
    candidates.update(stencil(j,i) for j in range(129) for i in range(-2,3))
    candidates.update(str(Path(x).parents[1]/'cut.json') for x in tuple(candidates)
                      if x.startswith('stage4-late/'))
    check(len(candidates)==95020+645+33,'proposal list')
    for parent in {Path(f).parent for f in candidates}:
        (dest/'tmp'/parent).mkdir(parents=True,exist_ok=True)
    for f in candidates:
        src=ROOT/'tmp'/f
        check(src.is_file(),str(src))
        (dest/'tmp'/f).symlink_to(src)
    print(len(candidates),'proposal links,',len(pins),'upstream files',flush=True)
    return target


def run(opts):
    env=os.environ.copy()
    env.pop('PYTHONPATH',None)
    if 'GMP_PREFIX' in env:env['GMP_PREFIX']=str(Path(env['GMP_PREFIX']).resolve())
    with TemporaryDirectory(dir=ROOT/'tmp',prefix='escape-tree-') as tmp:
        root=Path(tmp)
        here=stage(root)
        def call(*args):
            subprocess.run([sys.executable,'-B',*map(str,args)],cwd=root,env=env,check=True)
        call('-S',here/'verify.py')
        call('-m','pytest','-q','-p','no:cacheprovider',here)
        if opts.rebuild:
            call(here/'rebuild.py',opts.rebuild.resolve(),'--workers',opts.workers)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--rebuild',type=Path,help='also regenerate every enclosure in a new scratch directory')
    ap.add_argument('--workers',type=int,default=16)
    run(ap.parse_args())
