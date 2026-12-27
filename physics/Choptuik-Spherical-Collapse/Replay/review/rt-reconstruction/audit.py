"""Post-computation comparisons only. No historical programs are invoked."""
import argparse
import json
from pathlib import Path
import platform
import subprocess as sp
import sys
import tempfile

from verify import check, need, load, sha, HERE, FRESH, COMPARISONS


def run(script,*params,out=None):
    cmd=[sys.executable,'-B','-S',HERE/script,*map(str,params)]
    if out:
        with out.open('xb') as f:
            sp.run(cmd,check=True,stdout=f)
    else:
        sp.run(cmd,check=True)


def run_comparisons(base,work,jobs):
    for p in ['finite','exterior','join']:
        (work/p).mkdir()
    run('finite/compare.py','--folder',base/'finite',out=work/'finite/comparison.json')
    run('exterior/compare.py','--workers',jobs,'--output',work/'exterior','--sanitize')
    (work/'exterior/boxes.txt').write_bytes((base/'exterior/boxes.txt').read_bytes())
    run('exterior/controls.py','--workers',jobs,'--from-dir',work/'exterior','--output',work/'exterior')
    run('join/compare_residual.py',HERE.parent/'rt-independent/residual/certificate.json',
        '--join',base/'join/certificate.json',out=work/'join/residual_comparison.json')
    for k in COMPARISONS:
        need((work/k).read_bytes()==(HERE/k).read_bytes(),'archived target comparison',k)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--results',type=Path,required=True,help='separate full rebuild results')
    p.add_argument('--workers',type=int,default=6)
    p.add_argument('--out',type=Path,help='new receipt path')
    args=p.parse_args()
    base=args.results.resolve()
    need(base!=HERE and 0<args.workers<=64,'supply a separate calculation')
    result=check(base)
    for k in FRESH:
        need((base/k).read_bytes()==(HERE/k).read_bytes(),'rebuild differs',k)
    with tempfile.TemporaryDirectory() as tmp:
        run_comparisons(base,Path(tmp),args.workers)
    join=load(base/'join/certificate.json')
    summary=dict(status='PASS_RECONSTRUCTED_STAGE1_OPERATORS',operators=result,
                 scope='Finite candidates, high inputs and inverse norms. The correction assumes residual bounds.',
                 raw_coarse=join['coarse_sha256'],raw_refined_for_gap=join['gap']['refined_sha256'],
                 separate_rebuild_byte_matches=len(FRESH),
                 fresh_files={k:sha((base/k).read_bytes()) for k in FRESH},
                 comparisons={k:sha((HERE/k).read_bytes()) for k in COMPARISONS},
                 source={str(p.relative_to(HERE)):sha(p.read_bytes()) for p in HERE.rglob('*')
                         if p.suffix in ('.py','.cpp')},
                 conditional=join['conditional'])
    print(summary['status'],flush=True)
    if args.out:
        import numpy, scipy
        summary['environment']=dict(platform=platform.platform(),python=platform.python_version(),
                                    numpy=numpy.__version__,scipy=scipy.__version__,
                                    clang=sp.check_output(['clang++','--version'],text=True).splitlines()[0])
        with args.out.open('x') as f:
            json.dump(summary,f,sort_keys=True,indent=2)
            f.write('\n')


if __name__=='__main__':
    main()
