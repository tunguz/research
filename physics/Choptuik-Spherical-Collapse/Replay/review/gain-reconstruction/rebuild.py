"""Rebuild the gain proof. No earlier spectral checker, trajectory or contour samples."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import file_digest
from pathlib import Path
import json
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
SPECTRAL=HERE.parent/'spectral-reconstruction'
RAW='output/verification/inputs/rt/RefAplusB.dat.xz'
ANCHOR='review/trial-independent/anchor.json'
SOURCES=('basis.py','reduce_blocks.py','polynomials.py','circle.py','count/wind.py',
         'control/cyclic.py','control/compare.py','closure/enclose.py','closure/certify.py')
RECORDS=('reduction.json','polys.json','circle.json','gains.json','count/certificate.json',
         'control/rows.json','control/certificate.json','control/comparison.json','closure/certificate.json')
UPSTREAM=('high/certificate.json','time/certificate.json','gram/certificate.json','gram/blocks.bin')


def digest(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def check(c,m):
    if not c:
        raise ValueError(m)


def inputs(top):
    hashes={k:digest(top/k) for k in UPSTREAM}
    gram=json.loads((top/'gram/certificate.json').read_text())
    time=json.loads((top/'time/certificate.json').read_text())
    high=json.loads((top/'high/certificate.json').read_text())
    check(gram['blocks_sha256']==hashes['gram/blocks.bin'] and gram['blocks']==256 and
          gram['fixed']==192 and gram['panels']==2048,'block stream')
    check(gram['temporal_sha256']==time['temporal_sha256'] and
          high['reference_sha256']==time['strip']['input_sha256']==gram['reference'],'shared inputs')
    return hashes


def rebuild(out,jobs,upstream):
    check(jobs>=1,'workers')
    out.mkdir(parents=True,exist_ok=False)
    if upstream is None:
        upstream=out/'from-table'
        subprocess.run([sys.executable,'-E','-s','-B',SPECTRAL/'rebuild.py','--out',upstream,
                        '--jobs',str(jobs)],check=True,cwd=ROOT)
    isolated=out/'isolated'
    source=isolated/HERE.relative_to(ROOT)
    results=out/'results'
    for f in SOURCES:
        (source/f).parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(HERE/f,source/f)
    for k in (RAW,ANCHOR):
        (isolated/k).parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(ROOT/k,isolated/k)
    top=isolated/'data'
    for k in UPSTREAM:
        (top/k).parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(upstream/k,top/k)
    initial=inputs(top)
    blocks=top/'gram/blocks.bin'

    def run(name,*args):
        print('Computing',name,flush=True)
        subprocess.run([sys.executable,'-E','-s','-B',source/name,*map(str,args)],
                       check=True,cwd=isolated)

    def main_path():
        run('reduce_blocks.py','--blocks',blocks,'--out',results,'--jobs',min(jobs,2))
        run('polynomials.py','--out',results)
        run('circle.py','--out',results)
        run('count/wind.py','--polys',results/'polys.json','--out',results/'count')
        run('closure/certify.py','--gains',results/'gains.json','--upstream',top,
            '--out',results/'closure')

    def cyclic():
        run('control/cyclic.py','--blocks',blocks,'--out',out/'direct',
            '--jobs',min(12,max(jobs-2,1)))

    if jobs<3:
        main_path()
        cyclic()
    else:
        with ThreadPoolExecutor(2) as pool:
            tasks=[pool.submit(fn) for fn in (main_path,cyclic)]
            for t in tasks:
                t.result()
    (out/'direct').rename(results/'control')
    run('control/compare.py','--control',results/'control','--polys',results/'polys.json',
        '--reduction',results/'reduction.json','--out',results/'control/comparison.json')
    check(inputs(top)==initial,'changed upstream')
    receipt=dict(sources={k:digest(source/k) for k in SOURCES},
                 inputs={k:digest(isolated/k) for k in (RAW,ANCHOR)},upstream=initial,
                 regenerated={k:digest(results/k) for k in RECORDS})
    changed=[k for k,v in receipt['regenerated'].items() if v!=digest(HERE/k)]
    changed.extend(k for k in UPSTREAM[:-1] if initial[k]!=digest(SPECTRAL/k))
    receipt['differences']=changed
    (out/'receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    check(not changed,('changed records',changed))
    print('PASS_CONDITIONAL fresh gain, root count, cyclic checks and scalar transfer')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--upstream',type=Path,help='existing spectral-reconstruction output directory')
    p.add_argument('--jobs',type=int,default=12)
    args=p.parse_args()
    rebuild(args.out.resolve(),args.jobs,args.upstream.resolve() if args.upstream else None)
