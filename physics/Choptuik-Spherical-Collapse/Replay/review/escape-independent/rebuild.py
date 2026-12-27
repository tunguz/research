"""Fresh independent Stage 4 calculations. The output directory must be new."""
from pathlib import Path
import argparse,os,sys,subprocess,json,shutil
from hashlib import sha256

HOME=Path(__file__).resolve().parent
FLOW=HOME/'flow'


def same(a,b):
    if a.read_bytes()!=b.read_bytes():
        raise ValueError(f'{a} differs from {b}')


def run(opts):
    dest=opts.scratch.resolve()
    dest.mkdir(parents=True,exist_ok=False)
    def call(file,*args):
        print(file,*args,flush=True)
        cmd=[sys.executable,'-B']
        if file.startswith('flow/'):cmd+=['-S']
        subprocess.run([*cmd,str(HOME/(file+'.py')),*map(str,args)],check=True)
    def flow(step,*args):call('flow/'+step,*args)
    workers=['--workers',opts.workers]
    call('trapping/faces')
    if opts.reuse_products:
        pins=json.loads((FLOW/'receipt.json').read_bytes())['sha256']
        for p in ['build1/nodes.ndjson','build1/digest.json','extend/extension.ndjson',
                  'extend/plaunch.json','extend/mlaunch.json','stencil.ndjson']:
            f=opts.reuse_products/p
            if p in pins and sha256(f.read_bytes()).hexdigest()!=pins[p]:
                raise ValueError('failed product authentication '+p)
            (dest/p).parent.mkdir(exist_ok=True)
            shutil.copyfile(f,dest/p)
    else:
        flow('nodes',dest/'build1',*workers)
        flow('everywhere',dest/'extend',*workers)
        flow('shape_nodes',dest,*workers)
    flow('prices',dest/'build1/nodes.ndjson',dest/'extend/extension.ndjson',dest/'cost.json')
    flow('shape',dest)
    flow('solve',dest,'compile')
    flow('local',dest,'build')
    for mode,sub in [('base',8),('positive',4),('negative',4),('predecessor',8),('small',4)]:
        flow('local' if mode in ('predecessor','small') else 'solve',dest,mode,'--sub',sub)
        name=('cut_' if mode in ('positive','negative') else '')+mode+'.json'
        same(dest/name,FLOW/name)
    flow('cover',dest,dest/'fullpos.ndjson',*[f'p{i}'for i in range(22)],'--bins',4,*workers)
    flow('cover',dest,dest/'fullboth.ndjson',*[f'p{i}'for i in range(22,47)],*[f'm{i}'for i in range(14)],
         '--bins',8,*workers)
    flow('collect',dest)
    for file in ['boundary/field','boundary/edge','window/profiles','window/transfer',
                 'window/close_window','reset/proof','reset/handoff','trapping/proof','exterior/verify']:
        call(file,*(workers if file=='trapping/proof' else []))
    call('verify')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('scratch',type=Path)
    ap.add_argument('--workers',type=int,default=16)
    ap.add_argument('--reuse-products',type=Path,help='optional previous independent run for three integer stages only')
    run(ap.parse_args())
