"""Compare the reduced proof inputs to local release bytes, without staging project code."""
import argparse
from collections import Counter
from contextlib import ExitStack
import gzip, hashlib, json, lzma, tarfile, zipfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
FINAL=ROOT/'output/four_stage_final'
DATA=ROOT/'output/verification/inputs'
FLOW=ROOT/'review/escape-independent'
def require(ok,key):
    if not ok:raise ValueError(key)

def sha(b):return hashlib.sha256(b).hexdigest()

def digest(path):
    with path.open('rb') as fp:return hashlib.file_digest(fp,'sha256').hexdigest()

def get(path):return json.loads(path.read_bytes())

def reference(path):
    require(digest(path)=='3001c85ab701b60262aa1de7e2f2511e6780d3d7f27cdbcfa9429994423e4295','RT archive')
    pins=get(ROOT/'review/rt-independent/residual/certificate.json')['hashes']
    with tarfile.open(path,'r:gz') as tar:
        for name in ['anc/sourcecode/RefA.dat','anc/RefAplusB.dat']:
            k=Path(name).name
            src=DATA/'rt'/k
            data=src.read_bytes() if src.exists() else lzma.decompress(src.with_suffix('.dat.xz').read_bytes())
            require(tar.extractfile(name).read()==data and sha(data)==pins[k],k)
    return pins

def required(names):
    # Reconstruct names separately from the producer. Count a shared node once.
    paths=set()
    for code in list(range(-24,0,3))+list(range(25)):
        base='tmp/stage4-late/'+str(151000000*code)
        paths.add(base+'/cut.json')
        if code%3==0:
            paths.update(f'{base}/0/{j:04}.gz' for j in range(129))
        paths.update(f'{base}/1/{j:04}.gz' for j in range(120 if code<0 else 240))
    for g,steps in enumerate([320]*3+[275]*2+[230]*9):
        paths.update(f'tmp/stage4-negative/{g}/{k}/{j:04}.gz' for j in range(steps) for k in range(9))
    atlas=get(FLOW/'trapping/atlas.json')
    for g,group in enumerate(atlas['groups']):
        base=f'tmp/stage4-clock/{g}'
        for j in range(group['N']):
            paths.update(f'{base}/{k}/{j:04}.gz' for k in range(9))
            if f'{base}/1_2/{j:04}.gz' in names:
                paths.update(f'{base}/{k}_2/{j:04}.gz' for k in range(1,16,2))
    paths.update(f'tmp/stage4-shape/lin/{k}/{j:03}.gz' for j in range(129) for k in range(-2,3))
    require(len(paths)==95698,len(paths))
    return paths

def packets(folders):
    pins={}
    for p in ['SHA256SUMS','ASSETS.sha256']:
        for line in (FINAL/p).read_text().splitlines():
            h,k=line.split()
            require(pins.setdefault(k,h)==h,'conflicting pins')
    required_hashes={k:h for h,k in (x.split()for x in gzip.open(DATA/'required_stage4.sha256.gz','rt'))}
    trial=get(ROOT/'review/trial-independent/defects.json')['slabs']
    cuts=get(FLOW/'flow/receipt.json')['sha256']
    with ExitStack() as ctx:
        sources={}
        zips={}
        for f in ['nodal-packets.zip','remaining-packets.zip','upstream.zip','evidence.zip']:
            path=next(path/f for path in folders if (path/f).is_file())
            require(digest(path)==pins[f],f)
            archive=ctx.enter_context(zipfile.ZipFile(path))
            zips[f]=pins[f]
            for name in archive.namelist():
                if name.startswith('tmp/stage4-'):
                    sources.setdefault(name,[]).append(archive)
        paths=required(sources)
        counts=Counter()
        logical=hashlib.sha256()
        for name in sorted(paths):
            raw=(ROOT/name).read_bytes()
            require(name in sources and all(z.read(name)==raw for z in sources[name]),name)
            k=name[4:]
            counts[k.split('/')[0]]+=1
            if k.endswith('.gz'):
                h=sha(gzip.decompress(raw))
                require(required_hashes[name]==h,name+' payload')
                if k.startswith('stage4-shape/'):
                    _,_,j,i=k.split('/')
                    require(h==trial[int(i[:-3])]['hashes'][int(j)+2],name+' trial')
            else:
                h=sha(raw)
                require(cuts[k]==h,name+' cut')
            logical.update((h+'  '+name+'\n').encode())
        return dict(archives=zips,files=len(paths),counts=dict(counts),payload_list=logical.hexdigest())

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--assets',type=Path,default=ROOT/'tmp/four-stage-publish/assets')
    ap.add_argument('--rt',type=Path,default=ROOT/'tmp/rt-proof/rt.tar.gz')
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    out=dict(rt=reference(args.rt),**packets([args.assets,FINAL]))
    dest=HERE/'witnesses.json'
    if args.write:dest.write_text(json.dumps(out,indent=2)+'\n')
    require(get(dest)==out,'archive comparison')
    print('PASS_LOCAL_WITNESSES',out['files'])
