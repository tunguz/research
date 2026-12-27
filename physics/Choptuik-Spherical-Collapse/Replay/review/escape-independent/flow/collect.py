"""Check coverage and the interfaces between independent flow calculations."""
from nodes import HERE,ROOT,TMP,PREC,paths,schedule,digest,check
from prices import caps,SCALE
from shape_nodes import path
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import argparse,json,gzip,math

OUTPUTS=['base','cut_positive','cut_negative','predecessor','small']

def receipts(folder):
    a=json.loads((folder/'build1/digest.json').read_bytes())
    files=['build1/nodes.ndjson','extend/extension.ndjson','extend/plaunch.json',
           'extend/mlaunch.json','cost.json','stencil.ndjson','coeff.json']
    sha={k:digest(folder/k) for k in files}
    check(a==dict(count=95020,precision=PREC,kernel=digest(HERE/'products.cpp'),
                  table=sha[files[0]]),'nodal digest')
    table=json.loads((folder/'cost.json').read_bytes())
    charts=list(schedule())
    check(not table['partial'] and table['count']==len(charts)==10685 and
          list(table['rows'])==[x['id'] for x in charts] and table['scale']==SCALE,'full residual table')
    # Bind every terminal stencil and every independent face to the same data.
    inputs={}
    for box,line in zip(charts,(folder/files[1]).open(),strict=True):
        name,ids,prices,faces=json.loads(line)
        check(name==box['id'],'order')
        for (f,_,_),h in zip(box['nodes'],ids,strict=True):
            check(inputs.setdefault(f,h)==h,'shared node')
            if name.endswith('start0:0') or 'start' in name and name.endswith(':0'):
                face=Path(f).parents[1]/'cut.json'
                sha[str(face)]=digest(TMP/face)
    check(len(inputs)==95020,'coverage')
    coeff=json.loads((folder/'coeff.json').read_bytes())
    check(len(coeff)==129,'stencil length')
    for j,slab in enumerate(coeff):
        for i,h in zip(range(-2,3),slab['raw'],strict=True):inputs[path(j,i)]=h
    checked=set()
    for q in ['reset/proposal.json','reset/transfer.json']:
        trace=json.loads((HERE.parent/q).read_bytes())
        for f,h in trace['inputs'].items():
            if f.startswith('tmp/'):
                raw=(ROOT/f).read_bytes()
                check(sha256(raw).hexdigest()==h,'reset '+f)
                if f.endswith('.gz'):
                    check(inputs[f[4:]]==sha256(gzip.decompress(raw)).hexdigest(),'reset stencil')
                else:check(sha[f[4:]]==h,'reset face')
                checked.add(f)
    atlas=json.loads((HERE.parent/'trapping/atlas.json').read_bytes())
    nfaces=0
    for g,entry in enumerate(atlas['groups']):
        m=entry['patches']
        for i,h in enumerate(entry['face_sha256']):
            node=f'{i}_2' if i%m else str(i//m)
            f=f"stage4-clock/{g}/{node}/{entry['N']-1:04d}.gz"
            raw=(TMP/f).read_bytes()
            check(sha256(raw).hexdigest()==h and inputs[f]==sha256(gzip.decompress(raw)).hexdigest(),
                  'trapping face')
            nfaces+=1
    check(nfaces==575,'face count')
    return dict(raw_nodes=95020,node_incidences=9*len(charts),charges=63*len(charts),
                shape_nodes=645,shape_charges=645*7,terminal_inputs=nfaces,
                reset_inputs=len(checked),scale=SCALE,cardinal=list(map(str,caps()[:2])),sha256=sha)

def verify_rows(rows,launch):
    ids=set()
    worst={}
    for tag,name,count in [('p','positive',47),('m','negative',14)]:
        prices=launch[name]
        check(len(prices)==count,'budget length')
        peak=[0.]*22
        peak[9]=peak[16]=peak[20]=1e4
        end=[0.]*2
        q=step=0
        for r in rows:
            if r['tag']!=tag:continue
            g,j,d=r['group'],r['bin'],r['bins']
            check(0<=g<count and d==(4 if tag=='p' and g<22 else 8) and 0<=j<d,'phase tile')
            check((tag,g,j) not in ids,'duplicate phase')
            ids.add((tag,g,j))
            check(r['launch']==prices[g] and r['sub']==[2,4] and r['status']=='PASS','success')
            a,b,c=r['peak'],r['final'],r['edge']
            check(len(a)==22 and len(b)==2 and len(c)==4 and all(math.isfinite(t) for t in a+b+c),'stats')
            check(0<a[9] and 0<a[10]<100 and 0<a[11]<1000 and 0<a[12]<100 and 0<c[2]<=c[3],
                  'finite positive chart')
            if tag=='p':
                check(0<=b[0]<Q(1,2000) and 0<=b[1]<Q(1,2500),'restart budget')
            else:
                check(a[17]==0 and r['miss'] is None and 0<c[0]<Q('.35'),'negative exit')
                q=max(q,c[0])
            for k,t in enumerate(a):peak[k]=(min if k in [9,16,20] else max)(peak[k],t)
            end=list(map(max,end,b))
            step+=1
        check(step==(288 if tag=='p' else 112),'missing phase')
        worst[name]=dict(count=step,whole_path=peak,terminal=end)
        if tag=='m':worst[name]['weak_Q']=q
    check(len(rows)==len(ids)==400,'late schedule')
    return worst

def run(folder,write=False):
    r=receipts(folder)
    rows=sorted([json.loads(x) for f in ['fullpos','fullboth']
                 for x in (folder/(f+'.ndjson')).open()],key=lambda x:(x['tag'],x['group'],x['bin']))
    launch=json.loads((HERE/'launches.json').read_bytes())
    r['late']=verify_rows(rows,launch)
    raw=json.dumps(rows,separators=(',',':'))+'\n'
    p=HERE/'paths.json'
    if write:p.write_text(raw)
    check(p.read_text()==raw,'phase receipts')
    r['outputs']={k:digest(HERE/(k+'.json')) for k in OUTPUTS+['paths','launches']}
    report=json.dumps(r,indent=2)+'\n'
    dest=HERE/'receipt.json'
    if write:dest.write_text(report)
    check(dest.read_text()==report,'receipt mismatch')
    print('All 400 phase tiles and the shape, restart and cut interfaces agree.')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder',type=Path)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    run(args.folder,args.write)
