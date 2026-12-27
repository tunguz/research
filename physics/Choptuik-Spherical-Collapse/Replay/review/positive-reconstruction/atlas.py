"""Read and order the positive proposal stencils. No path schedules are inputs."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256,file_digest
from itertools import chain
import gzip,json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
RAW=ROOT/'tmp'
STEP=151000000
UNIT=1<<24


def check(test,why):
    if not test:
        raise ValueError(why)


def digest(file):
    with file.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def dump(file,obj):
    file.write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')


def read(file):
    return json.loads(file.read_bytes())


def prefix(fit,i):
    return [f'stage4-late/{(8*fit+j)*STEP}/1/{i:04}.gz' for j in range(9)]


def tag(h):
    return f'{h}_2' if h%2 else str(h//2)


def speed(raw):
    L=json.loads(raw)[0]
    dy=sum(2*k*k*(-1)**(k+1)*x for k,x in enumerate(L[0]))
    dz=sum((-1)**k*x for k,x in enumerate(L[1]))
    v=F(1000*UNIT*dz,dy)
    j=round(v)
    check(0<j<4*UNIT and abs(j-v)<F(1,1000),'speed proposal')
    return j


def groups(raw=RAW):
    out=[]
    upper=F(22)
    for count,width in [(6,2),(2,1),(10,F(1,2)),(4,F(1,4)),(8,F(1,8)),(8,F(1,16)),(9,F(1,32))]:
        for _ in range(count):
            g=len(out)
            root=raw/'stage4-clock'/str(g)
            slabs=sorted(int(f.stem) for f in (root/'0').glob('*.gz'))
            n=len(slabs)
            check(slabs==list(range(n)) and 0<n<=256,'slabs')
            extra=sorted(int(f.stem) for f in (root/'1_2').glob('*.gz'))
            split=n-len(extra)
            check(0<split<=n and extra==list(range(split,n)),'split')
            lo=upper-width
            fit=int(lo//8)
            check(0<=fit<3 and upper<=8*(fit+1),'prefix fit')
            speeds=[speed(gzip.decompress((root/k/f'{n-1:04}.gz').read_bytes())) for k in ('0','8')]
            out.append(dict(g=g,n=n,split=split,speeds=speeds,fit=fit,x=[str(lo),str(upper)],
                            bins=4 if g<22 else 8))
            upper=lo
    check(upper==F(7,32) and len(out)==47 and sum(a['bins'] for a in out)==288 and
          sum(a['split']<a['n'] for a in out)==19,'phase cover')
    return out


def beta(group,k):
    a,b=group['speeds']
    return F(a*(16-k)+b*k,16*UNIT)


def suffix(group,i,part):
    g=group['g']
    split=i>=group['split']
    check(0<=i<group['n'] and part in (range(2) if split else range(1)),'patch')
    return [(f'stage4-clock/{g}/{tag(k)}/{i:04}.gz',beta(group,k))
            for k in (range(8*part,8*part+9) if split else range(0,17,2))]


def patches(atlas):
    for fit in range(3):
        for i in range(240):
            yield (-fit-1,i,0),[(path,F(1)) for path in prefix(fit,i)]
    for group in atlas:
        for i in range(group['n']):
            for part in range(1+int(i>=group['split'])):
                yield (group['g'],i,part),suffix(group,i,part)


def schedule(atlas):
    unique={}
    for key,chart in patches(atlas):
        for name,v in chart:
            check(unique.setdefault(name,v)==v,'shared speed')
    check(len(unique)==59647,'packet count')
    return list(unique.items())


def terminal(atlas,nodes):
    rows=[]
    for group in atlas:
        m=1+int(group['split']<group['n'])
        for j in range(8*m+1):
            k=j*2//m
            name=f"stage4-clock/{group['g']}/{tag(k)}/{group['n']-1:04}.gz"
            rows.append([group['g'],group['n'],j,m,str(beta(group,k)),nodes[name][0]])
    check(len(rows)==575,'terminal count')
    return sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
