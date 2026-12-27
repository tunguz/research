"""Construct admissible upper Grams inside the earlier packet using independent true intervals."""
from argparse import ArgumentParser
from hashlib import file_digest, sha256
from pathlib import Path
import json

PIN = 'd7191ceb42c229addbb434ff4445a9b35fe221381be345fbc4233dc6463cdfab'
POLY = '25953161887c5883b8312794f901275fb42734b9d959bef20c86e59094c25a13'
N = 81
M = N*N
BLOCK = 6*M+6


def require(c, message):
    if not c:
        raise ValueError(message)


def hashfile(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def intervals(new,old):
    """In 2^-192 units, [a,b] is fresh, [l,h] is the candidate box."""
    require(len(new)==BLOCK*52 and len(old)==BLOCK*26,'block length')
    for i in range(0,len(old),26):
        t = i*2
        a = int.from_bytes(new[t:t+26],'little',signed=True)
        b = int.from_bytes(new[t+26:t+52],'little',signed=True)
        require(a<=b,'reversed enclosure')
        c = int.from_bytes(old[i:i+18],'little',signed=True)<<64
        d = int.from_bytes(old[i+18:i+26],'little')<<64
        yield a,b,c-d,c+d


def majorant(values,n):
    """PSD translation of every symmetric member of the first box into the second."""
    lower = [l-a for a,b,l,h in values]
    upper = [h-b for a,b,l,h in values]
    if max(lower)<=0<=min(upper):
        return None,'zero'
    d = [0]*(n*n)
    for i in range(n):
        d[i*(n+1)] = upper[i*(n+1)]
        for j in range(i):
            m,k = i*n+j,j*n+i
            lo,hi = max(lower[m],lower[k]),min(upper[m],upper[k])
            require(lo<=hi,'empty symmetric intersection')
            d[m] = d[k] = min(hi,max(lo,0))
    require(all(lo<=x<=hi for lo,x,hi in zip(lower,d,upper,strict=True)),'translated inclusion')
    if all(2*d[i*(n+1)]>=sum(map(abs,d[i*n:(i+1)*n])) for i in range(n)):
        return d,'dominant'
    # Positive definiteness by exact, fraction-free elimination.
    x = d.copy()
    den = 1
    for i in range(n):
        pivot = x[i*n+i]
        require(pivot>0,('nonpositive pivot',i))
        for j in range(i+1,n):
            for k in range(i+1,j+1):
                num = pivot*x[n*j+k]-x[n*j+i]*x[n*k+i]
                x[n*j+k],r = divmod(num,den)
                require(r==0,'inexact elimination')
        den = pivot
    return d,'positive'


def block(new,old):
    v = list(intervals(new,old))
    transition = min(min(a-l,h-b) for a,b,l,h in v[:M])
    require(transition>=0,'transition not contained')
    margins = [h-b for a,b,l,h in v[6*M:]]
    require(min(margins)>=0 and all(a==0 and l>0 for a,b,l,h in v[6*M:]),'causal square')
    methods = []
    witness = sha256()
    shifted = []
    for j in range(1,6):
        entries = v[j*M:(j+1)*M]
        d,method = majorant(entries,N)
        methods.append(method)
        shifted.append(sum(a<l or b>h for a,b,l,h in entries))
        witness.update(b'0' if d is None else b'1'+b''.join(x.to_bytes(26,'little',signed=True) for x in d))
    return dict(transition=transition,causal=margins,methods=methods,outside=shifted,
                shifts_sha256=witness.hexdigest())


def compare(gram,previous,out):
    meta = json.loads((gram/'certificate.json').read_text())
    require(meta['fixed']==192 and meta['temporal_sha256']==POLY,'format')
    fresh = gram/'blocks.bin'
    require(hashfile(fresh)==meta['blocks_sha256'] and hashfile(previous)==PIN,'input hashes')
    rows = []
    with fresh.open('rb') as x,previous.open('rb') as y:
        for _ in range(256):
            rows.append(block(x.read(52*BLOCK),y.read(26*BLOCK)))
        require(not x.read(1) and not y.read(1),'trailing bytes')
    labels = [m for row in rows for m in row['methods']]
    result = dict(previous=PIN,fresh=meta['blocks_sha256'],temporal=POLY,blocks=len(rows),
                  transitions=256*M,gram_entries=256*5*M,causal_costs=256*6,
                  min_transition_margin=min(r['transition'] for r in rows),
                  min_causal_margin=min(min(r['causal']) for r in rows),
                  methods={m:labels.count(m) for m in sorted(set(labels))},
                  outside=[sum(k) for k in zip(*(r['outside'] for r in rows),strict=True)])
    print(result)
    result['records']=rows
    out.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for name in ('gram','previous','out'):
        p.add_argument('--'+name,required=True,type=Path)
    compare(**vars(p.parse_args()))
