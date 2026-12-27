"""Independent all-pairs row checks with freshly inverted cyclic propagators."""
import argparse
from hashlib import sha256
import json
import lzma
from multiprocessing import get_context
from pathlib import Path
import flint
from flint import arb, arb_mat, acb, acb_mat, ctx

RAW = Path(__file__).resolve().parents[3]/'output/verification/inputs/rt/RefAplusB.dat.xz'
PIN = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
N = 81
COUNT = 256
BITS = 176
EXPORT = 118
LENGTH = 52*(6*N**2+6)
TESTS = [(1,0,1),(-1,0,1),(0,1,1),(3,4,5)]
STATIC = None


def require(c, label):
    if not c:
        raise ValueError(label)


def rt():
    raw = lzma.decompress(RAW.read_bytes())
    require(sha256(raw).hexdigest()==PIN,'RT digest')
    lines=raw.splitlines()
    require(lines[:3]==[b'mu_MultiField',b'DyadicQ',b'TwoExp -650'] and
            lines[3].startswith(b'coeff ') and lines[13:19]==
            [b'Field',b'TwoExp -650',b'off_m 0',b'off_n 0',b'num_m 450',b'num_n 1350'],'RT layout')
    # The zero-time frequency evaluated at the positive radial endpoint.
    row=lines[19].split(b')),((',1)[0][3:].split(b'),(')
    require(len(row)==1350,'radial length')
    mean=0
    for j,token in enumerate(row):
        a,b=map(int,token.split(b','))
        require(b==0,'complex mean')
        mean+=a*(1 if j==0 else 2)
    eps=arb((1,-277))
    nu=arb((int(lines[3][6:]),-650),eps)
    clock=nu-arb((mean,-650),eps)
    require(clock>0 and nu>0,'scale')
    L=2*arb.pi()
    return L,nu,L*clock


def decode(data):
    require(len(data)==LENGTH,'block length')
    vals=[]
    for p in range(0,LENGTH,52):
        lo=int.from_bytes(data[p:p+26],'little',signed=True)
        hi=int.from_bytes(data[p+26:p+52],'little',signed=True)
        require(lo<=hi,'inverted interval')
        if p>=LENGTH-312:
            require(lo==0 and hi>0,'causal upper')
            vals.append(hi)
        else:
            vals.append(arb((lo+hi,-193),arb((hi-lo,-193))))
    matrices=[arb_mat(N,N,vals[j*N*N:(j+1)*N*N]) for j in range(6)]
    for gram in matrices[1:]:
        require(gram.overlaps(gram.transpose()),'gram symmetry')
    return matrices[0],matrices[1:4],matrices[4:],vals[-6:]


def identity(n):
    return arb_mat([[int(j==i) for i in range(n)] for j in range(n)])


def push(T,C):
    return (T*C)*T.transpose()


def join(earlier,later):
    A,U=earlier
    B,V=later
    return B*A,[v+push(B,u) for u,v in zip(U,V,strict=True)]


def compile_ranges(blocks,decay):
    # Each internal node stores only the transition and two transported covariances.
    tree={}
    n=len(blocks)
    def node(i,j):
        if (i,j) not in tree:
            if j==i+1:
                T,_,C,_=blocks[i]
                val=T*decay,C
            else:
                mid=(i+j)//2
                val=join(node(i,mid),node(mid,j))
            tree[i,j]=val
        return tree[i,j]
    root=node(0,n)
    return root,tree


def split_at(tree,n,i,I):
    # Collect complete nodes bracketing the cut, in chronological order.
    before,after=[],[]
    def walk(l,r):
        if r<=i:
            before.append(tree[l,r])
        elif l>=i:
            after.append(tree[l,r])
        else:
            c=(l+r)//2
            walk(l,c)
            walk(c,r)
    walk(0,n)
    def collect(entries):
        if not entries:
            return I,[I*0,I*0]
        result=entries[0]
        for part in entries[1:]:
            result=join(result,part)
        return result
    return collect(before),collect(after)


def six(O,S):
    return [sum(a*b for a,b in zip(o.entries(),s.transpose().entries(),strict=True))
            for o in O for s in S]


def scalar(p):
    a,b,r=p
    require(a*a+b*b==r*r and r>0,'unit point')
    return acb(arb(a)/r,arb(b)/r)


def evaluate(Q,I,cov,O,p):
    u=scalar(p)
    if not p[1]:
        M=Q+I*u.real
        K=M.inv()
        require((M*K).contains(I),'real inverse')
        parts=[K]
    else:
        M=acb_mat(Q)+acb_mat(I)*u
        K=M.inv()
        require((M*K).contains(acb_mat(I)),'complex inverse')
        parts=[K.real,K.imag]
    S=[sum((push(v,s) for v in parts),I*0) for s in cov]
    return six(O,S)


def one(i):
    I,blocks,inner,forward,k,monodromy=STATIC
    (A,L),(B,R)=split_at(inner,len(blocks),i,I)
    require((B*A).overlaps(monodromy),'transition at cut')
    O=blocks[i][1]
    cov=[l+push(A*k,r) for l,r in zip(L,R,strict=True)]
    twisted=[evaluate((A*B)*k,I,cov,O,p) for p in TESTS]
    (_,L),_=split_at(forward,len(blocks),i,I)
    return i,list(map(interval,six(O,L))),[list(map(interval,q)) for q in twisted]


def ceil(v):
    u,e=map(int,v.upper().man_exp())
    e+=EXPORT
    return u<<e if e>=0 else -((-u)>>(-e))


def interval(v):
    require(v.is_finite(),'nonfinite')
    return [-ceil(-v),ceil(v)]


def unpack(pair):
    a,b=pair
    require(a<=b,'inverted row')
    return arb((a+b,-EXPORT-1),arb((b-a,-EXPORT-1)))


def file_bytes(p,x):
    raw=(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()
    p.write_bytes(raw)
    return sha256(raw).hexdigest()


def run(blocks,out,jobs):
    global STATIC
    ctx.prec=BITS
    ctx.threads=1
    require(jobs>=1,'jobs')
    out.mkdir(parents=True,exist_ok=False)
    digest=sha256()
    L,nu,T=rt()
    I=identity(N)
    data=[]
    with blocks.open('rb') as stream:
        for i in range(COUNT):
            b=stream.read(LENGTH)
            digest.update(b)
            data.append(decode(b))
        require(not stream.read(1),'extra bytes')
    print('decoded',digest.hexdigest(),flush=True)
    rate=arb(9)/200
    k=((rate-2*nu)*L+T).exp()*10/9
    (monodromy,_),inner=compile_ranges(data,(-rate*L/COUNT).exp())
    (Fwd,_),forward=compile_ranges(data,(-(arb(143)/200)*L/COUNT).exp())
    require((Fwd*((arb(143)/200-rate)*L).exp()).overlaps(monodromy),'weights')
    dets=[]
    for p in TESTS:
        d=(acb_mat(monodromy)*k+acb_mat(I)*scalar(p)).det()
        require(abs(d)>0,'sample determinant')
        dets.append(d)
    print('determinants',dets,flush=True)
    STATIC=(I,data,inner,forward,k,monodromy)
    if jobs>1:
        with get_context('fork').Pool(jobs) as pool:
            rows=list(pool.imap(one,range(COUNT),chunksize=2))
    else:
        rows=list(map(one,range(COUNT)))
    require([x[0] for x in rows]==list(range(COUNT)),'order')
    log=file_bytes(out/'rows.json',rows)
    maxima=[max(r[-1][j] for r in data) for j in range(6)]
    local=[arb((m,-192)).sqrt() for m in maxima]
    def stats(a):
        require(all(t>0 and t.rad()<arb((1,-52)) for t in a),f'wide sum {a}')
        gains=[u.sqrt()+v for u,v in zip(a,local,strict=True)]
        print('gains',[float(v) for v in gains],flush=True)
        return dict(squares=list(map(interval,a)),gains=list(map(interval,gains)))
    points=[]
    for m,(p,det) in enumerate(zip(TESTS,dets,strict=True)):
        a=[sum(unpack(r[2][m][j]) for r in rows) for j in range(6)]
        points.append(dict(point=p,p=[interval(det.real),interval(det.imag)],
                           **stats(a)))
    result=dict(prec=BITS,export=EXPORT,reference=PIN,blocks=digest.hexdigest(),
                rows_hash=log,blocks_count=COUNT,local_max_units_2m192=maxima,
                points=points,causal=stats([sum(unpack(r[1][j]) for r in rows) for j in range(6)]),
                flint=flint.__version__)
    file_bytes(out/'certificate.json',result)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ['blocks','out']:
        ap.add_argument('--'+arg,type=Path,required=True)
    ap.add_argument('--jobs',type=int,default=12)
    run(**vars(ap.parse_args()))
