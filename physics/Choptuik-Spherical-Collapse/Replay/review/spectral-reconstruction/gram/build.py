"""Direct endpoint Taylor and monomial Gram verification for every panel."""
from pathlib import Path
from math import comb
from hashlib import sha256
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import argparse
import json
import lzma

import flint
from flint import arb, arb_mat, ctx
import numpy as np

INPUT = Path(__file__).resolve().parents[3] / 'output/verification/inputs/rt/RefAplusB.dat.xz'
PIN = 'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
N, BITS, ORDER, FIXED = 81, 188, 32, 192
RANKS = (49,16,16)


def require(value, reason):
    if not value:
        raise ValueError(reason)


def scale():
    data = lzma.decompress(INPUT.read_bytes())
    require(sha256(data).hexdigest()==PIN,'RT table')
    a,b,c,d = data.split(b'\n',4)[:4]
    require((a,b,c)==(b'mu_MultiField',b'DyadicQ',b'TwoExp -650') and d.startswith(b'coeff '),'header')
    return arb((int(d[6:]),-650))+arb(0,arb((1,-277)))


def setup(temporal, nu, bits=BITS):
    global table, h, ident, e, dil, speed, noise
    ctx.prec = bits
    table = np.load(temporal,allow_pickle=False,mmap_mode='r')
    require(table.shape==(2048,6,N,N) and table.dtype.str=='<f8' and table.flags.c_contiguous,'panel data')
    speed = arb(nu[0])+arb(0,arb(nu[1]))
    require(speed>0,'speed')
    h = arb.pi()/1024
    edge = [arb(0)]+[arb(2*i-1).sqrt() for i in range(1,N)]
    e = arb_mat([edge])
    ident = arb_mat([[int(i==j) for i in range(N)] for j in range(N)])
    dil = arb_mat([[-speed*(edge[i]*edge[j] if i<j else int(i==j)*i) for j in range(N)] for i in range(N)])
    noise = arb_mat(N,N,[arb(0,1)]*(N*N))


def frob(a):
    return (a.transpose()*a).trace().upper().sqrt().upper()


def total(gen):
    itr = iter(gen)
    return sum(itr,next(itr))


def field(index):
    arr = table[index]
    require(np.isfinite(arr).all() and np.abs(arr).max()<=128,'coefficient range')
    raw = arr*(1<<42)
    integer = raw.astype('<i8')
    require(np.array_equal(raw,integer),'coefficient lattice')
    B = [arb_mat(a.tolist())*arb((1,-42)) for a in integer]
    # Degree-five Bernstein control norm.
    beta = max(frob(total(B[k]*(arb(comb(j,k))/comb(5,k)) for k in range(j+1))) for j in range(6))
    B[0] += dil
    return [a*h for a in B],beta


def backward(H):
    return [total(H[j]*((-1)**i*comb(j,i)) for j in range(i,len(H))).transpose() for i in range(len(H))]


def solve(H, growth, order=ORDER):
    A = [ident]
    def product(j):
        return total(H[k]*A[j-k] for k in range(max(0,j-order),min(len(H),j+1)))
    for j in range(order):
        A.append(product(j)/(j+1))
    error = growth*sum(frob(product(j))/(j+1) for j in range(order,order+len(H)))
    return A,error.upper(),total(A)+noise*error


def split(A):
    v = A.entries()
    start = 0
    for rank in RANKS:
        yield arb_mat(rank,N,v[start:start+rank*N])
        start += rank*N


@lru_cache(None)
def weight(bits,i,j):
    return arb(1)/((i+j+1)*(2 if i==j else 1))


def grams(A, err, growth, control):
    # Strict lower triangle plus half of diagonal; add transpose after summing.
    count = 2 if control else 3
    G = [arb_mat(N,N) for _ in range(count)]
    for i,U in enumerate(A):
        V = total(A[j]*weight(ctx.prec,i,j) for j in range(i+1))
        if control:
            G[0] += U.transpose()*V
            G[1] += (e*U).transpose()*(e*V)
        else:
            for j,(u,v) in enumerate(zip(split(U),split(V),strict=True)):
                G[j] += u.transpose()*v
    delta = h*err*(2*growth+err)
    return [(g+g.transpose())*h+noise*(delta*(6400 if control and j else 1)) for j,g in enumerate(G)]


def costs(beta,O):
    r = beta*h*2
    require(r>0,'positive growth rate')
    triangle = h*h*(r.exp()-1-r)/(r*r)
    out = []
    for n,obs in zip(RANKS,O,strict=True):
        full = n*triangle
        direct = (6400*triangle).upper()
        trace = ((h*n-obs.trace()+2*beta*full)/speed).upper()
        out.extend([full.upper(),min(direct,trace)])
    require(all(k>0 for k in out),'positive cost')
    return out


def panel(i):
    H,beta = field(i)
    growth = (beta*h).exp().upper()
    A,d,T = solve(H,growth)
    B,f,V = solve(backward(H),growth)
    require(T.overlaps(V.transpose()),'endpoint disagreement')
    O = grams(A,d,growth,False)
    C = grams(B,f,growth,True)
    return T,O,C,costs(beta,O),(d,f,beta)


def merge(A,B):
    F,X,Y,U,_ = A
    G,P,Q,V,_ = B
    T = G*F
    O = [x+F.transpose()*(p*F) for x,p in zip(X,P,strict=True)]
    C = [q+(G*y)*G.transpose() for y,q in zip(Y,Q,strict=True)]
    H = [(U[2*i+j]+V[2*i+j]+(p*y).trace()).upper() for i,p in enumerate(P) for j,y in enumerate(Y)]
    return T,O,C,H,None


def ceiling(v):
    m,r = map(int,v.upper().man_exp())
    r += FIXED
    return m<<r if r>=0 else -((-m)>>-r)


def pair(lo,hi):
    return lo.to_bytes(26,'little',signed=True)+hi.to_bytes(26,'little',signed=True)


def encode(a):
    T,O,C,H,_ = a
    values = bytearray()
    for M in (T,*O,*C):
        for x in M.entries():
            values.extend(pair(-ceiling(-x),ceiling(x)))
    for x in H:
        values.extend(pair(0,ceiling(x)))
    require(len(values)==52*(6*N*N+6),'block size')
    return values


def block(i):
    packets = [panel(j) for j in range(8*i,8*i+8)]
    records = [[ceiling(x) for x in p[-1]] for p in packets]
    while len(packets)>1:
        packets = [merge(l,r) for l,r in zip(packets[::2],packets[1::2],strict=True)]
    return i,encode(packets[0]),records


def run(out,jobs,temporal):
    ctx.prec = BITS
    initial = sha256(temporal.read_bytes()).hexdigest()
    nu = scale()
    args = (temporal,[tuple(map(int,x.man_exp())) for x in (nu.mid(),nu.rad())])
    out.mkdir(parents=True,exist_ok=False)
    digest = sha256()
    rows = []
    with ProcessPoolExecutor(max_workers=jobs,initializer=setup,initargs=args) as pool, (out/'blocks.bin').open('wb') as f:
        for i,b,r in pool.map(block,range(256)):
            require(i*8==len(rows),'order')
            digest.update(b)
            f.write(b)
            rows.extend(r)
            if i%8==0:
                print(i,'done',flush=True)
    require(len(rows)==2048,'incomplete')
    require(sha256(temporal.read_bytes()).hexdigest()==initial,'temporal changed')
    ma = [max(col) for col in zip(*rows,strict=True)]
    require(max(ma[:2]) < 1 << (FIXED-147),'ODE error')
    log = ''.join(json.dumps([i,*row])+'\n' for i,row in enumerate(rows)).encode()
    (out/'panels.jsonl').write_bytes(log)
    result = dict(reference=PIN, temporal_sha256=initial, blocks_sha256=digest.hexdigest(),
                  ledger_sha256=sha256(log).hexdigest(), fixed=FIXED, bits=BITS, order=ORDER,
                  maxima=ma, blocks=256, panels=len(rows), flint=flint.__version__, scale=args[1])
    print(result,flush=True)
    (out/'certificate.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=12)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--temporal',type=Path,required=True)
    run(**vars(p.parse_args()))
