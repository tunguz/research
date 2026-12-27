"""Extend signed proposal residuals to closed phase boxes. No saved tolerances."""
import json,sys,gzip,ctypes as c,os,subprocess,argparse,time
from math import comb,factorial,lcm
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from multiprocessing import get_context
from nodes import HERE,TMP,ROOT,PREC,RAW,check,schedule,digest

FAC=factorial(8)
D=FAC*RAW
DATA=ROOT/'plan/centre_cone/results'


def multiply(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return r


def product(*factors):
    r=[1]
    for f in factors:r=multiply(r,f)
    return r


def cardinal(skip=0):
    return [[(-1)**j*comb(8-skip,j-skip)*a for a in
            product(*[[4-i,4] for i in range(skip,9) if j!=i])] for j in range(skip,9)]


MAT=list(zip(*cardinal(),strict=True))


def native(folder,prefix,extra=()):
    lib=folder/'phase.so'
    flags=['-std=c++20','-O3','-fPIC','-shared','-DPRECISION='+str(PREC)]
    if prefix:
        root=Path(prefix).resolve()
        flags+=['-isystem',str(root/'include'),'-L'+str(root/'lib'),'-Wl,-rpath,'+str(root/'lib')]
    subprocess.run([os.environ.get('CXX','c++'),*flags,*extra,str(HERE/'phase.cpp'),'-lgmp','-o',str(lib)],check=True)
    return lib


def initialize(file):
    global fn,matrix
    fn=c.CDLL(str(file)).phase
    fn.argtypes=[c.POINTER(c.c_char_p),c.POINTER(c.c_long),c.c_char_p,c.c_int]
    fn.restype=c.c_int
    matrix=(c.c_long*81)(*sum(MAT,()))


def one(row):
    vals=[gzip.decompress((TMP/f).read_bytes()) for f,_,_ in row['nodes']]
    check(all(b'\0' not in a for a in vals),'gzip')
    out=c.create_string_buffer(400000)
    check(fn((c.c_char_p*9)(*vals),matrix,out,len(out))==0,row['id'])
    arr=list(map(int,out.value.split()))
    check(len(arr)==74+36*193 and min(arr[:74])>=0,'phase shape')
    return [row['id'],[sha256(v).hexdigest() for v in vals],arr[:74],arr[74:]]


def polynomial(coeffs,x):
    v=0
    for a in reversed(coeffs):
        v=v*x+a
    return v


def weights(lo,hi):
    result=[]
    for i in range(9):
        x=-1+2*lo+(hi-lo)*i/4
        w=[Q(polynomial(r,x),FAC) for r in cardinal()]
        check(all(sum(w[j]*Q(j-4,4)**k for j in range(9))==x**k for k in range(9)),'restriction')
        result.append(w)
    return result


def template(box):
    faces=[]
    for f,_,_ in box['nodes']:
        raw=json.loads((TMP/f).parents[1].joinpath('cut.json').read_bytes())[1]
        check(len(raw)==193 and all(type(x)is int for x in raw),'launch')
        faces.append(raw)
    return [[[RAW]+[0]*192]*9,faces]


def wave(a):
    v=list(a)
    d=[0]*(len(v)+1)
    for k in reversed(range(1,len(v))):
        d[k-1]=2*k*v[k]+d[k+1]
    d[0]//=2
    r=[2*x+y for x,y in zip(v,d)]
    for j,t in enumerate(d[:-1]):
        if j==0:r[1]+=t
        else:
            check(t%2==0,'integral wave')
            r[j-1]+=t//2
            if j+1<len(r):r[j+1]+=t//2
    return r


def profile(name):
    return json.loads((DATA/f'bondi_stage4_{name}.json').read_bytes())


def cut(box,refined=True):
    b=profile('ray_initial')
    d=profile('refined_mode' if refined else 'raw_areal_mode')
    q=profile('quadratic_profile')
    v=wave(d['n_chebyshev']);w=wave(q['n_chebyshev'])
    rows=[]
    for f,_,_ in box['nodes']:
        u=Q(int(Path(f).parts[1]),10**13)
        y=[Q(x*RAW,1<<b['bits']) for x in b['rt_w']]
        for j,a in enumerate(v):y[j]+=a*RAW*u/d['denominator']
        for j,a in enumerate(w):y[j]+=a*RAW*u*u/(1<<q['bits'])
        rows.append(y)
    return [[[RAW]+[0]*192]*9,rows]


def traces(arr,side):
    return [[arr[i:i+193] for i in range((m*18+side)*193,((m+1)*18+side)*193,386)]
            for m in range(2)]


def jumps(box,prev,left):
    key=box['id']
    if box['previous'] is None:
        ref=cut(box) if 'cut' in key else template(box)
    else:
        z,ref=prev[box['previous']]
        width=z['hi']-z['lo']
        a,b=[(box[k]-z['lo'])/width for k in ('lo','hi')]
        check(0<=a<b<=1,'parent')
        if a!=0 or b!=1:
            arr=weights(a,b)
            ref=[[[sum(t*x for t,x in zip(w,vec)) for vec in zip(*side,strict=True)] for w in arr] for side in ref]
    result=[]
    for side,refside in zip(left,ref,strict=True):
        result.append([sum(abs(x-y) for x,y in zip(u+[0]*(len(v)-len(u)),v,strict=True))
                       for u,v in zip(side,refside,strict=True)])
    return result


def generate(out,workers,prefix):
    out.mkdir(parents=True,exist_ok=False)
    so=native(out,prefix)
    boxes=list(schedule())
    prev={}
    last={box['previous']:i for i,box in enumerate(boxes)}
    begin=time.monotonic()
    with get_context('fork').Pool(workers,initialize,(so.resolve(),)) as pool:
        with (out/'extension.ndjson').open('w') as f:
            for i,(row,res) in enumerate(zip(boxes,pool.imap(one,boxes,chunksize=2),strict=True)):
                key,ids,fields,faces=res
                check(key==row['id'],'order')
                left=traces(faces,0)
                delta=jumps(row,prev,left)
                if row['previous'] and i==last[row['previous']]:
                    del prev[row['previous']]
                if key in last:
                    prev[key]=(row,traces(faces,1))
                if key.endswith('cut0:0'):
                    (out/(key[0]+'launch.json')).write_text(json.dumps(left)+'\n')
                f.write(json.dumps([key,ids,fields,[[str(x) for x in d] for d in delta]],separators=(',',':'))+'\n')
                if i%250==0:
                    f.flush()
                    print(i,key,round(time.monotonic()-begin,1),flush=True)
    check(not prev,'unused parents')
    print(digest(out/'extension.ndjson'))


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('directory',type=Path)
    ap.add_argument('--workers',type=int,default=8)
    ap.add_argument('--gmp',default=os.environ.get('GMP_PREFIX'))
    args=ap.parse_args()
    generate(args.directory,args.workers,args.gmp)
