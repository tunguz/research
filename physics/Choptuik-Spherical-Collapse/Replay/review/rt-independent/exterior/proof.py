"""Independent high input columns for the RT linearized and constraint equations."""
import argparse,ctypes as C,json,os,multiprocessing,subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction as Q
from hashlib import sha256
from ast import literal_eval
from itertools import product

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
RAW=ROOT/'output/verification/inputs/rt/RefA.dat'
HASH='5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b'
MU=Q(722873400,2**32)
R=Q(5,4)
B=Q(65,64)
COLUMNS=[0,1,1,2,2,3,3]
N_PARITY=[1,0,1,0,1,0,1]
M_PARITY=[0,0,0,0,0,1,1]
SETS={'primary':([58,174],[20,60,6,25]),'sharp':([26,78],[1,1])}
T=121
M_MAX,N_MAX=800,2400
SCALE=2**39
PREC=2**36
FREQ=2**30

def check(ok,why):
    if not ok:
        raise ValueError(why)

def ceil(x):return -(-x.numerator//x.denominator)
def upper(x):return str(ceil(x*10**15))+'e-15'

def coarse():
    raw=RAW.read_bytes()
    check(sha256(raw).hexdigest()==HASH,'coarse dyadics')
    text=raw.decode('ascii').splitlines()
    check(len(text)==34 and text[:6]==['mu_MultiField','DyadicQ','TwoExp -32','coeff 722873400',
                                          'MultiField','num_comp 4'],'coarse header')
    fields=[]
    for j in range(4):
        i=6+7*j
        check(text[i:i+6]==['Field','TwoExp -70','off_m 0','off_n 0','num_m 41','num_n 101'],'header')
        a=literal_eval(text[i+6])
        check(len(a)==41 and all(len(row)==101 for row in a),'coarse shape')
        for m,row in enumerate(a):
            for n,(x,y) in enumerate(row):
                check(type(x) is type(y) is int and (m or y==0),'Fourier reality')
                if m%2!=(j==3) or (j==0 and n%2==0):
                    check(x==y==0,'invalid parity')
        fields.append(a)
    return fields

def matrix(sharp=False):
    # Coefficients of twice each signed convolution kernel.
    if sharp:
        return [[[0,2,0,-2,0,0,0],[1,0,-2,0,0,0,0]],
                [[-1,0,0,0,-2,0,0],[-1,4,-2,0,0,0,0]],
                [[0,2,0,2,0,0,0],[-1,4,-2,0,0,0,0]]]
    # Differentiate 4 times the selected quadratic rows. Each tuple is
    # (multiplier, first factor, second factor) on the seven sectors.
    poly=[[(4,1,0),(-4,3,0),(-8,1,4),(8,5,6)],
          [(1,0,0),(-4,0,2),(8,1,1),(-4,2,2)],
          [(4,5,5),(-4,6,6),(-4,1,1),(-1,0,0),(4,0,2)],
          [(8,1,5),(-8,2,6)]]
    out=[[[0]*7 for _ in range(4)] for _ in range(7)]
    for row,terms in enumerate(poly):
        for coef,i,j in terms:
            out[i][row][j]+=coef
            out[j][row][i]+=coef
    check(all(z%2==0 for h in out for r in h for z in r),'integral derivative')
    return [[[v//2 for v in r]for r in h]for h in out]

def division(sharp):
    if sharp:return [[0,1],[0,0],[0,0]]
    return [[0,1,-1,0],[0,0,0,0],[0,2,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,2]]

def source(fields):
    # Two arrays of seven integer sectors for each displacement.
    data={}
    for m,n in product(range(-40,41),range(101)):
        xy=[[0]*7 for _ in range(2)]
        for j,(field,par) in enumerate(zip(COLUMNS,N_PARITY,strict=True)):
            if n%2==par:
                x,y=fields[field][abs(m)][n]
                xy[0][j]=x
                xy[1][j]=y if m>=0 else -y
        data[m,n]=xy
    return data

def profiles(src,sharp,idx,H):
    conv=matrix(sharp)[idx]
    gamma=division(sharp)[idx]
    times=[B**m for m in range(41)]
    space=[R**n for n in range(101)]
    scale={k:SCALE*R**k/2**71 for k in range(-T,101)}
    # Direct and radial-mirrored forcing are taken from one table.
    table=[];meta=[];costs=[]
    omitted=outer=Q(0)
    threshold=min(Q(M_MAX-40,2),MU*(N_MAX-T-1))
    for j,(row,y,w) in enumerate(zip(conv,gamma,H,strict=True)):
        h=2 if not j else 1
        mass=Q(0)
        for a in range(-40,41):
            values=[]
            for n in range(101):
                x,z=[sum(v*c for v,c in zip(axis,row)) for axis in src[a,n]]
                if x or z:
                    check(((j!=0 or (N_PARITY[idx]+n)%2==1)
                        and (M_PARITY[idx]+a)%2==(j==3)),'kernel parity')
                    mass+=(abs(x)+abs(z))*times[abs(a)]*space[n]*(1+(n!=0))
                values.append((x,z))
            if not any(x or z for x,z in values) and (a or not y):
                continue
            meta.extend([h,a,w])
            for b0 in range(-T,101):
                x,z=values[abs(b0)] if abs(b0)<=100 else (0,0)
                if a==0 and b0<0 and b0%2:
                    j0=(-b0-1)//2
                    x+=y*((-1)**j0)*(722873400<<40)
                table.extend([(scale[b0]*x)//1,(scale[b0]*z)//1])
        mass/=2**71
        rho=R**(-h)
        gain=Q(3,2)*(1+rho)/(1-rho)
        div=2*MU*abs(y)/(1-R**(-2))
        factor=Q(w,H[COLUMNS[idx]])
        outer+=factor*gain*(mass+div/R)/threshold
        omitted+=factor*gain*div*R**(-T-2)/MU
        costs.append(upper(mass))
    check(max(map(abs,table))<2**47,'profile capacity')
    check(len(table)==len(meta)//3*2*(101+T),'packed')
    return table,meta,costs,outer,omitted

def compile_solver(folder,sanitize=False):
    path=Path(folder)/'box.so'
    compiler=os.environ.get('CXX','clang++')
    extra=['-fsanitize=undefined','-fsanitize-trap=undefined'] if sanitize else []
    subprocess.run([compiler,'-std=c++20','-fPIC','-shared','-O3','-ffp-contract=off',*extra,
                    str(HERE/'box.cpp'),'-o',str(path)],check=True)
    return path

I=C.c_int64
def packed(a):return (I*len(a))(*a)

def load(path):
    f=C.CDLL(str(path.resolve())).box
    f.argtypes=[C.c_int]*6+[C.POINTER(I)]*4
    f.restype=I
    return f

def bind(f,table,meta,weight):
    args=(weight,len(meta)//3,packed(table),packed(meta),
          packed([(R**(-2*i)*2**48)//1 for i in range(101)]),
          packed([ceil(B**i*FREQ)for i in range(-40,41)]))
    def bound(l,r,p,q):
        z=f(l,r,p,q,*args)
        check(z>=0,'box failure')
        return z
    return bound

def blocks(low,high,mp,np):
    def interval(a,b,parity):
        x=a+(a+parity)%2
        return x,b-1-(b-1+parity)%2
    for start,end,p,q in [(0,M_MAX,high,N_MAX),(low,M_MAX,0,high)]:
        l,r=interval(start,end,mp)
        x,y=interval(p,q,np)
        for n in range(x,min(y,T+1)+1,2):
            yield l,r,n,n
        i=max(x,T+2+((T+2+np)%2))
        if i<=y:yield l,r,i,y

def sweep(f,cut,idx):
    threshold=Q('.72')
    target=threshold*PREC
    def split(l,r,p,q):
        z=f(l,r,p,q)
        if z<=target or l==r and p==q:
            yield l,r,p,q,z
        elif (r-l)*2 > q-p:
            mid=l+2*((r-l)//4)
            yield from split(l,mid,p,q)
            yield from split(mid+2,r,p,q)
        else:
            mid=p+2*((q-p)//4)
            yield from split(l,r,p,mid)
            yield from split(l,r,mid+2,q)
    return [leaf for block in blocks(*cut,M_PARITY[idx],N_PARITY[idx])
                    for leaf in split(*block)]

def certify(cut,idx,leaves):
    m,n=cut
    # Sweep n-index coordinate, using a bitset to prove disjointness.
    mp,np=M_PARITY[idx],N_PARITY[idx]
    seen=[0]*(N_MAX//2)
    count=0
    for l,r,p,q,u in leaves:
        check(0<=l<=r<M_MAX and 0<=p<=q<N_MAX and 0<=u and (p>T+1 or q==p) and
              l%2==r%2==mp and p%2==q%2==np and (l>=m or p>=n),'leaf domain')
        mask=((1<<((r-l)//2+1))-1)<<(l//2)
        for i in range(p//2,q//2+1):
            check(not seen[i]&mask,'overlap')
            seen[i]|=mask
        count+=((r-l)+2-(l==0))*((q-p)//2+1)
    full=(1<<(M_MAX//2))-1
    left=(1<<(m//2))-1
    check(all(z==(full^left if j<n//2 else full) for j,z in enumerate(seen)),'missing input')
    check(count==(M_MAX-(mp==0))*(N_MAX//2)-(m-(mp==0))*(n//2),'real input count')
    return count

def run(job):
    so,name,idx=job
    cut,H=SETS[name]
    sharp=name=='sharp'
    raw=coarse()
    table,meta,norms,outer,tail=profiles(source(raw),sharp,idx,H)
    check(outer<Q('.94') and tail<Q('1e-5'),('infinite region',name,idx,upper(outer),upper(tail)))
    f=bind(load(so),table,meta,H[COLUMNS[idx]])
    leaves=sweep(f,cut,idx)
    count=certify(cut,idx,leaves)
    worst=max(leaves,key=lambda t:t[-1])
    finite=Q(worst[-1],PREC)
    value=max(finite,outer)+tail
    print(name,idx,len(leaves),upper(value),worst,flush=True)
    check(value<Q('.98'),('large norm',name,idx,value))
    return leaves,dict(norms=norms,far=upper(outer),tail=upper(tail),largest=worst,
                       boxes=len(leaves),finite_columns=count,bound=upper(value))

def make(workers,sanitize=False):
    jobs=[(name,i)for name in SETS for i in range(len(matrix(name=='sharp')))]
    with TemporaryDirectory() as folder:
        so=compile_solver(folder,sanitize)
        with multiprocessing.get_context('fork').Pool(workers) as pool:
            results=pool.map(run,[(so,*job) for job in jobs])
    leaves={}
    record=dict(status='PASS_EXTERIOR_COLUMNS',source=HASH,mu=str(MU),time=str(B),space=str(R),
                rectangle=[M_MAX,N_MAX],last_shift=T,cost_units=PREC)
    for name,(cut,H) in SETS.items():
        pairs=[res for (case,_),res in zip(jobs,results,strict=True) if case==name]
        leaves[name]=[pair[0] for pair in pairs]
        families=[pair[1] for pair in pairs]
        record[name]=dict(cut=cut,weights=H,bound=max((z['bound'] for z in families),key=Q),
                          finite_columns=sum(z['finite_columns']for z in families),
                          families=families,stencils=matrix(name=='sharp'),division=division(name=='sharp'))
    blob=(json.dumps(leaves,separators=(',',':'))+'\n').encode()
    record['leaves_sha256']=sha256(blob).hexdigest()
    return blob,(json.dumps(record,indent=2)+'\n').encode()

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--workers',type=int,default=6)
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--sanitize',action='store_true')
    args=ap.parse_args()
    for name,out in zip(['leaves.json','certificate.json'],make(args.workers,args.sanitize),strict=True):
        path=HERE/name
        if args.write:path.write_bytes(out)
        check(path.read_bytes()==out,'changed '+name)
