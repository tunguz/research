"""Full right-inverse block, integer forcing and a rational gauge column."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from hashlib import sha256
import argparse,ast,ctypes as c,json,subprocess,os,time
import numpy as np

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
INPUT=ROOT/'output/verification/inputs/rt/RefA.dat'
PIN='5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b'
MU=Q(722873400,1<<32)
T=Q(65,64)
R=Q(5,4)
DEN=1<<50
S=1<<48
PARAM=(3,1,0,0)
SPECS={'primary':(58,174,(20,60,6,25)),'sharp':(26,78,(1,1))}
PTR=c.c_void_p
I=c.c_int

def check(ok,why):
    if not ok:raise ArithmeticError(why)

def data():
    raw=INPUT.read_bytes()
    check(sha256(raw).hexdigest()==PIN,'reference')
    lines=raw.decode('ascii').splitlines()
    check(lines[:6]==['mu_MultiField','DyadicQ','TwoExp -32','coeff 722873400','MultiField','num_comp 4']
          and len(lines)==34,'record layout')
    out=[]
    for f in range(4):
        k=6+7*f
        check(lines[k:k+6]==['Field','TwoExp -70','off_m 0','off_n 0','num_m 41','num_n 101'],'shape')
        a=ast.literal_eval(lines[k+6])
        check(len(a)==41,'time')
        for m,row in enumerate(a):
            check(len(row)==101,'radius')
            for n,(x,y) in enumerate(row):
                check(type(x)is int and type(y)is int and (m or y==0),'reality')
                if m%2!=(f==3) or (not f and n%2==0):check(x==y==0,'parity')
        out.append(a)
    check(out[3][1][0][0]==0,'gauge')
    return out

def tensors(nd):
    # Twice the derivative of the selected nonlinearity, including projection.
    A,B,C,D,E,F,G=([int(i==j) for i in range(7)]for j in range(7))
    a,b,c,d,e,f,g=[np.asarray(z,dtype=np.int64)for z in (A,B,C,D,E,F,G)]
    z=0*a
    if nd==4:
        rows=[
            [2*(b-d),2*a-4*e,z,-2*a,-4*b,4*g,4*f],
            [a-2*c,8*b,-2*a-4*c,z,z,z,z],
            [-a+2*c,-4*b,2*a,z,z,4*f,-4*g],
            [z,4*f,-4*g,z,z,4*b,-4*c]]
        div=[[0,1,-1,0],[0]*4,[0,2,0,0],[0]*4,[0]*4,[0]*4,[0,0,0,2]]
    else:
        rows=[[2*b-2*d,-a-2*e,2*b+2*d],[a-2*c,4*b-2*c-a,4*b-2*c-a]]
        div=[[0,1],[0,0],[0,0]]
    kernel=np.asarray(rows).transpose(1,0,2)
    if nd==4:check((kernel==kernel.transpose(2,1,0)).all(),'polarization')
    return kernel.tolist(),div

def kernel_table(v,nd):
    kernel,div=tensors(nd)
    k=np.zeros((len(kernel),nd,41,101,2),dtype=object)
    for m,n,part in product(range(41),range(101),range(2)):
        x=[row[m][n][part] for row in v]
        row=[x[0]]+sum(([0,t]if n%2 else[t,0] for t in x[1:]),[])
        for i,r in enumerate(kernel):
            for j,coeff in enumerate(r):
                k[i,j,m,n,part]=sum(a*b for a,b in zip(row,coeff,strict=True))
    return packed(k),np.array(div,dtype=np.int32)

def packed(rows):
    return np.frombuffer(b''.join(v.to_bytes(16,'little',signed=True) for v in rows.flat),dtype=np.uint8)

def weights(kmax):
    return packed(np.array([int(S*T**a*R**b)for a in range(-40,41)
                            for b in range(101-kmax,101)],dtype=object))

def layout(M,N,H):
    m,n=M+40,N+100
    rows=[(f,i,j,h) for f in range(len(H)) for i in range(int(f==3),m,2)
           for j in range(int(f==0),n,2 if f==0 else 1) for h in range(1+(i>0))]
    rows.sort(key=lambda k:k[1]>=M or k[2]>=N)
    length=sum(i<M and j<N for f,i,j,h in rows)
    idx=np.full((len(H),m,n),-1,dtype=np.int32)
    for t,(f,i,j,h) in enumerate(rows):
        if h:check(idx[f,i,j]==t-1,'complex order')
        else:idx[f,i,j]=t
    return rows,length,idx

def parameter(v,idx,mat):
    # Solve the original upper triangular transport directly by suffix sums.
    for f in range(4):
        for m in range(int(f==3),41,2):
            js=range(99,0,-2) if f==0 else range(100,-1,-1)
            x=Q(0);y=Q(0)
            da=db=0
            for j in js:
                a,b=v[f][m][j]
                h=(j+1)*a+da
                l=(j+1)*b+db
                da+=2*j*a
                db+=2*j*b
                if j%2==0:
                    for p,cost in [(0,1 if f==1 else -1 if f==2 else 0),(1,2*(f==1)),(3,2*(f==3))]:
                        if cost:
                            for u,t in enumerate(range(j+1,101,2)):
                                h+=2*cost*(-1)**u*v[p][m][t][0]
                                l+=2*cost*(-1)**u*v[p][m][t][1]
                d=MU*(j+1);r=Q(m,2)
                c,e=h-x,l-y
                a=(d*c+r*e)/(d*d+r*r)
                b=(d*e-r*c)/(d*d+r*r)
                check(d*a-r*b+x==h and r*a+d*b+y==l,'transport')
                x+=2*j*MU*a
                y+=2*j*MU*b
                factor=T**m*R**j*(2 if m else 1)*(2 if j else 1)*Q(DEN,1<<70)
                row=idx[f,m,j]
                mat[row]=round(factor*a)
                if m:mat[row+1]=round(factor*b)
                else:check(not b,'imaginary zero mode')

def native(folder,name):
    path=folder/(name+'.so')
    subprocess.run([os.getenv('CXX','c++'),'-std=c++20','-O3','-fPIC','-shared','-pthread',
                    str(HERE/(name+'.cpp')),'-o',str(path)],check=True)
    return c.CDLL(str(path.resolve()))

def make(folder,jobs,spec):
    M,N,H=spec
    check(0<jobs<=64 and 2<=M<=64 and 2<=N<=192,'matrix dimensions')
    v=data()
    rows,n,idx=layout(*spec)
    r=len(rows)
    lookup=np.array(rows[:n],dtype=np.int32)
    col=rows.index(PARAM) if len(H)==4 else -1
    coeff,gamma=kernel_table(v,len(H))
    grid=weights(N+100)
    check(np.little_endian and 0<n<=40000 and r<110000,'matrix layout')
    lib=native(folder,'matrix')
    lib.construct.argtypes=[I]*6+[PTR]*7+[I]
    block=np.zeros((n,r),dtype=np.int64)
    eps=np.zeros(n,dtype=np.int64)
    err=lib.construct(M+40,N+100,len(H),r,n,col,*(x.ctypes.data for x in
                      [idx,lookup,coeff,grid,gamma,block,eps]),jobs)
    check(err==-1,('column failure',err))
    if col>=0:parameter(v,idx,block[col])
    return block,eps,rows

def write(dest,jobs,tag):
    start=time.monotonic()
    dest.mkdir(exist_ok=True,parents=True)
    print('building',tag,flush=True)
    a,e,k=make(dest,jobs,SPECS[tag])
    print('full',a.shape,int(e.max()),round(time.monotonic()-start,1),flush=True)
    np.save(dest/'block.npy',a)
    np.save(dest/'loss.npy',e)
    print('saved',tag,round(time.monotonic()-start,1),flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('folder',type=Path)
    cli.add_argument('tag',choices=SPECS)
    cli.add_argument('--workers',type=int,default=12)
    args=cli.parse_args()
    write(args.folder,args.workers,args.tag)
