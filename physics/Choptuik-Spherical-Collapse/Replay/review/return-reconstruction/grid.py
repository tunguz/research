"""Direct RT-to-slab coefficient synthesis. All estimates use integers or rationals."""
from fractions import Fraction as F
from math import factorial,isqrt
from hashlib import sha256
from pathlib import Path
import lzma,json,struct,argparse

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
TABLE=ROOT/'output/verification/inputs/rt/RefAplusB.dat.xz'
PIN='db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'
RAW=1<<650
EPS=F(1,1<<277)
Q=1<<168
P=1<<60
C=1<<44
D=1<<34
M=116
N=199


def check(ok,msg):
    if not ok:raise ValueError(msg)


def digest(path):
    with path.open('rb') as f:
        from hashlib import file_digest
        return file_digest(f,'sha256').hexdigest()


def dump(path,data):
    path.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')


def read(path):
    return json.loads(path.read_bytes())


def near(n,d):
    return (n+d//2)//d


def ceil(x):
    return -(-x//1)


def reference():
    payload=lzma.decompress(TABLE.read_bytes())
    check(sha256(payload).hexdigest()==PIN,'refined RT')
    lines=payload.splitlines()
    check(len(lines)==34 and lines[2]==b'TwoExp -650' and lines[5]==b'num_comp 4','header')
    nu=F(int(lines[3].split()[1]),RAW)
    check(F('.168')<nu-EPS<nu+EPS<F('.169'),'nu')
    fields={}
    for comp in (2,4):
        i=6+7*(comp-1)
        check(lines[i+1:i+6]==[b'TwoExp -650',b'off_m 0',b'off_n 0',b'num_m 450',b'num_n 1350'],
              'RT indices')
        # Convert the parenthesized integer arrays to JSON arrays.
        rows=json.loads(lines[i+6].translate(bytes.maketrans(b'()',b'[]')))
        check(len(rows)==450 and all(len(r)==1350 for r in rows),'dimensions')
        field={}
        for m,r in enumerate(rows):
            if m%2!=int(comp==4):
                check(all(v==[0,0] for v in r),'parity')
                continue
            scale=1+int(m>0)
            check(all(type(x)==type(y)==int and (m or not y) for x,y in r),'modes')
            field[m]=[(scale*(1+int(j>0))*x,scale*(1+int(j>0))*y)
                      for j,(x,y) in enumerate(r)]
        fields[comp]=field
    return nu,fields


def center(lo,hi,scale):
    x=round(scale*(lo+hi)/2)
    check(lo<=hi and hi*scale-1<=x<=lo*scale+1,'scalar accuracy')
    return x


def constants(nu):
    # atan(1/2)+atan(1/3)=pi/4, log(2)=2 atanh(1/3)
    def atan(n):
        s=sum(F((-1)**j,n**(2*j+1)*(2*j+1)) for j in range(92))
        return s,s+F(1,185*n**185)
    pi=tuple(4*(x+y) for x,y in zip(atan(2),atan(3)))
    a=sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(60))
    log2=(a,a+F(3,121*3**121))
    ell=(log2[0]/(nu+EPS),log2[1]/(nu-EPS))
    check(0<ell[0]<ell[1]<5 and 0<pi[0]<pi[1]<4,'constants')
    return [nu-EPS,nu+EPS],log2,ell,pi


def seed(bounds,divisor,direction):
    # Evaluate exp(u) for a real increment or exp(i u) for an angle.
    # direction=0 for a real step, +/-1 otherwise.
    k=center(*bounds,Q)
    t=F(k,Q*divisor)
    check(0<t<F(1,16),'small increment')
    terms=[t**i/factorial(i) for i in range(33)]
    check(2*t**33*Q<factorial(33),'Taylor remainder')
    if not direction:return round(sum(terms)*Q),0
    x=sum(terms[::4])-sum(terms[2::4])
    y=sum(terms[1::4])-sum(terms[3::4])
    return round(x*Q),direction*round(y*Q)


def product(x,y):
    a,b=x
    c,d=y
    return near(a*c-b*d,Q),near(a*d+b*c,Q)


def phases(inc,n,backward=False):
    base=(Q,0)
    out=[]
    for i in range(n+1):
        row=[]
        a,b=Q,0
        for j in range(M+1):
            row.extend((near(a*P,Q),near(b*P,Q)))
            a,b=product((a,b),base)
        out.append(row)
        base=product(base,inc)
    return list(reversed(out)) if backward else out


def real_mesh(lg,n):
    step=seed(lg,n,0)[0]
    p=[Q]
    for j in range(n):p.append(near(step*p[-1],Q))
    return p


def spatial(power):
    x=Q-power
    a,b=Q,x
    out=[]
    for _ in range(N+1):
        out.append(near(a*P,Q))
        a,b=b,near(2*b*x,Q)-a
    return out


def derivative(v):
    # Coefficients of (xi-1) d/dxi by a signed tail recurrence.
    tail=0
    out=[0]*len(v)
    for j in range(len(v)-1,-1,-1):
        t=j*v[j]
        out[j]=t+(2 if j else 1)*tail
        tail=-tail-t
    return out


def coefficients(field,L,H):
    # Use denominator RAW*(2Q)^k k! for every retained jet at order k.
    layers=[[] for k in range(5)]
    masses=[0]*7
    second=[0]*7
    errors=[F(0)]*7
    rem=[0]*7
    for m,raw in field.items():
        for j in range(N+1 if m<=M else 0,len(raw)):
            a,b=raw[j]
            v=abs(a)+abs(b)
            if not v:continue
            factor=3*m+2*j*j
            for k in range(7):
                rem[k]+=v
                v*=factor
        if m>M:continue
        x,y=map(list,zip(*raw[:N+1]))
        err=0
        den=RAW
        for k in range(7):
            mass=sum(map(abs,x))+sum(map(abs,y))
            masses[k]+=mass
            second[k]+=mass*m*m
            errors[k]+=F(err,den)
            if k<5:
                layers[k].append([m]+[near(v*C,den) for v in x+y])
            if k<6:
                # Exact recurrence for the model with the two scalar centers.
                err=2*Q*(2*N*N+3*m)*err+(4*N*N+m)*mass
                den*=2*Q*(k+1)
                dx,dy=derivative(x),derivative(y)
                x,y=([2*L*a-H*m*b for a,b in zip(dx,y)],
                     [2*L*b+H*m*a for a,b in zip(x,dy)])
    for k in range(7):
        den=RAW*(2*Q)**k*factorial(k)
        masses[k]=F(masses[k],den)
        second[k]=F(second[k],4*den)
        errors[k]+=F(rem[k],RAW*factorial(k))
        corr=1 if not k else 2**(k-1)*(195**k+50**k*factorial(2*k)//factorial(k))
        errors[k]+=EPS*corr
        check(masses[k]<9000,'synthesis mass')
    return layers,masses,second,errors


def build(out,nt,nr):
    check(128<=nt<=16384 and 128<=nr<=8192,'mesh range')
    out.mkdir(exist_ok=False,parents=True)
    nu,fields=reference()
    vel,lg,ell,pi=constants(nu)
    L,H=center(*lg,Q),center(*ell,Q)
    step2=(pi[1]/nt)**2/2
    machine=F(1,10**8)
    report={}
    with (out/'synthesis.bin').open('wb') as f:
        def put(*values):
            f.write(struct.pack('<%dq'%len(values),*values))
        put(nr,nt,N,M,center(*vel,D),center(*lg,D),center(*ell,D),isqrt(D*D//2))
        for a in phases(seed(pi,nt,1),nt):put(*a)
        p=real_mesh(lg,nr)
        for i,a in enumerate(phases(seed(ell,2*nr,-1),nr,True)):
            put(*a,*spatial(p[i]),near(p[nr-i]*D,Q))
        moment=tail=0
        for m,row in fields[2].items():
            a,b=map(sum,zip(*row))
            if m<=M:
                put(near(a*C,RAW),near(b*C,RAW))
                moment+=(abs(a)+abs(b))*m*m
            else:tail+=abs(a)+abs(b)
        clock_error=ceil(D*(machine+F(tail,RAW)+EPS+step2*F(moment,4*RAW)))
        put(clock_error)
        for comp in (2,4):
            layers,mass,second,loss=coefficients(fields[comp],L,H)
            fees=[]
            for k,rows in enumerate(layers):
                for row in rows:put(*row)
                charge=loss[k]+machine+step2*(second[k]+(M//2)**2*loss[k])
                charge+=F((k+1)*(k+2),8*nr*nr)*(mass[k+2]+loss[k+2])
                fees.append(ceil(D*charge))
                put(fees[-1])
            report[comp]=dict(mass_upper=list(map(ceil,mass)),
                              errors_2m96=[ceil(x*(1<<96)) for x in loss],cell_fees=fees)
    dump(out/'grid.json',dict(nt=nt,nr=nr,raw_sha256=PIN,scale=D,clock_fee=clock_error,
                              fields=report,synthesis_sha256=digest(out/'synthesis.bin')))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--nt',type=int,default=16384)
    p.add_argument('--nr',type=int,default=8192)
    build(**vars(p.parse_args()))
