"""Independent verification of the implication from signed restart errors."""
from faces import read,check,atlas,HERE,DEN,SPEED
from pathlib import Path
from fractions import Fraction as Q
from flint import fmpz_mat
from functools import lru_cache
from hashlib import sha256
import argparse
import multiprocessing
from tempfile import TemporaryDirectory
import math,json,struct,subprocess


@lru_cache(None)
def restrict(j,d):
    """Exact coefficients at -1<=u<=1 on the closed piece [j/d,(j+1)/d]."""
    check(0<=j<d,'restriction')
    x=[Q(d*m,4)-2*j-1 for m in range(9)]
    matrix=[]
    for i in range(9):
        row=[Q(1)]
        for k in range(9):
            if k==i:
                continue
            row=[(u-v*x[k])/(x[i]-x[k]) for u,v in zip([0]+row,row+[0],strict=True)]
        check(all(sum(a*t**b for b,a in enumerate(row))==(i==k)
                  for k,t in enumerate(x)),'Vandermonde identity')
        matrix.append(row)
    common=math.lcm(*(v.denominator for row in matrix for v in row))
    return fmpz_mat([[int(v*common) for v in row] for row in zip(*matrix,strict=True)]),common


def ordered(x,y):
    # Exact x/y to outward binary64, using integer comparisons.
    t=x/y
    a,b=t.as_integer_ratio()
    cmp=a*y-b*x
    l=math.nextafter(t,-math.inf) if cmp>0 else t
    h=math.nextafter(t, math.inf) if cmp<0 else t
    a,b=l.as_integer_ratio()
    c,d=h.as_integer_ratio()
    check(a*y<=x*b and c*y>=x*d,'binary conversion')
    return l,h


def payload(raw,j,d,errors):
    n=(len(raw)-1)//8
    check(d%n==0 and 0<=j<d,'patch count')
    m=d//n
    patch=j//m
    mat,den=restrict(j%m,m)
    values=[]
    for field in range(2):
        nodes=fmpz_mat([a[field] for a in raw[patch*8:patch*8+9]])
        power=mat*nodes
        for val in power.entries():
            values.extend(ordered(int(val),den*DEN))
    check(len(errors)==1024 and all(0<=x<.01 for x in errors),'envelopes')
    return struct.pack('=7972d',*values,*errors)


def launch(solver,config):
    return subprocess.Popen([solver,*map(str,config)],stdin=subprocess.PIPE,stdout=subprocess.PIPE)


def attempt(process,raw,j,d,z,m):
    err=[ordered(k.numerator,k.denominator)[1] for k in [Q(z),Q(m)]]
    data=payload(raw,j,d,[err[0]]*512+[err[1]]*512)
    process.stdin.write(data)
    process.stdin.flush()
    ans=process.stdout.readline().decode().strip()
    check(ans,'solver ended')
    if ans.startswith('FAIL'):
        return ans
    row=list(map(float,ans.split()))
    check(len(row)==16 and all(map(math.isfinite,row)),'solver result')
    return row

FULL=Q('0.00050'),Q('0.00040')
TARGET=Q('0.01107995'),Q('0.0033'),Q('0.025')
ETA=1-Q('1.12e-15')
MU=Q('100.154')
EXPONENT=Q(37,100)
LATTICE=10**10
SCRATCH=HERE.parents[2]/'tmp/escape-independent/trapping'


def compile_solver(out):
    subprocess.run(['clang++','-std=c++20','-O3','-ffp-contract=off','-frounding-math',
                    str(HERE/'crossing.cpp'),'-o',str(out)],check=True)


def area(meta,j,d,row,config):
    # A finite, exact rational comparison. No floating-point powers needed.
    count,bins,nsteps=config
    step,retries,E,alpha,gap,S,H,q,s,_,_,J,*_=map(Q,row)
    check(0<step<=nsteps and step.denominator==1 and retries>=0,'step count')
    check(0<S<=s and H>0 and 0<alpha<1 and gap>0 and 0<q<8 and E>0,'regularity')
    if J>=0 or Q(57,1000)*step/nsteps>Q(647,12000):
        return None
    a,b=map(Q,meta['x'])
    x=a+(b-a)*Q(j+1,d)
    p,r=meta['speeds']
    tau=Q(12,25)+max((d-i)*p+i*r for i in (j,j+1))*Q(meta['N'],500*SPEED*d)
    term=total=Q(1)
    for i in range(1,24):
        term*=(-tau/i)
        total+=term
    check(0<tau<2 and 0<total<1,'attenuation')
    restart=E*total
    radius2=restart**2*s
    base=ETA/(MU*Q('.0000151')*x)
    check(base>1,'positive power')
    # Round the radius down first, then the complete product to its 100th root.
    def root_floor(q,n):
        s=q.numerator*LATTICE**n//q.denominator
        check(0<=s<LATTICE**n,'root range')
        l,h=0,LATTICE
        while h-l>1:
            m=(l+h)//2
            if m**n<=s:
                l=m
            else:
                h=m
        return l
    radius=root_floor(radius2,2)
    pow100=(Q(radius,2*LATTICE)**EXPONENT.denominator)*base**EXPONENT.numerator
    mass=root_floor(pow100,EXPONENT.denominator)
    return [int(restart*LATTICE),radius,mass]


def grid(group):
    if group<4:
        return 32,(8192,3072,1024)
    if group<8:
        return 64,(8192,4096,1536)
    if group<18:
        return 16,(8192,3072,896)
    if group<45:
        return 8,(4096,2048,768)
    return 16,(8192,3072,896)


def solve_group(job):
    i,solver,errors,entry=job
    meta,raw=read(i)
    check(meta==entry,'changed raw input')
    denom,default=grid(i)
    cache={}
    leaves=[]
    def cover(j,d):
        conf=default if d<128 else (16384,4096,1664)
        if d>=256:
            conf=(32768,4096,2304)
        if conf not in cache:
            cache[conf]=launch(solver,conf)
        row=attempt(cache[conf],raw,j,d,*errors)
        lower=None if isinstance(row,str) else area(meta,j,d,row,conf)
        if lower is not None and all(a>b*LATTICE for a,b in zip(lower,TARGET,strict=True)):
            leaves.append([j,d,list(conf),*row,*lower])
            return
        if d>=512:
            raise ArithmeticError((i,j,d,row,lower))
        cover(2*j,2*d)
        cover(2*j+1,2*d)
    try:
        for j in range(denom):
            cover(j,denom)
    finally:
        for process in cache.values():
            process.stdin.close()
            check(process.wait()==0,'solver failure')
    print('group',i,'leaves',len(leaves),'max denominator',max(r[1] for r in leaves),flush=True)
    return i,leaves


def rebuild(schedule,workers=6):
    SCRATCH.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=SCRATCH) as folder:
        solver=Path(folder)/'crossing'
        compile_solver(solver)
        jobs=[(i,solver,FULL,entry) for i,entry in enumerate(schedule['groups'])]
        with multiprocessing.get_context('spawn').Pool(workers) as pool:
            records=dict(pool.imap_unordered(solve_group,jobs))
    return [records[i] for i in range(47)]


def authenticate(schedule,records):
    check(len(records)==47 and len(schedule['groups'])==47 and
          schedule['speed_denominator']==SPEED,'groups or units')
    leaves=[]
    last=Q(22)
    for i,(group,rows) in enumerate(zip(schedule['groups'],records,strict=True)):
        a,b=map(Q,group['x'])
        check(group['group']==i and 0<a<b==last and group['N']>0 and
              len(group['speeds'])==2 and min(group['speeds'])>0,'atlas continuity')
        last=a
        previous=Q(0)
        for item in rows:
            check(len(item)==22,'leaf size')
            j,d,config=item[:3]
            count,bins,steps=config
            check(count in [4096,8192,16384,32768] and bins in [2048,3072,4096] and
                  0<steps<=2304 and steps%64==0,'grid geometry')
            check(type(j) is int and type(d) is int and 0<=j<d<=512 and
                  d%group['patches']==0 and Q(j,d)==previous,'leaf coverage')
            previous=Q(j+1,d)
            check(all(math.isfinite(x) for x in item[3:19]),'non-finite output')
            check(all(item[i]<=item[i+1] for i in (11,13,15,17)),'reversed interval')
            check(area(group,j,d,item[3:19],config)==item[-3:],'endpoint inequality')
            leaves.append(item)
        check(previous==1,'incomplete group')
    check(last==Q(7,32),'bottom of atlas')
    low=[min(r[i] for r in leaves) for i in (-3,-2,-1)]
    check(all(a>b*LATTICE for a,b in zip(low,TARGET,strict=True)),'lower bounds')
    fmt=lambda n:f'{n//LATTICE}.{n%LATTICE:010d}'
    return dict(result='PASS_GIVEN_SIGNED_RESTART',group_count=len(records),
        hypotheses=dict(log_L_error=str(FULL[0]),M_error=str(FULL[1]),eta_min=str(ETA),
                        mu_max=str(MU),gamma_min=str(EXPONENT)),
        leaf_count=len(leaves),steps=sum(int(r[3]) for r in leaves),
        inclusions=sum(int(r[3])*(r[2][1]+1) for r in leaves),
        retries=sum(int(r[4]) for r in leaves),
        minimum_S=min(r[8] for r in leaves),minimum_H=min(r[9] for r in leaves),
        maximum_abs_q=max(r[10] for r in leaves),
        minimum_core_slack=min(r[7] for r in leaves),maximum_alpha=max(r[6] for r in leaves),
        stop_J_upper=max(r[14] for r in leaves),
        stop_time_upper=str(max(Q(57*int(r[3]),1000*r[2][2]) for r in leaves)),
        restart_floor=fmt(low[0]),radius_floor=fmt(low[1]),mass_floor=fmt(low[2]))


def imports(path):
    # Optional 47x2 file of rigorously upper-rounded groupwise errors as rational strings.
    rows=json.loads(path.read_bytes())
    check(len(rows)==47,'group budgets')
    for pair in rows:
        check(len(pair)==2 and all(type(v) is str and 0<=Q(v)<=bound
            for v,bound in zip(pair,FULL,strict=True)),'insufficient accuracy')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--check',action='store_true',help='check saved endpoints and inputs only')
    mode.add_argument('--write',action='store_true',help='rebuild and save proof data')
    parser.add_argument('--workers',type=int,default=6)
    parser.add_argument('--errors',type=Path,help='compare supplied rational 47x2 error maxima')
    opt=parser.parse_args()
    if opt.errors:
        imports(opt.errors)
    schedule=atlas()
    check(json.loads((HERE/'atlas.json').read_bytes())==schedule,'raw inputs')
    data=HERE/'leaves.json'
    records=json.loads(data.read_bytes()) if opt.check else rebuild(schedule,opt.workers)
    report=authenticate(schedule,records)
    serial='[\n'+',\n'.join(json.dumps(group,separators=(',',':')) for group in records)+'\n]\n'
    report['leaves_sha256']=sha256(serial.encode()).hexdigest()
    report['inputs']={p:sha256((HERE/p).read_bytes()).hexdigest() for p in
                      ['atlas.json','faces.py','proof.py','crossing.cpp','interval.hpp']}
    encoded=json.dumps(report,indent=2)+'\n'
    output=HERE/'certificate.json'
    if opt.write:
        data.write_text(serial)
        output.write_text(encoded)
    else:
        check(data.read_bytes()==serial.encode() and output.read_bytes()==encoded.encode(),
              'saved proof mismatch')
    print(encoded,end='')


if __name__=='__main__':
    main()
