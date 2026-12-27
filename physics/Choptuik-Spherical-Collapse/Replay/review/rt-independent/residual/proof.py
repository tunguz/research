"""RT polynomial residual from the two raw references only."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from math import prod
import argparse,json,lzma,os,subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
INPUT=ROOT/'output/verification/inputs/rt'
HASH={'RefA.dat':'5776e6038f994e06b4b82fc638d797154f630aeee37b251058512d3cb4cd450b',
      'RefAplusB.dat':'db50272899ebff4a20bb916a3f488a72fff60fa28c0db2c221765fa150efdea9'}


def require(ok,name):
    if not ok:
        raise ValueError(name)


def proth():
    # k 2^32+1 having a primitive order 2^32 element.
    result=[]
    for k in range((1<<30)-1,1<<29,-2):
        p=(k<<32)+1
        if pow(3,(p-1)//2,p)!=p-1:continue
        z=pow(3,k,p)
        require(pow(z,1<<31,p)==p-1,'order')
        result.append((p,z))
        if len(result)==22:return result
    raise ArithmeticError('primes')


def build(out):
    flags=['-O3','-std=c++20','-pthread']
    if root:=os.environ.get('GMP_PREFIX'):
        prefix=Path(root).resolve()
        flags+=['-isystem',str(prefix/'include'),'-L'+str(prefix/'lib'),'-Wl,-rpath,'+str(prefix/'lib')]
    cmd=[os.environ.get('CXX','c++'),*flags,str(HERE/'res.cpp'),'-lgmpxx','-lgmp','-o',str(out/'compute')]
    subprocess.run(cmd,check=True)
    (out/'fields').write_text(''.join(f'{p} {z}\n' for p,z in proth()))


def calc(out,workers,sizes=(450,1350,650,41,101,70),trace=False):
    require(0<workers<=64,'workers')
    cmd=[out/'compute',out/'RefAplusB.dat',out/'RefA.dat',out/'fields',str(workers),*map(str,sizes)]
    if trace:cmd+=['trace']
    result=subprocess.run(cmd,check=True,text=True,stdout=subprocess.PIPE)
    items={}
    for row in result.stdout.splitlines():
        label,*data=row.split()
        require(label not in items,'duplicate')
        items[label]=list(map(int,data)) if label.startswith('coeff') else int(data[0])
    require(items['crt']==prod(p for p,z in proth())>48*items['mass']**2,'CRT range')
    return items


def raw(out):
    for name,digest in HASH.items():
        blob=(INPUT/name).read_bytes() if name=='RefA.dat' else lzma.decompress((INPUT/(name+'.xz')).read_bytes())
        require(sha256(blob).hexdigest()==digest,'reference source')
        (out/name).write_bytes(blob)


def q4(z):
    # Multiply each of the selected quadratic rows by four.
    a,b,c,d,e,f,g=z
    return (4*((b-d)*a-2*b*e+2*f*g),
            a*a-4*a*c+8*b*b-4*c*c,
            4*(f*f-g*g-b*b)-a*a+4*a*c,
            8*(b*f-c*g))


def column(z):
    """Seven primary kernel columns times 8, three sharp columns times 2."""
    a,b,c,d,e,f,g=z
    base=q4(z)
    for j in range(7):
        h=[int(k==j) for k in range(7)]
        twice=q4([v+w for v,w in zip(z,h)])
        yield tuple(p-q-r for p,q,r in zip(twice,base,q4(h),strict=True))
    yield (2*(b-d),a-2*c)
    yield (-a-2*e,-a+4*b-2*c)
    yield (2*(b+d),-a+4*b-2*c)


def caps():
    units=[tuple(int(i==j) for i in range(7)) for j in range(7)]
    table=[list(column(u)) for u in units]
    row_sums=[]
    for j in range(10):
        unitscale=8 if j<7 else 2
        row_sums.append(max(Q(sum(map(abs,src[j])),unitscale) for src in table))
    require(row_sums==[1,3,1,Q(1,2),1,1,1,1,2,3],'bilinear constants')
    return row_sums


def parse_coarse(data):
    # The input file is already digest-pinned. A second grammar for the
    # coarse data treats every tuple as an array of integers.
    lines=data.decode('ascii').splitlines()
    require(len(lines)==34 and lines[:6]==['mu_MultiField','DyadicQ','TwoExp -32',
              'coeff 722873400','MultiField','num_comp 4'],'coarse header')
    result=[]
    for f in range(4):
        start=6+7*f
        require(lines[start:start+6]==['Field','TwoExp -70','off_m 0','off_n 0',
                                       'num_m 41','num_n 101'],'coarse field')
        a=json.loads(lines[start+6].translate(str.maketrans('()','[]')))
        require(len(a)==41 and all(len(row)==101 for row in a),'coarse extent')
        for m,row in enumerate(a):
            for n,(real,imag) in enumerate(row):
                require(type(real) is int and type(imag) is int,'integer coefficients')
                require(not (real or imag) or ((m%2)==(f==3) and (f>0 or n%2)),'coarse parity')
                require((m>0 or imag==0) and ((f,m,n)!=(3,1,0) or real==0),'reality gauge')
        result.append(a)
    return result


def kernels(coarse):
    total=[0]*11
    for m in range(41):
        for n in range(101):
            weight=(65**m*5**n)<<((m>0)+(n>0)+6*(40-m)+2*(100-n))
            for a,b,d,f in zip(*(row[m][n] for row in coarse),strict=True):
                z=(a,0,b,0,d,0,f) if n%2 else (a,b,0,d,0,f,0)
                total[10]+=weight*sum(map(abs,z))
                for i,v in enumerate(column(z)):
                    total[i]+=weight*sum(map(abs,v))
    return [Q(x,1<<(70+6*40+2*100+(3 if i<7 else 1 if i<10 else 0)))
            for i,x in enumerate(total)]


def up(value):
    return str(Q(-(-value*2**400//1),1<<400))


def assemble(data,coarse):
    kernel=kernels(coarse)
    base_den=6*449+2*1349
    res_den=1302+6*899+2*2699
    require(Q(data['base'],1<<(70+base_den))==kernel[-1],'coarse mass crosscheck')
    require(data['scalar']==722873400,'scale')
    old=Q(data['scalar'],1<<32)
    mu=Q(data['mu'],1<<650)
    rows=[Q(data['row'+str(j)],1<<res_den) for j in range(4)]
    norms=dict(coarse=kernel[-1],primary=max(kernel[:7]),sharp=max(kernel[7:10]),
               scalar_difference=abs(mu-old),field_difference=Q(data['diff'],1<<(650+base_den)),
               residual=sum(rows))
    limits=dict(coarse=16,primary=Q(21,2),sharp=8,scalar_difference=Q(43,1<<40),
                field_difference=Q(94,1<<32),residual=Q(15312135,1<<320))
    for k,v in norms.items():
        require(0<=v<=Q(up(v))<limits[k],k)
    require(norms['field_difference']+Q(1,1<<277)<Q(1,1<<25),'sharp margin')
    mass_digest={k:sha256(str(v).encode()).hexdigest() for k,v in data.items() if k in
                 ['base','diff','row0','row1','row2','row3']}
    return dict(result='PASS_EXACT_RT_POLYNOMIAL_BOUNDS',hashes=HASH,
                mu_coarse=str(old),mu_refined=str(mu),
                norms={k:up(v) for k,v in norms.items()},rows=list(map(up,rows)),
                primary_sectors=list(map(up,kernel[:7])),sharp_sectors=list(map(up,kernel[7:10])),
                bilinear=list(map(str,caps())),
                grid=[1024,4096],primes=proth(),mass=data['mass'],crt=data['crt'],
                exact_numerator_sha256=mass_digest,
                files={name:sha256((HERE/name).read_bytes()).hexdigest()for name in ['proof.py','res.cpp']})


def generate(out,workers):
    build(out)
    raw(out)
    data=calc(out,workers)
    return assemble(data,parse_coarse((out/'RefA.dat').read_bytes()))


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--workers',type=int,default=8)
    cli.add_argument('--write',action='store_true')
    opt=cli.parse_args()
    with TemporaryDirectory(prefix='rtpoly-') as tmp:
        result=generate(Path(tmp),opt.workers)
    report=json.dumps(result,indent=2)+'\n'
    dest=HERE/'certificate.json'
    if opt.write:dest.write_text(report)
    require(dest.read_text()==report,'certificate mismatch')
    print(result['result'])
    for k,v in result['norms'].items():print(k,v)
