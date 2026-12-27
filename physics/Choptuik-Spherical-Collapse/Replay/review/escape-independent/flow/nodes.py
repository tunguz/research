"""Derive two independent schedules, then bound every raw polynomial node."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import pairwise
import argparse,ctypes as c,json,gzip,multiprocessing as mp,os,subprocess,time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
TMP=ROOT/'tmp'
PREC=140
CLOCK=1<<24
RAW=1<<104


def check(ok,why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def chart(key,j,low,high,paths,step=500,speeds=(1,1),parent=None):
    check(len(paths)==9 and low<high and min(speeds)>0,'chart')
    num=[Q(a) for a in speeds]
    nodes=[(str(p/f'{j:04d}.gz'),step,num[0]+i*(num[1]-num[0])/8) for i,p in enumerate(paths)]
    return dict(id=f'{key}:{j}',previous=parent if not j else f'{key}:{j-1}',
                lo=Q(low),hi=Q(high),nodes=nodes)


def schedule():
    late=Path('stage4-late')
    for sign in (1,-1):
        tag='p' if sign==1 else 'm'
        for code,n,count,base in [('cut',129,1,250),('start',240 if sign==1 else 120,3 if sign==1 else 1,500)]:
            for g in range(count):
                paths=[late/str(sign*(g*8+i)*(3//count)*151000000)/str(int(code=='start')) for i in range(9)]
                for j in range(n):
                    yield chart(f'{tag}{code}{g}',j,g*24//count,(g+1)*24//count,paths,base)
    edges=[Q(15,64),Q(5,16),Q(3,8)]+[Q(j*2**k,4) for k in range(6) for j in [2,3]]
    for g,(lo,hi) in enumerate(pairwise(edges)):
        paths=[Path('stage4-negative')/str(g)/str(i) for i in range(9)]
        for j in range(320 if g<3 else 275 if g<5 else 230):
            yield chart(f'm{g}',j,lo,hi,paths,speeds=(4,4),parent='mstart0:119')
    atlas=json.loads((HERE.parent/'trapping/atlas.json').read_bytes())
    hi=Q(22)
    for g,z in enumerate(atlas['groups']):
        lo,h=map(Q,z['x'])
        check(z['group']==g and h==hi and lo>0 and z['N']>0,'clock coverage')
        hi=lo
        path=Path('stage4-clock')/str(g)
        a,b=[Q(v,CLOCK) for v in z['speeds']]
        start=min([int(f.stem) for f in (TMP/path/'1_2').glob('*.gz')]+[z['N']])
        p=lo//8
        check(h<=(p+1)*8,'outside prefix')
        for j in range(z['N']):
            pieces=2 if j>=start else 1
            for part in range(pieces):
                left,right=Q(part,pieces),Q(part+1,pieces)
                tags=[str(i//pieces) if i%pieces==0 else f'{i}_2' for i in range(part*8,part*8+9)]
                row=chart(f'p{g}.{part}',j,lo+left*(h-lo),lo+right*(h-lo),
                          [path/k for k in tags],speeds=(a+left*(b-a),a+right*(b-a)),
                          parent=f'pstart{p}:239')
                if j==start:
                    row['previous']=f'p{g}.0:{j-1}'
                yield row
    check(hi==Q(7,32),'clock end')


def paths():
    jobs={}
    n=0
    for box in schedule():
        for path,h,beta in box['nodes']:
            check(jobs.setdefault(path,(h,beta))==(h,beta),'shared speed')
        n+=1
    check((n,len(jobs))==(10685,95020),'atlas totals')
    return [(key,h,b.numerator,b.denominator) for key,(h,b) in jobs.items()]


def compile_lib(folder,prefix,extra=()):
    source=HERE/'products.cpp'
    so=folder/'products.so'
    flags=['-std=c++20','-O3','-fPIC','-shared','-DPRECISION='+str(PREC)]
    if prefix:
        root=Path(prefix).resolve()
        flags.extend(['-isystem',str(root/'include'),'-L'+str(root/'lib'),'-Wl,-rpath,'+str(root/'lib')])
    subprocess.run([os.environ.get('CXX','c++'),*flags,*extra,str(source),'-lgmp','-o',str(so)],check=True)
    return so


def init(file):
    global fn
    fn=c.CDLL(str(file)).compute
    fn.argtypes=[c.c_char_p,c.c_long,c.c_long,c.c_long,c.c_char_p,c.c_size_t]
    fn.restype=c.c_int


def node(job):
    key,h,a,b=job
    raw=gzip.decompress((TMP/key).read_bytes())
    out=c.create_string_buffer(2048)
    check(b'\0' not in raw and fn(raw,h,a,b,out,len(out))==0,key)
    vals=[int(k) for k in out.value.split()]
    check(len(vals)==7 and min(vals)>=0,key)
    return [key,h,a,b,sha256(raw).hexdigest(),*vals]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    ap.add_argument('--workers',type=int,default=16)
    ap.add_argument('--gmp',default=os.environ.get('GMP_PREFIX'))
    args=ap.parse_args()
    args.directory.mkdir(exist_ok=False,parents=True)
    jobs=paths()
    so=compile_lib(args.directory,args.gmp)
    t=time.monotonic()
    with mp.get_context('fork').Pool(args.workers,init,(so.resolve(),)) as pool:
        with (args.directory/'nodes.ndjson').open('w') as f:
            for k,result in enumerate(pool.imap(node,jobs,chunksize=4),1):
                f.write(json.dumps(result,separators=(',',':'))+'\n')
                if k%500==0 or k==len(jobs):
                    f.flush()
                    print(k,round(time.monotonic()-t,1),result[0],flush=True)
    receipt={'count':k,'precision':PREC,'kernel':digest(HERE/'products.cpp'),'table':digest(args.directory/'nodes.ndjson')}
    (args.directory/'digest.json').write_text(json.dumps(receipt,indent=2)+'\n')


if __name__=='__main__':
    main()
