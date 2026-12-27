"""Integrated comparison driver, using raw proposals and the fresh residuals."""
import argparse,ctypes as c,sys,time,math,os,subprocess,json,gzip
from fractions import Fraction as Q
from pathlib import Path
from math import nextafter
from hashlib import sha256
from decimal import Decimal
from nodes import HERE,TMP,schedule,check,RAW,digest
from launch import initial,ceiling,polygon

D=c.c_double
PTR=c.POINTER(D)
COLS=['constant','normalized','input','unit']


def build(folder):
    for name in ['range','sweep']:
        source=HERE/(name+'.cpp')
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3','-ffp-contract=off',
                        '-frounding-math','-shared','-fPIC',str(source),'-o',str(folder/(name+'.so'))],check=True)


def setup(folder):
    global ranges,sweep,boxes,costs,hashes
    ranges=c.CDLL(str((folder/'range.so').resolve())).ranges
    ranges.argtypes=[c.POINTER(c.c_char_p)]+[c.c_int]*4+[PTR]
    sweep=c.CDLL(str((folder/'sweep.so').resolve())).sweep
    sweep.argtypes=[c.c_int]*4+[PTR]*8+[c.c_int]
    boxes={v['id']:v for v in schedule()}
    costs=json.loads((folder/'cost.json').read_bytes())
    hashes={x[0]:x[1] for x in map(json.loads,(folder/'extend/extension.ndjson').open())}


def raw(row,base=False):
    inputs=[]
    for (f,h,b),s in zip(row['nodes'],hashes[row['id']],strict=True):
        x=gzip.decompress((TMP/f).read_bytes())
        check(sha256(x).hexdigest()==s,'proposal change')
        inputs.append(x)
    if base:inputs=[inputs[0]]*9
    return (c.c_char_p*9)(*inputs)


def times(start,step,sub):
    result=[]
    for j in range(sub):
        for i in [j,j+1,None]:
            u,v=(a/Q(sub) for a in step) if i is None else (
                b+a*i/sub for b,a in zip(start,step,strict=True))
            x=float(u)
            if x>u:x=nextafter(x,-math.inf)
            check(0<=x<=u<=v,'time interval')
            result.extend([x,ceiling(v)])
    return (D*len(result))(*result)


def info(key,part=0,parts=1):
    row=boxes[key]
    _,h,a=row['nodes'][0];z=row['nodes'][-1][-1]
    j=int(key.split(':')[1])
    speeds=sorted([a+(z-a)*Q(k,parts) for k in (part,part+1)])
    step=[v/h for v in speeds]
    offset=Q(0) if 'start' in key or 'cut' in key else Q(120 if key[0]=='m' else 240,500)
    return [offset+j*v for v in step],step


def textup(v):
    check(math.isfinite(v),'finite comparison')
    return str(Decimal.from_float(v))


def run(key,packet,state,n,o,sub,weights,guard,part=0,parts=1):
    m=len(weights)
    box=(D*(sub*n*14))()
    check(ranges(packet,n,sub,part,parts,box)==0,'ranges '+key)
    rates=(D*11)(*[ceiling(Q(cst,costs['scale'])) for cst in costs['rows'][key]])
    hor=times(*info(key,part,parts),sub)
    caps=(D*m)(*map(ceiling,weights))
    output=(D*(2*m*n))()
    stats=(D*24)()
    stats[9]=stats[16]=stats[20]=10000.
    ans=(D*(2*m*o)).from_buffer_copy(state)
    rc=sweep(n,o,sub,m,box,rates,hor,(D*1)(guard),caps,ans,output,stats,1)
    if rc:raise ArithmeticError(key,part,parts,rc,stats[8],guard)
    return ans,output,list(stats)


def cut_run(folder,side,sub=4,save=False):
    base=side=='base'
    tag='m' if side=='negative' else 'p'
    n,o=1024,4096
    weights=[Q(1),Q(int(not base)),Q('1e-11')]
    if base:weights.append(Q(0))
    columns=len(weights)
    state=(D*(2*o*columns))()
    first=initial(boxes[tag+'cut0:0'],folder/'extend',o)
    for j,data in enumerate(first):
        for i,(l,m) in enumerate(zip(*data,strict=True)):
            state[2*(j*o+i)]=l
            state[2*(j*o+i)+1]=m
    for i,v in enumerate(polygon(o)):state[4*o+2*i+1]=v
    begin=time.monotonic()
    peak=[0.]*24
    peak[9]=peak[16]=peak[20]=10000.
    guard=ceiling(Q('1.1e-9') if base else Q('1e-9'))
    for j in range(129):
        key=f'{tag}cut0:{j}'
        p=raw(boxes[key],base)
        state,terminal,stats=run(key,p,state,n,o,sub,weights,guard)
        for k,v in enumerate(stats):peak[k]=(min if k in (9,16,20) else max)(peak[k],v)
        if j%20==0 or j==128:print(side,j,round(time.monotonic()-begin,2),peak,flush=True)
    record={'guard':textup(guard),'peaks':list(map(textup,peak[:8])),'domain':list(map(textup,peak[8:])),'subdivisions':sub}
    for j in range(columns):
        record[COLS[j]]=[[textup(terminal[(j*n+i)*2+k]) for i in range(n)] for k in range(2)]
    name='base' if base else 'cut_'+side
    path=(HERE if save else folder)/(name+'.json')
    path.write_text(json.dumps(record,indent=1)+'\n')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    ap.add_argument('mode',choices=['compile','base','positive','negative'])
    ap.add_argument('--sub',type=int,default=4)
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    if args.mode=='compile':build(args.directory)
    else:
        setup(args.directory)
        cut_run(args.directory,args.mode,args.sub,args.save)
