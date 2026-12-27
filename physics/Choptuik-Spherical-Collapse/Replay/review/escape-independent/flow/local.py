"""Shape comparison, absolute and vanishing to second order."""
from pathlib import Path
from fractions import Fraction as Q
import json,ctypes as c,os,subprocess,argparse,sys,time,gzip
import solve as s
from solve import D,PTR,ceiling,textup
from shape import T,grid,tail
from shape_nodes import path
from nodes import HERE,TMP,check,sha256

A=Q('3.63e-14')
OFFSET=Q('2e-25')
N=1024
O=4096

def build(folder):
    txt=(HERE/'range.cpp').read_text()
    for a,b in [('K=17,J=193','K=24,J=273'),('p-32','p-31'),('q<=46','q<=76'),('p-104','p-164'),
                ('double m[9][9];matrix(part,parts,m);','double m[9][9]={};m[0][0]=1;')]:
        check(txt.count(a)==1,'conversion '+a)
        txt=txt.replace(a,b)
    txt=txt.replace('h<9;','h<1;').replace('a<9;','a<1;')
    src=folder/'local_range.cpp'
    src.write_text(txt)
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++20','-O3','-ffp-contract=off',
            '-frounding-math','-shared','-fPIC','-I'+str(HERE),str(src),str(HERE/'local.cpp'),
            '-o',str(folder/'local.so')],check=True)

def setup(folder):
    global ranges,widen,sweep
    lib=c.CDLL(str((folder/'local.so').resolve()))
    ranges,widen,sweep=lib.ranges,lib.widen,lib.sweep
    ranges.argtypes=[c.POINTER(c.c_char_p)]+[c.c_int]*4+[PTR]
    widen.argtypes=[c.c_int]*2+[PTR]*5
    sweep.argtypes=[c.c_int]*4+[PTR]*8+[c.c_int]

def tensor(table):
    return [[Q(x,grid) for x in row] for row in table]

def put(arr):
    return (D*len(arr))(*[ceiling(x) for x in arr])

def packet(j,slab,sub):
    zero=gzip.decompress((TMP/path(j,0)).read_bytes())
    check(sha256(zero).hexdigest()==slab['raw'][2],'centre')
    box=(D*(sub*N*14))()
    check(ranges((c.c_char_p*9)(*([zero]*9)),N,sub,0,1,box)==0,'shape box')
    return box

def prices(mode,slab,j,e0,e1):
    p=tensor(slab['mass'])
    err=tensor(slab['errors'])
    r=T if mode=='predecessor' else A if mode=='small' else Q(0)
    extra=[sum(c[i]*r**i for i in range(1,5)) for c in p]
    if mode=='predecessor':
        # 2 sqrt(d) >= 8e-13
        check(4*OFFSET>=Q('8e-13')**2,'Young')
        return [(T*T+OFFSET)*(a/OFFSET+b/Q('8e-13')+d) for a,b,d in err],extra
    if mode=='zero':
        return [a[0] for a in err],extra
    first=mode=='first'
    new=[list(row) for row in p]
    for i in range(8):
        new[i][0]+=e0[j][i]
        extra[i]+=e0[j][i]
        if not first:
            new[i][1]+=e1[j][i]
            extra[i]+=r*e1[j][i]
    result=[row[1] if first else row[2]*A*A for row in err]
    for i,(u,v) in enumerate(zip(tail(new),tail(p),strict=True)):
        if first:result[i]+=u[1]-v[1]
        else:result[i]+=sum((u[k]-v[k])*A**k for k in range(2,len(u)))
    return result,extra

def run(folder,mode,sub,save,e0=None,e1=None):
    slabs=json.loads((folder/'coeff.json').read_bytes())
    check(len(slabs)==129,'shape length')
    active=mode in ('small','predecessor')
    norm=(T*T+OFFSET if mode=='predecessor' else A*A) if active else Q(1)
    cols=3 if active else 1
    state=(D*(cols*2*O))()
    for i,v in enumerate(s.polygon(O)):
        if active:state[4*O+2*i+1]=v
        elif mode=='first':state[2*i+1]=ceiling(105*Q('1.85e-17')*Q(v))
        else:state[2*i+1]=ceiling(Q('2e-39'))
    guard=put([Q('1e-9')])
    weights=put([Q(1),Q(0),Q('1e-11')])
    peak=[0.]*24
    peak[9]=peak[16]=peak[20]=10000.
    start=time.monotonic()
    delta=[]
    for j,slab in enumerate(slabs):
        charges,extra=prices(mode,slab,j,e0,e1)
        box=packet(j,slab,sub)
        rates=put(charges+[Q(0)]*2)
        hor=s.times([Q(j,250)]*2,[Q(1,250)]*2,sub)
        check(widen(N,sub,box,rates,put(extra),None,None)==0,'proposal')
        output=(D*(2*cols*N))()
        stats=(D*24)()
        stats[9]=stats[16]=stats[20]=10000.
        rc=sweep(N,O,sub,cols,box,rates,hor,guard,weights,state,output,stats,1)
        check(rc==0,(j,mode,rc,stats[8]))
        if not active:
            out=(D*8)()
            check(widen(N,sub,box,rates,put([0]*7),put([stats[8]]),out)==0,'field corrections')
            delta.append(list(map(Q,out)))
        for k,v in enumerate(stats):peak[k]=(min if k in (9,16,20) else max)(peak[k],v)
        if j%32==0:print(j,mode,round(time.monotonic()-start,2),[x/float(norm)for x in peak[:2]],peak[4:18],flush=True)
    if not active:
        return delta
    zero=['0']*N
    def upper(x):return textup(ceiling(Q(x)/norm))
    record=dict(guard=textup(guard[0]),subdivisions=sub,domain=list(map(textup,peak[8:])),
                peaks=['0']*4+[upper(v) for v in peak[:2]]+list(map(textup,peak[4:6])),
                constant=[zero,zero],normalized=[zero,zero],
                d='2e-25' if mode=='predecessor' else '0',radius=str(T if mode=='predecessor' else A))
    for k in range(2):
        record.setdefault('forcing',[]).append([upper(v)for v in output[k:2*N:2]])
        record.setdefault('input',[]).append([textup(x)for x in output[4*N+k:6*N:2]])
    if mode=='small':
        for key,vals in [('base',e0),('tangent',e1)]:
            record[key]=[textup(float(max(v)))for v in zip(*vals,strict=True)]
    print('terminal',[max(map(float,x))for x in record['forcing']],flush=True)
    ((HERE if save else folder)/(mode+'.json')).write_text(json.dumps(record,indent=1)+'\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder',type=Path)
    ap.add_argument('mode',choices=['build','predecessor','small'])
    ap.add_argument('--sub',type=int,default=4)
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    if args.mode=='build':build(args.folder)
    else:
        setup(args.folder)
        z=a=None
        if args.mode=='small':
            z=run(args.folder,'zero',args.sub,False)
            a=run(args.folder,'first',args.sub,False,z)
        run(args.folder,args.mode,args.sub,args.save,z,a)
