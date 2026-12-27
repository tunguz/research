"""Construct outward plans, evolve 47 prefixes and all signed bins, audit complete traces."""
from atlas import HERE,ROOT,RAW,F,check,groups,beta,patches,digest,read,dump
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from math import isfinite,nextafter,inf
import struct,subprocess,argparse
from fields import plan
from entry import allowance as entrance_budget,entrance

WEIGHT=ROOT/'review/escape-independent/weight.json'
TURN=ROOT/'tmp/turn-reconstruction/all'
FLAGS=['-std=c++20','-O3','-ffp-model=strict','-ffp-contract=off']


def up(x):
    v=float(x)
    if v<x:v=nextafter(v,inf)
    check(isfinite(v) and v>=x>=0,'outward conversion')
    return v


def polygon(grid,allowance):
    table=read(WEIGHT)
    check(len(table)==129 and min(table)>0 and grid%128==0,'polygon')
    n=grid//128
    ordinates=[(n-i)*a+i*b for a,b in zip(table,table[1:]) for i in range(n)]+[n*table[-1]]
    return [allowance*F(max(a,b),10000*n) for a,b in zip(ordinates,ordinates[1:])]


def duration(a,b):
    if b<0:return F(1),F(1)
    h=16//a['bins']
    return sorted(beta(a,j*h) for j in (b,b+1))


def prices(atlas,path,pilot=False):
    d=read(path)
    check(pilot or not d['partial'],'full prices required')
    costs={}
    for g,i,p,row in d['charts']:
        key=g,i,p
        check(key not in costs and len(row)==9 and min(map(F,row))>=0,'invalid chart')
        costs[key]=[F(x) for x in row]
    if not pilot:
        check(list(costs)==[k for k,c in patches(atlas)],'incomplete costs')
    return costs


def compile_binary(out):
    subprocess.run(['clang++',*FLAGS,HERE/'march.cpp','-o',out/'march'],check=True)


def key(a,b):
    return 'p'+str(a['g']) if b<0 else f"g{a['g']}b{b}"


def encode(a,b,counts,n,fees,allowance):
    lo,hi=duration(a,b)
    data=[lo,hi]
    if b<0:
        data.extend(polygon(4*n,allowance))
    for i,s in enumerate(counts):
        chart=(-1-a['fit'],i,0) if b<0 else (a['g'],i,int(i>=a['split'] and b*2>=a['bins']))
        data.extend((s,*fees[chart]))
    check(F(float(lo))==lo and F(float(hi))==hi,'exact speed')
    return struct.pack('<%dd'%len(data),*map(up,data))


def path(out,ranges,n,steps,fees,a,b,allowance):
    code=key(a,b)
    offsets=steps[code]
    count=240 if b<0 else a['n']
    check(len(offsets)==count+1 and offsets[0]==0,'range index')
    counts=[j-i for i,j in zip(offsets,offsets[1:])]
    inp=out/(code+'.plan')
    inp.write_bytes(encode(a,b,counts,n,fees,allowance))
    previous='-' if b<0 else out/(key(a,-1)+'.end')
    run=subprocess.run([out/'march',inp,ranges/(code+'.bin'),out/code,previous,str(n),str(count)],
                       capture_output=True)
    check(run.returncode==0,(code,run.stderr.decode()))
    return code


def launch(a):
    return entrance_budget(F(a['x'][1]))


def summary(trace,offsets,strict=True):
    data=list(struct.iter_unpack('<11d',trace.read_bytes()))
    check(len(data)==offsets[-1] and all(all(map(isfinite,r)) for r in data),'trace size')
    before=1
    for guard,z,m,L,u,N,G,loops,retries,lo,hi in data:
        check(0<=min(z,m)<=max(z,m)<guard<.01 and L>0 and
              min(u,N,G)>=0 and 0<loops<=100 and 0<retries<=12 and
              0<lo<=hi<before,'strip domain')
        before=hi
    low=min(r[3] for r in data)
    high=max(r[4] for r in data)
    if strict:
        check(61*F(low)>1 and high<979,(trace.name,'regularity',low,high))
    end=data[offsets[-2]:]
    return dict(strips=len(data),min_L=low,max_U=high,max_N=max(x[5] for x in data),
                max_G=max(x[6] for x in data),terminal=[max(t[j] for t in end) for j in (1,2)],
                max_ratio=max(max(t[1:3])/t[0] for t in data),
                extra_guards=sum(int(t[8])-1 for t in data),max_iterations=int(max(t[7] for t in data)),
                end_clock=list(data[-1][-2:]))


def run(out,w,raw,turn,jobs,pilot):
    out.mkdir(parents=True,exist_ok=False)
    compile_binary(out)
    atlas=groups(raw)
    ranges=w/'ranges'
    meta=read(ranges/'steps.json')
    n=meta['cells']
    steps,lines=plan(atlas,n)
    check(steps==meta['offsets'] and (ranges/'plan').read_text()=='\n'.join(lines)+'\n',
          'range restrictions')
    fees=prices(atlas,w/('pilot.json' if pilot else 'prices.json'),bool(pilot))
    entrance(turn)
    selected=atlas[:pilot] if pilot else atlas
    def call(args):
        a,b=args
        name=path(out,ranges,n,steps,fees,a,b,launch(a))
        if pilot:
            print(name,summary(out/(name+'.trace'),steps[name],False),flush=True)
        return name
    with ThreadPoolExecutor(jobs) as pool:
        for paths in [[(a,-1) for a in selected],[(a,b) for a in selected for b in range(a['bins'])]]:
            for i,k in enumerate(pool.map(call,paths),1):
                if i%20==0: print('verified path',i,k,flush=True)
    print('Finished sweeps',out,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--turn',type=Path,default=TURN)
    p.add_argument('--raw',type=Path,default=RAW)
    p.add_argument('--jobs',type=int,default=20)
    p.add_argument('--pilot',type=int,default=0)
    a=p.parse_args()
    run(a.out,a.work,a.raw,a.turn,a.jobs,a.pilot)
