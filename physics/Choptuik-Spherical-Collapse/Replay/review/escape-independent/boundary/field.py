"""Physical RT amplitude bounds at all phases. Fresh field pass on raw data."""
from pathlib import Path
import sys
from flint import arb as R, ctx
import multiprocessing
import argparse
import json

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'retention-independent'))
import return_bounds as rr
import axis

NAMES=('f','fy','fyy','fyyy','n','G','by','S','fs','slope','J_inverse')
CAPS=('13','445','18000','1210000','3.84','1.65','1.60','5.19','168','134','3')
def batch(ids):
    f,g=(rr.rays.boxes(_chart,data,ids) for data in _chart.fields)
    high=[R(0)]*len(NAMES)
    for (q,trace),(psi,_) in zip(f,g,strict=True):
        c=_chart.nu-trace
        rr.check(c>R('.24709'),'clock')
        grid,b0=rr.fields(_chart,q,psi,c)
        rr.segment(grid,b0,R(0))
        for v in grid:
            r=v.y
            fs=(v.beta-r)*v.wy+(2*v.by-1)*v.w+2*r*v.n**3*v.G-3*v.by*v.n
            row=(v.w,v.wy,v.wyy,v.wyyy,v.n,v.G,v.by,v.S,fs,2*r*(1-r)*v.wy,1/v.J)
            high=[max(old,z.abs_upper()) for old,z in zip(high,row,strict=True)]
    return [rr.outward(v) for v in high]

def run(workers=4,phase_count=1536,radial_count=640):
    global _chart
    rr.check(workers>0 and phase_count%16==0 and phase_count>=16 and radial_count>=128,'mesh')
    ctx.prec=144
    ctx.threads=1
    _chart=rr.rays.mesh(radial_count,phase_count)
    tasks=[list(range(j,j+16)) for j in range(0,phase_count,16)]
    if workers==1:
        data=list(map(batch,tasks))
    else:
        with multiprocessing.get_context('fork').Pool(workers) as pool:
            data=pool.map(batch,tasks)
    rr.check(len(data)*16==phase_count,'coverage')
    results={key:R(max(row))/rr.SCALE for key,row in zip(NAMES,zip(*data,strict=True),strict=True)}
    for key,h in zip(NAMES,CAPS,strict=True):
        rr.check(results[key]<R(h),f'{key} {results[key]} >= {h}')
    return dict(rt=axis.phase.RAW_SHA256,bits=ctx.prec,shape=[phase_count,radial_count],
                bounds={k:axis.upper(v) for k,v in results.items()})

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--write',action='store_true')
    opt=p.parse_args()
    result=run(opt.workers)
    dest=HERE/'field.json'
    payload=json.dumps(result,indent=2)+'\n'
    if opt.write:dest.write_text(payload)
    else:rr.check(dest.read_text()==payload,'field mismatch')
    print(payload)
