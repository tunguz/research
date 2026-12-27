"""Fresh, adaptive positive trapping proof. No input from the old crossing solver.

The only nonstandard step is compiling the new C++20 leaf verifier.
The optional --stage4 check binds the proposals to a fresh upstream signed build.
"""
import argparse
import concurrent.futures
import gzip
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json
from math import factorial, isqrt
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import terminal as raw

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
FLAGS=['-std=c++20','-ffp-model=strict','-ffp-contract=off','-O3',
       '-Wall','-Wextra','-Wpedantic']
SOURCE=['terminal.py','range.hpp','restart.hpp','center.hpp','annulus.hpp','leaf.cpp','derive.py']
ETA=1-Q('1.12e-15')
MU=Q('100.154')
THETA=Q(43,115)
EPS=Q('.0000151')
FLOOR=Q('.030')
RADIUS=Q('.004')
# Label bins, physical center bins, seam strips, annulus bins, z steps to .057.
BASE=(16384, 768, 128, 4096, 1536)
FINE=(32768, 1024, 192, 6144, 2304)
KEYS=('steps cells retries tube_lo tube_hi alpha slack corner_lo corner_hi '
      'trace_lo trace_hi min_s min_h max_q gap_s gap_j gap_v gap_q prev_j_hi '
      's_low s_high j_low j_high v_low v_high q_low q_high').split()


def need(test, detail):
    if not test:
        raise ValueError(detail)


def read_inputs():
    def load(name,digest):
        return json.loads(raw.verified(ROOT/'review'/name/'certificate.json',digest),parse_float=Q)
    spec=load('spectral-independent','ae2e9996562fb643a861caa2a0a24a75347f3c5d1fa59bbf86a5be6f252805d1')
    ret=load('retention-independent','76e4e66380618cd745e1da7c2d37df16a0f28843855df7877246766c09bda5a3')
    m0,m1=map(Q,spec['dominant']['mu'])
    t=Q(spec['T'][0])
    need(1<m0<=m1<MU and 0<t and 0<=Q(ret['section']['eta_error'])<1-ETA,'scale inputs')
    need(sum((t/THETA)**j/factorial(j) for j in range(33))>MU,'exponent')
    need(22/MU>Q(7,32) and (2-ETA)*Q('3.11e-90')*m1**43<22*EPS,'window')
    need(raw.LOG_TUBE<Q(1,2000) and raw.M_TUBE<Q(1,2500),'restart bounds')


def floor_dec(x,n=18):
    return Q(x*10**n//1,10**n)


def lower_text(x,n=12):
    y=x*10**n//1
    return ('-' if y<0 else '')+str(abs(y)//10**n)+'.'+str(abs(y)%10**n).zfill(n)


def upper_text(x,n=12):
    return lower_text(-((-x*10**n)//1)/Q(10**n),n)


def sqrt_down(x,n=14):
    return Q(isqrt((x*10**(2*n))//1),10**n)


def bounds(meta,data,j,d,s):
    """Physical radius and rational comparison for the mass coefficient."""
    # The density lower bound is deliberately relaxed to cover log error 1/2000.
    e=floor_dec(raw.density(data,j,d)/(1-raw.LOG_TUBE)*
                sum((-Q(1,2000))**i/factorial(i) for i in range(6)),24)
    u,v=meta['speeds']
    beta=max(u*(d-i)+v*i for i in (j,j+1))/Q(raw.CLOCK*d)
    time=(240+meta['N']*beta)/500
    need(e>0 and 0<time<3,'clock domain')
    # Odd Taylor lower polynomial at -time/4, raised to the fourth power.
    poly=sum((-time/4)**i/factorial(i) for i in range(16))
    need(poly>0,'attenuation')
    scale=floor_dec(e*poly**4,24)
    a,b=map(Q,meta['x'])
    x=a+(b-a)*Q(j+1,d)
    base=ETA/(MU*EPS*x)
    need(base>1 and scale>0,'scale sign')
    rad2=scale**2*s
    # Construct a downward 12-place bound on sqrt(rad2)*base^theta/2.
    # The two integer powers use the same leaf. No floating-point logs.
    cost=(rad2/4)**THETA.denominator*base**(2*THETA.numerator)
    power=2*THETA.denominator
    fixed=cost*10**(12*power)//1
    lo,hi=0,1<<((fixed.bit_length()+power-1)//power)
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**power<=fixed:
            lo=mid
        else:
            hi=mid
    need(lo**power<=fixed<hi**power,'integer root')
    return e,scale,sqrt_down(rad2),Q(lo,10**12)


def parse(values):
    need(len(values)==len(KEYS),'leaf report size')
    out={}
    for i,(name,v) in enumerate(zip(KEYS,values)):
        if i<3:
            need(type(v) is int and v>=0,'bad count')
            out[name]=v
        else:
            need(type(v) is str,'hexadecimal endpoint')
            x=float.fromhex(v)
            need(x.hex()==v,'noncanonical endpoint')
            out[name]=Q(x)
    return out


def accept(m,grid,target=0):
    labels,core,strips,bins,steps=grid
    need(steps%strips==0 and labels%128==0 and core>0,'mesh')
    need(0<m['steps']<=steps and m['cells']==(bins+1)*m['steps'],'cell count')
    need(0<m['slack'] and 0<m['alpha']<1,'central closure')
    for k in ('tube','trace','corner'):
        need(m[k+'_lo']<=m[k+'_hi'],k)
    for k in 'sjvq':
        need(m[k+'_low']<=m[k+'_high'] and m['gap_'+k]>0,('endpoint or guard',k))
    if target:
        need(m['steps']==target,'prescribed endpoint')
    else:
        need(m['prev_j_hi']>=-Q(1,65536) and m['j_high']<-Q(1,65536),'first stopping step')
    need(0<m['min_s']<=m['s_low'] and m['min_h']>0 and
         -8 < -m['max_q']<=m['q_low']<=m['q_high']<=m['max_q']<8,'regularity')


def margins(m,grid,caps):
    e,scale,radius,coefficient=caps
    z=Q(57*m['steps'],1000*grid[-1])
    return (scale>Q('.01107995') and radius>RADIUS and coefficient>FLOOR and
            z<=Q(13737,256000) and m['min_s']>Q('.002121') and
            m['min_h']>Q('.04633') and m['max_q']<Q('7.187') and
            m['alpha']<Q('.106075') and m['slack']>Q('1.17e-6'))


def compute(binary,stream,grid,target=0):
    args=[str(binary),*map(str,grid)]
    if target:
        args.append(str(target))
    call=subprocess.run(args,input=stream,capture_output=True)
    if call.returncode!=0:
        reason=call.stderr.decode().strip()
        # Only mathematical non-closure is a request for subdivision.
        if call.returncode!=1 or reason not in ('state outside regular annulus',
             'no regular crossing','Picard box failed','center failed strict inclusion',
             'center candidate out of range','center geometry'):
            raise RuntimeError((call.returncode,reason))
        return reason
    vals=call.stdout.decode().split()
    row=[int(x) for x in vals[:3]]+[float.fromhex(x).hex() for x in vals[3:]]
    accept(parse(row),grid,target)
    return row


@lru_cache(maxsize=3)
def prepared(clock,encoded):
    return raw.prepare(clock,json.loads(encoded))


def solve(job):
    binary,clock,encoded,j,d=job
    meta=json.loads(encoded)
    data=prepared(clock,encoded)
    stream=raw.payload(data,j,d)
    grid=BASE if d<=64 else FINE
    result=compute(binary,stream,grid)
    if isinstance(result,str):
        return result
    m=parse(result)
    caps=bounds(meta,data,j,d,m['s_low'])
    if not margins(m,grid,caps):
        return 'margins '+str([lower_text(x,7) for x in caps]+[m['steps']])
    return dict(g=meta['group'],j=j,d=d,grid=list(grid),input=sha256(stream).hexdigest(),
                values=result,bounds=list(map(str,caps)))

def run_grid(binary,clock,groups,workers,log=None):
    rows=[]
    todo=[(binary,clock,json.dumps(meta),j,16) for meta in groups for j in range(16)]
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
        while todo:
            again=[]
            print('Starting',len(todo),'at subdivision',todo[0][-1],flush=True)
            results=pool.map(solve,todo,chunksize=1)
            for i,(job,result) in enumerate(zip(todo,results,strict=True)):
                if isinstance(result,str):
                    b,c,g,j,d=job
                    if log is not None:
                        print('split',json.loads(g)['group'],j,d,result,file=sys.stderr,flush=True)
                    need(d<512,(g,j,d,result))
                    again.extend((b,c,g,2*j+s,2*d) for s in (0,1))
                else:
                    rows.append(result)
                    if log is not None:
                        print(json.dumps(result,separators=(',',':')),file=log,flush=True)
                if (i+1)%160==0:
                    print('Processed',i+1,'accepted total',len(rows),flush=True)
            todo=again
    return sorted(rows,key=lambda r:(r['g'],Q(r['j'],r['d'])))


def verify_cover(records,groups):
    """Check exact group, phase, bin and patch coverage, including all seams."""
    start=[Q(0)]*47
    for row in records:
        g,j,d=row['g'],row['j'],row['d']
        need(0<=g<47 and d in (16,32,64,128,256,512) and
             0<=j<d and start[g]==Q(j,d),'missing or overlapping phase')
        for count in (groups[g]['patches'],4 if g<22 else 8):
            need((j+1)*count <= (j*count//d+1)*d,'phase boundary')
        start[g]=Q(j+1,d)
    need(all(x==1 for x in start),'incomplete cover')


def report(rows,identity,comparison=False):
    """Check the obtained aggregate inequalities before writing anything."""
    nr=steps=cells=extra=0
    sizes={}
    minima={}
    maxima={}
    for row in rows:
        if comparison:
            g,j,d,n,k=row['domain']
            grid=row['mesh']
            target=row['steps']
            need(target* n==k*grid[-1] and target>0,'different stopping times')
        else:
            g,j,d=row['g'],row['j'],row['d']
            grid=row['grid']
            target=0
            need(tuple(grid)==(BASE if d<=64 else FINE),'wrong grid')
        leaf=[g,j,d]
        m=parse(row['values'])
        accept(m,grid,target)
        caps=list(map(Q,row['bounds']))
        need(margins(m,grid,caps) and m['j_high']<-Q(1,10**6),('trapping bounds',leaf))
        nr+=1
        sizes[str(d)]=sizes.get(str(d),0)+1
        steps+=m['steps']
        cells+=m['cells']
        extra+=m['retries']
        minima_fields={name:m[name] for name in ['slack','min_s','min_h','s_low',
                                              'gap_s','gap_j','gap_v','gap_q']}
        minima_fields.update(zip(('E','R_b_over_R_n','r_A_over_R_n','mass_coefficient'),caps))
        # For the weaker legacy exponent check use the independently
        # proved rational radius bound at this very leaf.
        meta_x=Q(row['phase_upper'])
        need(Q(7,32)<=meta_x<=22,'phase endpoint')
        base=ETA/(MU*EPS*meta_x)
        need((caps[2]/(2*Q('.02510')))**100 * base**37>1,'original lower bound')
        maxima_fields={name:m[name] for name in ['alpha','max_q','j_high']}
        maxima_fields['z_stop']=Q(57*m['steps'],1000*grid[-1])
        for name,value in minima_fields.items():
            if name not in minima or value<minima[name][0]:
                minima[name]=(value,leaf)
        for name,value in maxima_fields.items():
            if name not in maxima or value>maxima[name][0]:
                maxima[name]=(value,leaf)

    def format_extrema(values,rounder):
        return {name:[rounder(v,16),key] for name,(v,key) in values.items()}

    return dict(result='PASS_GIVEN_SIGNED_RESTART',mode='prescribed cuts' if comparison
                else 'fresh adaptive phase cover',data=identity,
                restart_errors=['1/2000','1/2500'],minimal_exponent=str(THETA),
                targets={'radius':str(RADIUS),'mass':str(FLOOR)},
                leaves=nr,denominators=sizes,time_steps=steps,
                accepted_boxes=cells,discarded_slope_trials=extra,
                lower=format_extrema(minima,lower_text),
                upper=format_extrema(maxima,upper_text),values_order=KEYS,
                bounds_order=['E','R_b_over_R_n','r_A_over_R_n','mass_coefficient'],
                flags=FLAGS,sources={f:sha256((HERE/f).read_bytes()).hexdigest()
                    for f in SOURCE+(['check_claims.py'] if comparison else [])})


def put_phase(row,groups,g,j,d):
    a,b=map(Q,groups[g]['x'])
    row['phase_upper']=str(a+(b-a)*Q(j+1,d))


def build(directory,compiler):
    target=Path(directory)/'independent'
    subprocess.run([compiler,*FLAGS,str(HERE/'leaf.cpp'),'-o',str(target)],check=True)
    return target


def settings(description):
    parser=argparse.ArgumentParser(description=description)
    parser.add_argument('--clock',type=Path,default=ROOT/'tmp/stage4-clock',
                        help='original raw clock proposal tree')
    parser.add_argument('--stage4',type=Path,help='optional fresh upstream TMP/new-review/stage4')
    parser.add_argument('--compiler',default='clang++')
    parser.add_argument('--workers',type=int,default=8)
    parser.add_argument('--out',type=Path,help='write a new report and compressed leaf stream here')
    parser.add_argument('--compare',type=Path,
                        help='compare to a reference directory only after all calculations finish')
    args=parser.parse_args()
    need(args.workers>0 and not (args.out and args.compare and args.out.resolve()==args.compare.resolve()),
         'invalid output directory or workers')
    return args


def finish(args,rows,summary,name):
    stream=b''.join((json.dumps(row,sort_keys=True,separators=(',',':'))+'\n').encode()
                    for row in rows)
    summary['stream_sha256']=sha256(stream).hexdigest()
    summary['hash_scope']='uncompressed canonical JSON lines'
    encoded=(json.dumps(summary,indent=2,sort_keys=True)+'\n').encode()
    manifest=name+'.json'
    receipt=name+'-leaves.jsonl.gz'
    if args.compare:
        need(gzip.decompress((args.compare/receipt).read_bytes())==stream,'leaf stream differs')
        need((args.compare/manifest).read_bytes()==encoded,'summary differs')
        print('All fresh records agree with the reference.')
    if args.out:
        args.out.mkdir(exist_ok=True,parents=True)
        (args.out/receipt).write_bytes(gzip.compress(stream,compresslevel=9,mtime=0))
        (args.out/manifest).write_bytes(encoded)
    print(json.dumps({k:summary[k] for k in ('mode','leaves','time_steps','accepted_boxes',
                                             'lower','upper','stream_sha256','result')},indent=2))


def main():
    args=settings(__doc__)
    read_inputs()
    groups=raw.groups(args.clock)
    identity=raw.bind(args.clock,groups,args.stage4)
    with TemporaryDirectory() as home:
        binary=build(home,args.compiler)
        rows=run_grid(binary,args.clock,groups,args.workers)
    verify_cover(rows,groups)
    for row in rows:
        put_phase(row,groups,row['g'],row['j'],row['d'])
    finish(args,rows,report(rows,identity),'certificate')


if __name__=='__main__':
    main()

