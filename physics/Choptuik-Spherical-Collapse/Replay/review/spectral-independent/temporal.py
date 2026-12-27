"""Certified local quintics and all-time band comparison, from new spatial knots."""
from pathlib import Path
from math import factorial, prod
import hashlib, json
import numpy as np
from flint import arb as R, ctx
import strip
from strip import require, up

HERE = Path(__file__).resolve().parent
TMP = HERE.parents[1]/'tmp/spectral-independent'
N = 1024
S = 1<<42
D = 3840
BANDS = ((0,49),(49,65),(65,81))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def fixed(data,exact=False):
    """Truncate binary64 values toward zero in units 2^-42, by bit operations."""
    require(data.dtype==np.dtype('<f8'),'binary64 input')
    bits=data.view('<u8')
    exponent=((bits>>52)&2047).astype(np.int64)
    require(int(exponent.max())<1031,'nonfinite or oversized sample')
    mantissa=(bits&((1<<52)-1))+(1<<52)
    power=(1033-exponent).clip(0,63).astype(np.uint64)
    if exact:
        mask=(np.uint64(1)<<power)-np.uint64(1)
        nonzero=(bits&((1<<63)-1))!=0
        require(not np.any(nonzero & ((mantissa&mask)!=0)), 'fractional fixed unit')
    magnitude=(mantissa>>power).astype(np.int64)
    return np.where((bits>>63)==0,magnitude,-magnitude)

def stencil(half):
    # Cardinal polynomials for [-2,-1,0,1,2,3] at (half+u)/2.
    require(half in (0,1),'not a half')
    table=[]
    for j in range(-2,4):
        a=[1]
        denominator=1
        for k in range(-2,4):
            if j!=k:
                a=[x+(half-2*k)*y for x,y in zip([0]+a,a+[0])]
                denominator*=2*(j-k)
        require(D%denominator==0,'cardinal divisor')
        table.append([v*(D//denominator) for v in a])
    return list(zip(*table))

def interpolate(x):
    m=int(np.abs(x).max())
    shape=(2*len(x),6)+x.shape[1:]
    out=np.empty(shape,dtype='<f8')
    shifts=[np.roll(x,-k,axis=0) for k in range(-2,4)]
    for half in (0,1):
        for j,row in enumerate(stencil(half)):
            require(m*sum(map(abs,row))<2**63,'stencil overflow')
            a=sum(int(w)*b for w,b in zip(row,shifts) if w)//D
            require(int(np.abs(a).max())<2**53,'coefficient encoding range')
            v=out[half::2,j]
            v[:]=a/S
            require(np.array_equal(a,fixed(v,exact=True)),'coefficient roundtrip')
    return out

def peak(x):
    """Uniform Frobenius bound. Shift down only enough to make squares fit."""
    m=int(np.abs(x).max())
    slots=prod(x.shape[1:])
    k=0
    while (m>>k)**2*slots>=2**63:
        k+=1
    a=np.abs(x)>>k
    p=int(np.sum(a*a,axis=tuple(range(1,x.ndim)),dtype=np.int64).max())
    return ((1<<k)*R(p).sqrt()+((1<<k)-1)*R(slots).sqrt())/S

def difference(x,order):
    require(int(np.abs(x).max())*(1<<order)<2**63,'difference overflow')
    for _ in range(order):
        x=np.roll(x,-1,axis=0)-x
    return x

def derivative(delta,order,k,error):
    # h^order times a global derivative bound, by averaging about the nearest knot.
    remain=1-(2*R.pi()*k/N)**2*(R(1)/4+R(order)/12)/2
    require(remain>0 and order%2==0,'Bernstein loss')
    return (delta+error*2**order)/remain

def analyze(x,y,eta,b):
    require(x.shape==(N,81,81) and y.shape==(N,176,81),'knot packet shape')
    require(0<=eta and eta<R('1e-9'),'knot error')
    k=194
    w=b['width']
    tail=b['D']+2*b['M']*(-(k+1)*w).exp()/(1-(-w).exp())
    require(tail<R('1e-13'),'Fourier truncation')
    dx=peak(difference(x,6))
    d6=derivative(dx,6,k,eta+R(81)/S+tail)
    # Norm of the six interpolation weights <= 10, product/6! <= 225/(64*6!).
    lo=tail+d6*225/(64*factorial(6))+10*(tail+eta+R(81)/S)+R(6*81)/S
    results=[]
    for l,r in BANDS:
        a=y[:,:,l:r]
        d2=peak(difference(a,2))
        d2cap=derivative(d2,2,k,eta+tail+R(176*(r-l)).sqrt()/S)
        # Price the Q part using the exact operator bound at the two endpoint knots.
        loss=2*tail+d2cap/8
        results.append(dict(columns=[l,r-1],difference2=up(d2),Q_interpolation=up(loss)))
    return dict(fourier_cut=k,fourier_error=up(tail,28),difference6=up(dx),
                projected_error=up(lo),bands=results)

def generate(folder):
    src=folder/'spatial.npy'
    dst=folder/'temporal.npy'
    x=fixed(np.load(src,allow_pickle=False))
    require(x.shape==(N,81,81),'source shape')
    np.save(dst,interpolate(x),allow_pickle=False)
    return x,dict(spatial=digest(src),temporal=digest(dst))

def run(folder,eta,knots):
    ctx.prec=192
    x,h=generate(folder)
    out=folder/'spatial_tail.npy'
    y=fixed(np.load(out,allow_pickle=False))
    h['tail']=digest(out)
    b=strip.run()
    a=analyze(x,y,R(eta),b)
    for row,knot in zip(a['bands'],knots,strict=True):
        high=R(knot)+R(row['Q_interpolation'])
        require(0<R(knot) and high<1,'band bound')
        row['knot']=knot
        row['epsilon']=up((high**2+R(a['projected_error'])**2).sqrt())
    a.update(sha256=h,strip={k:('0.60' if k=='width' else up(v,55 if k=='D' else 18)) for k,v in b.items()
                            if not k.endswith('floor')},spatial_error=eta)
    return a

def main(folder=TMP, directory=HERE):
    d=json.loads((directory/'spatial.json').read_text())
    require(d['bands'][:3]==list(map(list,BANDS)) and d['knots']==N and
            d['phase']=='true_turn' and d['raw']==strip.phase.RAW_SHA256,'knot metadata')
    require(len(d['rows'])==N and d['scale']>0,'knot rows')
    ctx.prec=192
    caps=[d['packet_error_up']]+d['knot_tails_up'][:3]
    for row in d['rows']:
        require(len(row)==7 and all(type(v) is int and v>=0 and R(v)/d['scale']<=R(cap)
                                   for v,cap in zip(row[:4],caps,strict=True)),'knot upper')
    a=run(folder,caps[0],caps[1:])
    require(d['files']=={n+'.npy':a['sha256'][k] for n,k in
                         [('spatial','spatial'),('spatial_tail','tail')]},'spatial identity')
    (directory/'temporal.json').write_text(json.dumps(a,indent=2)+'\n')
    print(json.dumps(a,indent=2))
    return a

if __name__=='__main__':
    main()
