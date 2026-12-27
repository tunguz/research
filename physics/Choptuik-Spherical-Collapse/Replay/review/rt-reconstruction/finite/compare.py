"""Compare already computed witnesses with the published numerical targets."""
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
import json
import lzma
from pathlib import Path
from struct import iter_unpack

HERE=Path(__file__).resolve().parent
OLD=HERE.parents[1]/'rt-independent/inverse'
PINS={'primary':'3cbfa05a9d0d9b1093d0a3868939cf30551cbe3af4bc72171ef8f212070d2bb3',
      'sharp':'51c02758853ed32db97e8ba7c613beeb9d31ab2d031c588a4c0364176e5c33b8'}
ALPHA=1-F(1,1<<20)


def check(b,where):
    if not b:
        raise ArithmeticError(where)


def match(folder,name):
    previous=(OLD/(name+'.xz')).read_bytes()
    check(sha256(previous).hexdigest()==PINS[name],'wrong comparison archive')
    original=iter_unpack('<6q',lzma.decompress(previous))
    ledger=folder/(name+'.csv.xz')
    rows=csv.reader(lzma.open(ledger,'rt'))
    check(next(rows)==('i,field,m,n,part,p,mass,H,den,product,compression,matrix'.split(',')),'columns')
    minima={}
    count=norm_increases=0
    for j,(t,z) in enumerate(zip(rows,original,strict=True)):
        i,f,m,n,part,p,mass,H,den,product,drop,err=map(int,t)
        check(i==j and H>0 and 12<=p<=42 and den==H<< (p+50) and mass>0 and
              min(product,drop,err,*z)>=0,'record')
        new=F(product+drop+err,den)
        raw=F(mass,1<<p)
        old=F(sum(z[:3]),1<<40)
        target=F(z[4],1<<40)
        normalized=F(z[3],1<<40)
        check(new<old<1,'defect')
        norm_increases+=raw>target
        # A single scaling meets both kinds of caps simultaneously.
        adjusted=1-ALPHA+ALPHA*new
        for key,margin in {
            'defect':old-new,
            'paired':normalized/(1-old)-raw/H/(1-new),
            'scaled_defect':old-adjusted,
            'scaled_raw':target-ALPHA*raw,
            'scaled_normalized':normalized-ALPHA*raw/H
        }.items():
            check(margin>0,(name,key,j))
            if key not in minima or margin<minima[key][0]:
                minima[key]=margin,j
        count+=1
    check(count==(34887 if name=='primary' else 2925),'length')
    return dict(columns=count,unscaled_raw_increases=norm_increases,targets_sha256=PINS[name],
                fresh_sha256=sha256(ledger.read_bytes()).hexdigest(),
                smallest_margins={k:dict(exact=str(m),column=i) for k,(m,i) in minima.items()})


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--folder',type=Path,default=HERE)
    args=ap.parse_args()
    record={name:match(args.folder,name) for name in PINS}
    print(json.dumps(dict(status='PASS_SIMULTANEOUS_TARGETS',scale=str(ALPHA),systems=record),
                     indent=2,sort_keys=True))
