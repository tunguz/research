"""Post-computation transfer to earlier packet files, treated as arbitrary proposals."""
import argparse
from fractions import Fraction as F
from pathlib import Path
from hashlib import file_digest
from math import isqrt
import json

import numpy as np

EXPECTED = {'spatial.npy':'fa9c6f49ee4b60d7f33e93c4f892f3c884e265e9b6801d786c07b05bf0d74a41',
            'spatial_tail.npy':'8cdad6853468c9f981d5ce629d13298d650706477a3216de0f0b0526ccfab356',
            'temporal.npy':'25953161887c5883b8312794f901275fb42734b9d959bef20c86e59094c25a13'}


def check(c, label):
    if not c:
        raise ValueError(label)


def digest(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def amount(x, unit):
    p,q = x.as_integer_ratio()
    check(unit%q==0,'dyadic scale')
    return p*(unit//q)


def ceilroot(n):
    return isqrt(n-1)+1 if n else 0


def compare(space,time,previous,out):
    cert = json.loads((space/'certificate.json').read_text())
    check(digest(space/'knots.jsonl')==cert['sha256']['knots.jsonl'],'knot hash')
    rows = [json.loads(row) for row in (space/'knots.jsonl').read_text().splitlines()]
    check([r[0] for r in rows]==list(range(1024)),'knot order')
    check(all(digest(previous/k)==v for k,v in EXPECTED.items()),'previous proposals')
    check(digest(time/'temporal.npy')==EXPECTED['temporal.npy'],'temporal polynomial')
    unit = cert['units']
    diff = [0]*1024
    counts = []
    for name,n in [('spatial.npy',81),('spatial_tail.npy',176)]:
        check(digest(space/name)==cert['sha256'][name],name)
        a,b = [np.load(dir/name,allow_pickle=False) for dir in (previous,space)]
        for x in (a,b):
            check(x.dtype.str=='<f8' and x.shape==(1024,n,81) and np.isfinite(x).all(),name)
        count=0
        for j,(u,v) in enumerate(zip(a,b,strict=True)):
            mask = u!=v
            count += int(mask.sum())
            diff[j] += sum((amount(x,unit)-amount(y,unit))**2
                           for x,y in zip(u[mask].tolist(),v[mask].tolist(),strict=True))
        counts.append(count)
    distance = [ceilroot(d) for d in diff]
    costs = [r[1]+d for r,d in zip(rows,distance,strict=True)]
    bound = F(max(costs),unit)
    check(bound<F('3038150098874776316568e-36'),'old packet allowance')
    result = dict(previous=EXPECTED,different=counts,compared=1024*257*81,
                  peak_distance=str(F(max(distance),unit)),transferred_error=str(bound),
                  worst_knot=costs.index(max(costs)),same_temporal=True)
    out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(counts,float(bound),float(F(max(distance),unit)))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for flag in ('space','time','previous','out'):
        p.add_argument('--'+flag,type=Path,required=True)
    compare(**vars(p.parse_args()))
