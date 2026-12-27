"""Untrusted raw terminal polynomial proposals and the signed launch atlas."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json,gzip

HERE=Path(__file__).resolve().parent
CLOCK=HERE.parents[2]/'tmp/stage4-clock'
DEN=1<<104
SPEED=1<<24
WIDTHS=[2]*6+[1]*2+[Q(1,2)]*10+[Q(1,4)]*4+[Q(1,8)]*8+[Q(1,16)]*8+[Q(1,32)]*9


def check(test,what):
    if not test:
        raise ValueError(what)


def data(file):
    payload=file.read_bytes()
    a=json.loads(gzip.decompress(payload))
    check(len(a)==7 and all(1<=len(poly)<=17 and all(len(row)<=193 and
          all(type(k) is int for k in row) for row in poly) for poly in a[:2]),'face format')
    return a[:2],sha256(payload).hexdigest()


def endpoint_speed(l):
    # Infer a proposal from the transport equation at the axis.
    lt=sum((-1)**k*a for k,a in enumerate(l[1]))
    ly=sum((-1)**(k+1)*2*k*k*a for k,a in enumerate(l[0]))
    scaled=Q(1000*SPEED*lt,ly)
    speed=round(scaled)
    check(abs(speed-scaled)<Q(1,1000) and 0<speed<4*SPEED,'speed proposal')
    return speed


def right_face(poly):
    return [sum(row[k] for row in poly if k<len(row)) for k in range(193)]


def read(group,clock=CLOCK,n=None):
    directory=clock/str(group)
    if n is None:
        n=1+max(int(f.stem) for f in (directory/'0').glob('*.gz'))
    file=f'{n-1:04d}.gz'
    count=2 if (directory/'1_2'/file).exists() else 1
    digests=[]
    speeds=[]
    fields=[]
    for j in range(8*count+1):
        node=f'{j}_2' if count==2 and j%2 else str(j//count)
        (l,m),digest=data(directory/node/file)
        if j in (0,8*count):
            speeds.append(endpoint_speed(l))
        digests.append(digest)
        fields.append([right_face(l),right_face(m)])
    hi=Q(22)-sum(WIDTHS[:group])
    lo=hi-WIDTHS[group]
    return dict(group=group,x=[str(lo),str(hi)],N=n,speeds=speeds,patches=count,
                face_sha256=digests),fields


def atlas(clock=CLOCK):
    rows=[read(i,clock)[0] for i in range(len(WIDTHS))]
    check(len(rows)==47 and rows[0]['x'][1]=='22' and rows[-1]['x'][0]=='7/32'
          and sum(a['patches'] for a in rows)==66,'clock atlas')
    return dict(speed_denominator=SPEED,groups=rows)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    p=HERE/'atlas.json'
    raw=json.dumps(atlas(),indent=2)+'\n'
    if args.write:
        p.write_text(raw)
    check(p.read_bytes()==raw.encode(),'atlas mismatch')
    print('47 groups, 66 patches')
