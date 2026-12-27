"""Integer reconstruction of the prescribed trial, launch and section data."""
import argparse
import gzip
from hashlib import sha256
from itertools import zip_longest
import json
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MODE = ROOT / 'plan/centre_cone/results/bondi_stage4_refined_mode.json'
MODE_HASH = '02cf6b1db42259bf997f7b5268712dada586768a2b50c47d91ff2a57f5503018'
PACKET_HASH = 'a4a41d4b8c4cabc745c06a700e22a59d656c01377ff1cf2b2f1c4a82dfe62177'
DEN = 3 << 164
NODES = (-2,-1,0,1,2)
STENCIL = (1,-8,0,8,-1)


def check(test,reason):
    if not test:
        raise ValueError(reason)


def wave(raw):
    # (1+z) T'_k = k (1 + 2 sum_{j=1}^{k-1} T_j + T_k), k >= 1.
    a = [0]*len(raw)
    suffix = 0
    for k in reversed(range(len(raw))):
        a[k] = 48*((2+k)*raw[k] + (2 if k else 1)*suffix)
        suffix += k*raw[k]
    return a


def decode(blob):
    fields = json.loads(blob)
    check(type(fields) is list and len(fields)==7,'packet fields')
    for f in fields:
        check(type(f) is list and len(f)==24,'power coordinate')
        for row in f:
            check(type(row) is list and len(row)<=273 and all(type(v) is int for v in row),
                  'radial coordinate')
    return fields[:2]


def combine(rows,weights):
    return [sum(w*t for w,t in zip(weights,col,strict=True))
            for col in zip_longest(*rows,fillvalue=0)]


def tangent(samples):
    return [combine(rows,[w<<25 for w in STENCIL])
            for rows in zip(*samples,strict=True)]


def left(rows):
    return combine(rows,[(-1)**k for k in range(len(rows))])


def faces(inputs):
    start,end={},{}
    for j,(base,tan) in enumerate([('L','V'),('M','U')]):
        start[base]=[3*t for t in left(inputs[0,0][j])]
        start[tan]=left(tangent([inputs[0,k][j] for k in NODES]))
        end[tan]=tangent([inputs[128,k][j] for k in NODES])
    return start,end


def powers(coeffs):
    """Exact independent conversion of shifted Chebyshev series into powers of y."""
    previous,current=[-1,2],[1]  # T_{-1}=T_1
    out=[0]*len(coeffs)
    for c in coeffs:
        successor=[0]*(len(current)+1)
        for i,a in enumerate(current):
            out[i]+=c*a
            successor[i]-=2*a
            successor[i+1]+=4*a
        for i,a in enumerate(previous):
            successor[i]-=a
        previous,current=current,successor
    return out


def newton(samples):
    """Value and amplitude derivative at zero, in units 1/DEN."""
    check(len(samples)==5,'sample count')
    # 24 times the monic Newton coefficients, starting with the node -2.
    delta=list(samples)
    coeff=[]
    for i in range(5):
        coeff.append((factorial(4)//factorial(i))*delta[0])
        delta=[b-a for a,b in zip(delta,delta[1:])]
    value,slope=coeff[4],0
    for i in range(3,-1,-1):
        slope=value+(2-i)*slope
        value=coeff[i]+(2-i)*value
    check(value%24==0,'value divisibility')
    return 3*(value//24),slope*(3*(1<<27)//24)


def audit_faces(data,inputs,n):
    check(data['denominator']==3*2**164,'common denominator')
    check(powers(data['W'])==[48*(i+2)*c for i,c in enumerate(powers(n))],
          'trial power coefficients')
    a=data['start']
    b=data['end']
    checks={}
    for field,(base,tan) in enumerate([('L','V'),('M','U')]):
        left_slabs=[inputs[0,q][field] for q in range(-2,3)]
        width=max(len(r) for f in left_slabs for r in f)
        check(len(a[tan])==width and len(a[base])==max(map(len,left_slabs[2])),
              'launch degrees')
        for j in range(width):
            samples=[]
            for f in left_slabs:
                # Horner at x=-1, before interpolation in amplitude.
                val=0
                for r in reversed(f):
                    val=(r[j] if j<len(r) else 0)-val
                samples.append(val)
            check(newton(samples)==(a[base][j] if j<len(a[base]) else 0,a[tan][j]),
                  'launch Newton interpolation')
        checks[base]=len(a[base])
        checks[tan]=width
        check(len(b[tan])==24,'section power count')
        total=0
        for i,row in enumerate(b[tan]):
            r=[inputs[128,q][field][i] for q in range(-2,3)]
            check(len(row)==max(map(len,r)),'section radial count')
            for j,t in enumerate(row):
                check(newton([c[j] if j<len(c) else 0 for c in r])[1]==t,
                      'section Newton interpolation')
            total+=len(row)
        checks['section_'+tan]=total
    checks['W']=len(n)
    return checks


def launch_bounds(data):
    charges={}
    for f,target in [('L',[DEN]),('V',[]),('U',data['W'])]:
        diff=combine((data['start'][f],target),(1,-1))
        grad=[(4 if j else 2)*sum(k*diff[k] for k in range(j+1,len(diff),2))
              for j in range(len(diff)-1)]
        check(powers(grad)==[k*c for k,c in enumerate(powers(diff)) if k>0],
              'launch physical derivative')
        charges[f]=sum(map(abs,diff))
        charges[f+'y']=sum(map(abs,grad))
    return charges


def load(lin):
    inputs={}
    pins=[]
    digest=sha256()
    for i in range(129):
        row=[]
        for k in NODES:
            path=lin/str(k)/f'{i:03}.gz'
            data=gzip.decompress(path.read_bytes())
            h=sha256(data)
            row.append(h.hexdigest())
            digest.update(h.digest())
            lm=decode(data)
            if i in (0,128):
                inputs[i,k]=lm
        pins.append(row)
    check(digest.hexdigest()==PACKET_HASH,'packet digest')
    return inputs,pins


def write(path,item):
    blob=(json.dumps(item,separators=(',',':'),sort_keys=True)+'\n').encode('ascii')
    path.write_bytes(blob)
    return sha256(blob).hexdigest()


def build(out,lin):
    raw=MODE.read_bytes()
    check(sha256(raw).hexdigest()==MODE_HASH,'mode digest')
    mode=json.loads(raw)
    n=mode['n_chebyshev']
    check(mode['denominator']==1<<160 and len(n)==193 and all(type(t) is int for t in n),
          'trial definition')
    inputs,pins=load(lin)
    start,end=faces(inputs)
    data=dict(denominator=DEN,W=wave(n),start=start,end=end)
    checks=audit_faces(data,inputs,n)
    charges=launch_bounds(data)
    out.mkdir(exist_ok=True,parents=True)
    h=write(out/'data.json',data)
    report=dict(mode_sha256=MODE_HASH,packet_digest=PACKET_HASH,data_sha256=h,
                packet_sha256=pins,amplitudes=NODES,slabs=129,denominator=DEN,
                crosschecked_coefficients=checks,launch_abs_numerator=charges,
                time_basis='powers of 500*tau-257',radial_basis='T_j(2*y-1)')
    (out/'certificate.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
    print('Verified 645 packet identities and extracted launch and section',h)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--lin',type=Path,default=ROOT/'tmp/stage4-shape/lin')
    build(**vars(p.parse_args()))
