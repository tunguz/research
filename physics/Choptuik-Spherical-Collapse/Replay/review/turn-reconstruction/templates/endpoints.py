"""Direct rational node checks, without the composition or interpolation kernel."""
from fractions import Fraction as F
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[3]
MULT=F('100.15346556405219474910905')


def val(c,x):
    return sum(v*x**i for i,v in enumerate(c))


def field(name):
    return json.loads((ROOT/'plan/centre_cone/results'/f'bondi_stage4_{name}.json').read_bytes())


def target(r,sign):
    h=F(val(field('ray_initial')['rt_w'],sign),2**200)
    for i,(mode,bits) in enumerate([('refined_mode',160),('quadratic_profile',54)],1):
        row=field(mode)['n_chebyshev']
        w=2*val(row,sign)
        if sign==1:
            w+=sum(2*j*j*c for j,c in enumerate(row))
        h+=F(w,1<<bits)*(r*MULT)**i
    return h


def check(directory):
    receipt=json.loads((directory/'certificate.json').read_bytes())
    data=(directory/'data.json').read_bytes()
    if sha256(data).hexdigest()!=receipt['data_sha256']:
        raise ValueError('data digest')
    allfields=json.loads(data)
    checked=0
    for key in ('predecessor','positive','negative'):
        raw=(directory/(key+'.json')).read_bytes()
        if sha256(raw).hexdigest()!=receipt[key]['residual_sha256']:
            raise ValueError('polynomial digest')
        poly=json.loads(raw)
        S=receipt['denominator']
        eps0,eps1=receipt[key]['H_error']
        pred=key=='predecessor'
        for node in range(-2,3) if pred else range(9):
            if pred:
                packet=ROOT/f'tmp/stage4-shape/lin/{node}/128.gz'
                r=F(node,1<<27)
                t=r/F('3.63e-6')
                a=allfields[key]
                tau=val(a['a'],r*(1<<14))/a['denominator']
            else:
                base=ROOT/'tmp/stage4-late'/str((1 if key=='positive' else -1)*node*453000000)
                packet=base/'0/0128.gz'
                h,row=json.loads((base/'cut.json').read_bytes())
                tau=F(h,1<<88)
                t=F(node,4)-1
            x=500*tau-257
            L,M=json.loads(gzip.decompress(packet.read_bytes()))[:2]
            scale=1<<(164 if pred else 104)
            E=val([sum(F(c,1-j*j) for j,c in enumerate(p) if j%2==0) for p in L],x)/scale
            for sign in (-1,1):
                G=target(r,sign) if pred else F(val(row,sign),1<<104)
                l=val([val(p,sign) for p in L],x)/scale
                m=val([val(p,sign) for p in M],x)/scale
                H=E*m+l*l*G
                model=val([val(p,sign) for p in poly],t)/(4*S**4)
                if abs(H-model)*S>eps0+eps1*abs(t)**len(poly):
                    raise ValueError((key,node,sign))
                checked+=1
    if checked!=46:
        raise ValueError('coverage')
    print('46 signed endpoint inclusions against the raw nodal proposals')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    check(p.parse_args().out)
