"""Short exact checks of the reported Schur count and component bounds.

This is a supplementary check. It cannot certify the sampled determinant
or the continuous path bounds. Rebuild those with rebuild.py.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd
import hashlib
import json

HERE=Path(__file__).resolve().parent

def require(ok,label):
    if not ok:
        raise ArithmeticError(label)

def count(model):
    """Integer Schur reduction, tracking any loss of high zero coefficients."""
    require(len(model)==82 and all(type(n) is int for n in model)
            and model[-1]==1024,'model')
    p=list(model)
    gap=Q(1)
    history=[]
    while len(p)>1:
        first,last=p[0],p[-1]
        a,b=abs(first),abs(last)
        require(a!=b and last!=0,'no strict elimination')
        gap=min(gap,1-Q(min(a,b),max(a,b)))
        if a<b:
            p=[last*x-first*y for x,y in zip(p[1:],p[-2::-1],strict=True)]
            history.append('z')
        else:
            p=[first*x-last*y for x,y in zip(p[:-1],p[:0:-1],strict=True)]
            history.append('r')
        g=gcd(*p)
        require(g!=0,'zero polynomial')
        p=[x//g for x in p]
        while p[-1]==0:
            p.pop()
    return ''.join(history),gap

def contour(data,Z,eps):
    steps,gap=count(data['model_1024'])
    require(steps==data['steps'] and steps.count('z')==data['inside']==78 and
            gap>=Q(data['schur_gap_floor'])>0,'rank')
    require(0<=Q(data['det_change'])**2<Q(data['det_square_floor']),'homotopy')
    nu=Q('.16831')
    a=Q('.045')+Q('.16830')/2-Z
    b,d=[sum(e*Q(x) for e,x in zip(eps,row,strict=True))
         for row in zip(*data['gains'],strict=True)]
    require(a>0 and b>0 and d>0 and b*b+(Z*b*b+nu*d*d)/(2*a)<Q('.6')**2,'inner gain')

def line(rows,trial):
    (s,t),(a,b),(c,d)=[list(map(Q,row)) for row in rows]
    require(all(x>=0 for x in (s,t,a,b,c,d)) and s*s+t*t<2103**2,'full norm')
    r=Q('41.25')
    require(55*a+b<55*r and 55*c+d<r,'complement')
    det=(100-a)*(100-d)-b*c
    K,J=Q('.03022'),Q('59.4')
    require(det>0 and (100-d)**2+b*b+c*c+(100-a)**2<(K*det)**2,'Neumann K')
    require(((100-d)*s+t*c)**2+(s*b+(100-a)*t)**2<(J*det)**2,'Neumann J')
    e,delta=Q('1e-18'),Q(trial['total_up'])
    u=(1+e)/(1-e)
    err=(1+J*u)*delta/(1-e)
    dv=K*u*delta
    v=u+dv/(1-e)
    left=(1+J*v)/(1-e)
    require(0<delta<Q('6.104e-16') and err<Q('3.69e-14') and dv<Q('1.85e-17'),'eigenpair')
    require(left<Q('60.41') and left*dv<Q('1.12e-15'),'overlap')
    p=(1+e+dv)*left
    rem=(1+p)*56*v
    require(rem<3800 and rem+p<3900,'powers')

def main():
    data=json.loads((HERE/'certificate.json').read_bytes())
    for name,h in data['evidence'].items():
        path=HERE/name
        if name.startswith('trial/'):
            path=HERE.parent/'trial-independent'/path.name
        require(hashlib.sha256(path.read_bytes()).hexdigest()==h,'evidence '+name)
    fd=json.loads((HERE/'finite.json').read_text())
    trial=json.loads((HERE.parent/'trial-independent/certificate.json').read_text())
    require(Q('.16830')<Q(data['nu'][0])<Q(data['nu'][1])<Q('.16831'),'scale')
    contour(fd['inner'],Q(data['NQ']),list(map(Q,data['eps'])))
    line(data['forward']['columns'],trial)
    print('Exact integer Schur count 78. Rational feedback, eigenpair and power checks passed.')

if __name__=='__main__':
    main()
