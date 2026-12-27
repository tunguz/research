"""Also bound the paper's full radius-1/1000 complex correction family."""
from fractions import Fraction as F
from math import factorial
import argparse
from pathlib import Path
import json
import rational_strip as r


def verify():
    r.ETA=F(1,1000)
    nu,a,b=r.table()
    w=r.time_weights()
    A=r.field(a,0,w)
    B=r.field(b,1,w)
    lo,hi=nu-r.EPS,nu+r.EPS
    mean,price=A[3:]
    cmin,cmax=lo-mean-price,hi-mean+price
    r.require(cmin>F('.238'),'clock')
    n=r.CELLS
    nodes=[(r.at_node(A,z),r.at_node(B,z)[2]) for z in map(r.chebyshev,range(n+1))]
    lower,upper=F(1),F(1)
    neg,pos,p=F(0),F(0),F(0)
    for i,((a,b),(c,d)) in enumerate(zip(nodes,nodes[1:])):
        m=min(0,a[0],c[0])
        M=max(0,a[1],c[1])
        right=F(i+1,n)
        h=1+m*right/lo
        r.require(h>F('.463'),'strip H')
        lower=min(lower,h)
        upper=max(upper,1+right*max(a[2],c[2])/lo)
        neg+=r.up(-m/(lo*(n+i)))
        pos+=r.up(M/(lo*(n+i)))
        p+=r.up(right*max(b,d)**2/(lo**2*h*(n+i+1)))
    G=hi*r.expup(p+neg)/cmin
    chart=dict(nu_min=lo,c_min=cmin,c_max=cmax,H_min=lower,H_max=upper,negI=neg,posI=pos,
               Pg=p,G=G,q2=max(x[2] for x,y in nodes),q4=max(y for x,y in nodes))
    cap=r.source(chart,A,B)['M']
    cost=cap*r.EPS/(r.ETA-r.EPS)
    ratio=sum((-r.STRIP)**j/factorial(j) for j in range(33))
    err=cost+r.up(2*cap*ratio**195/(1-ratio))
    r.require(cap<F('1.415e35') and err<F('9.66e-16'),'strip cap')
    vals=dict(M=cap,correction=cost,error=err,H_min=lower,c_min=cmin,G=G,negI=neg,posI=pos,Pg=p)
    print({k:float(v) for k,v in vals.items()})
    return dict(input_sha256=r.PIN,eta=str(r.ETA),radius=str(r.STRIP),
                bounds={k:str(v) for k,v in vals.items()})


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.parse_args().out.write_text(json.dumps(verify(),sort_keys=True,indent=2)+'\n')
