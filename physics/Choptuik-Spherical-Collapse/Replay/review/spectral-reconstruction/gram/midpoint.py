"""Supplementary check of the paper's degree-22 midpoint Taylor inequalities."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from math import comb
from pathlib import Path
import json

import build as g
from flint import arb, ctx


def check_panel(i):
    A,_=g.field(i)
    H=[g.total(A[j]*(arb(comb(j,k))/2**(j+1)) for j in range(k,6)) for k in range(6)]
    b=list(map(g.frob,H))
    den=23-sum(b)
    g.require(den>0,'recurrence denominator')
    def majorant(coeff):
        T=[g.ident]
        for j in range(22):
            T.append(g.total(coeff[k]*T[j-k] for k in range(min(j,5)+1))/(j+1))
        u=list(map(g.frob,T[17:]))
        return g.ceiling(sum(v*sum(u[5-k:]) for k,v in enumerate(b))/den)
    row=[i,majorant(H),majorant([-h.transpose() for h in H])]
    g.require(max(row[1:])*10**39<5*2**g.FIXED,'midpoint bounds')
    return row


def main(temporal,out,jobs):
    ctx.prec=164
    key=sha256(temporal.read_bytes()).hexdigest()
    nu=g.scale()
    args=(temporal,[tuple(map(int,x.man_exp())) for x in (nu.mid(),nu.rad())],164)
    with ProcessPoolExecutor(max_workers=jobs,initializer=g.setup,initargs=args) as pool:
        rows=list(pool.map(check_panel,range(2048),chunksize=4))
    g.require([r[0] for r in rows]==list(range(2048)) and
              key==sha256(temporal.read_bytes()).hexdigest(),'ordering or array')
    maxima=[max(x) for x in list(zip(*rows))[1:]]
    print(maxima,[x/2**192 for x in maxima])
    out.write_text(json.dumps(dict(temporal_sha256=key,reference=g.PIN,bits=164,units=g.FIXED,
                                   maxima=maxima,rows=rows),separators=(',',':'))+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--temporal',required=True,type=Path)
    p.add_argument('--out',required=True,type=Path)
    p.add_argument('--jobs',default=12,type=int)
    main(**vars(p.parse_args()))
