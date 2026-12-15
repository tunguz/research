"""Recheck archived growing and odd modes on an independent angular mesh."""
import csv
from pathlib import Path
import sys
import numpy as np
import filter_mode as fm

HERE=Path(__file__).resolve().parent
QNM=HERE.parent/'qnm'
sys.path.insert(0,str(QNM))
from sweep import read as read_odd
from growth import read as read_rotating


def inspect(m):
    mu=np.polynomial.legendre.leggauss(49)[0]
    z=np.linspace(.253,.977,15)
    outer=fm.report(m,z,mu)
    horizon=fm.report(m,[0.],mu)
    K=getattr(m,'K',0)
    return dict(tau=m.bg.tau,K=K,real=m.om.real,imag=m.om.imag,
                orbit=fm.orbit_signal(m,z,mu),stress=outer['stress'],
                ward=outer['ward'],bdy_trace=outer['bdy_trace'],
                horizon_ein=horizon['ein'],outer_ein=outer['ein'],
                horizon_lorenz=horizon['lorenz'],outer_lorenz=outer['lorenz'])


def archives():
    for tau in (.1,-.1):
        path=HERE/f'odd_{tau}.npz'
        yield path.name,read_odd(path)
    for label in ('p','m'):
        for K in range(3,9):
            path=QNM/'modes'/f'grow{label}{K}.npz'
            if path.is_file():
                yield path.name,read_rotating(path)


if __name__=='__main__':
    with (HERE/'indicators.csv').open('w',newline='') as f:
        for i,(name,m) in enumerate(archives()):
            row=dict(archive=name,**inspect(m))
            if i==0:
                writer=csv.DictWriter(f,fieldnames=list(row),lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            print(name,' '.join(f'{k}={row[k]:.3g}' for k in
                                ('orbit','stress','ward','horizon_ein','outer_ein')))
