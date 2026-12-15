"""Continue the first odd pole and check changes in angle and resolution."""
import csv
from pathlib import Path
import sys
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'qnm'))
from panels import Background, Multi, grid
from sweep import inspect


def track(tau,jmax,n,angle=1.25,degree=None,fix=0.,scale=4.,save=False):
    bg=Background(tau,degree=degree,scale=scale)
    degrees=tuple(range(1,jmax+1,2))
    g=grid(n,angle)
    p=Multi(bg,g,degrees,trace_fix=fix)
    w,Y=p.near(2.015-.106j,k=1)
    m=p.mode(w[0],Y[:,0])
    row=dict(tau=tau,degree=getattr(bg,'degree',0),jmax=jmax,
             n=n,angle=angle,scale=scale,trace_fix=fix,
             clock=bg.clock,omega_real=m.om.real,omega_imag=m.om.imag)
    row.update(inspect(m))
    if save:
        np.savez_compressed(HERE/f'odd_{tau}.npz',om=m.om,tau=tau,scale=scale,
                            degree=row['degree'],points=g.points,counts=g.counts,
                            degrees=degrees,values=m.values)
    return row


def write(rows,dest,append=False):
    with dest.open('a' if append else 'w',newline='') as f:
        for i,args in enumerate(rows):
            row=track(*args)
            if i==0:
                writer=csv.DictWriter(f,fieldnames=list(row),lineterminator='\n')
                if not append: writer.writeheader()
            writer.writerow(row)
            print(args,"%.11f%+.11fi"%(row['omega_real'],row['omega_imag']),
                  ' '.join(f'{k}={row[k]:.3g}' for k in
                           ('ein','outer','ward','orbit','charge')),flush=True)
            f.flush()


runs=[(0,1,n) for n in (13,16,20)]
for tau in (.1,-.1):
    runs.extend([(tau,9,14),(tau,11,16),(tau,13,18)])

checks=[]
for tau in (.1,-.1):
    checks.extend([(tau,11,16,.75,20,.3,3.6),(tau,15,20,1.05,28,0.,4.,True)])


if __name__=='__main__':
    write(runs,HERE/'odd_multi.csv')
    write(checks,HERE/'crosschecks.csv')
