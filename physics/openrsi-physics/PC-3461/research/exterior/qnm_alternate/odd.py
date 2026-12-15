"""Track the Kerr odd j=1 slow pole using ingoing contour and real pencils."""
import csv
from pathlib import Path
import sys
import numpy as np
import filter_mode as fm

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'qnm'))
from pencil import Background, Pencil
from contour import Bent, path


def inner_test(m,mu):
    # Evaluate the field equations on the contour, using a real positive norm
    # at the corresponding real coordinate, independent of complex phase.
    t=np.r_[0,np.arange(.5,20,1)/20]
    z=m.join*path(t,m.kappa)[0]
    bg=fm.unpack(m.bg.jet(z,mu))
    H=fm.unpack(m.jet(z,mu),-1j*m.omega)
    J=fm.observer(np.linalg.inv(m.bg.jet(z.real,mu)[0].reshape(-1,5,5)))
    E,C,tr=fm.lin_einstein(bg,H)
    norm=max(fm.magnitude(J,H[0]))
    return dict(inner_ein=max(fm.magnitude(J,E))/norm,
                inner_lorenz=max(fm.magnitude(J,C))/norm,
                inner_trace=max(abs(tr))/norm)


def diagnostics(m):
    mu=np.polynomial.legendre.leggauss(29)[0]
    z=np.linspace(.259,.973,17)
    r=fm.report(m,z,mu)
    r.pop('physical',None)
    r.pop('usable',None)
    r['orbit']=fm.orbit_signal(m,z,mu)
    r['charge']=max(fm.charge_test(m))
    if hasattr(m,'join'):
        r.update(inner_test(m,mu))
    else:
        s=fm.report(m,np.linspace(0,.25,19),mu)
        for k in ('ein','lorenz','trace'):
            r['inner_'+k]=s[k]
    return r


def track(tau,jmax,ni,no,kappa=.8,degree=None,scale=4,trace_fix=0.):
    bg=Background(tau,degree=degree,scale=scale)
    degrees=tuple(range(1,jmax+1,2))
    p=(Bent(bg,ni,no,degrees,kappa=kappa,trace_fix=trace_fix) if ni
       else Pencil(bg,no,degrees,trace_fix=trace_fix))
    w,Y=p.near(2.015-.106j,k=1)
    m=p.mode(w[0],Y[:,0])
    del p
    row=dict(tau=tau,degree=getattr(bg,'degree',0),jmax=jmax,
             ni=ni,no=no,kappa=kappa if ni else 0,scale=scale,trace_fix=trace_fix,
             omega_real=m.om.real,omega_imag=m.om.imag)
    row.update(diagnostics(m))
    return row


def write(rows,dest):
    with dest.open('w',newline='') as f:
        for i,args in enumerate(rows):
            row=track(*args)
            if i==0:
                writer=csv.DictWriter(f,fieldnames=list(row),lineterminator='\n')
                writer.writeheader()
            writer.writerow(row)
            print(args,"%.11f%+.11fi"%(row['omega_real'],row['omega_imag']),
                  ' '.join(f'{k}={row[k]:.3g}' for k in
                           ('ein','inner_ein','ward','orbit','charge')),flush=True)
            f.flush()


main=[
    (0,1,0,60,0,None,2.5),
    (0,1,26,30),
    (0,1,34,40),
    (.1,5,20,24),
    (.1,9,23,26),
    (.1,11,25,28),
    (.1,13,28,32),
]


if __name__=='__main__':
    write(main,HERE/'odd.csv')
