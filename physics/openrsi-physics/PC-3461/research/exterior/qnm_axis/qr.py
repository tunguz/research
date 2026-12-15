"""Cross-check determinant signs by the full shifted real QR spectrum."""
from transfer import transfer
from axis import Axis,np,linalg,HERE
import csv


def search(tau,degrees,n=8,shift=.2):
    p=Axis(tau,n,degrees)
    p.balance(3.)
    p.prep()
    M=transfer(p,shift)
    v=linalg.eigvals(M,overwrite_a=True,check_finite=False)
    v=v[abs(v)>1.e-10]
    z=shift-1/v
    near=z[(z.real>=.001)&(z.real<=50.)]
    real=near[abs(near.imag)<1.e-7]
    off=near[abs(near.imag)>=1.e-7]
    ans=dict(tau=tau,n=n,jmin=degrees[0],jmax=degrees[-1],shift=shift,size=len(M),
             nreal=len(real),real=' '.join(str(x) for x in sorted(real.real)),
             nearest_imag=min(abs(off.imag),default=None))
    return ans


if __name__=='__main__':
    with (HERE/'qr.csv').open('w') as f:
        writer=None
        for tau in (0.,.1,-.1,.25):
            for degrees in ([(j,) for j in range(8)] if tau==0 else [range(0,7,2),range(1,8,2)]):
                row=search(tau,degrees)
                if writer is None:
                    writer=csv.DictWriter(f,fieldnames=row,lineterminator='\n')
                    writer.writeheader()
                writer.writerow(row)
                f.flush()
                print(row,flush=True)
