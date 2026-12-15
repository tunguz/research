"""Check the independent physical Einstein equations off the solver mesh."""
import csv
from pathlib import Path
from metric import *
from gram import einstein, normalized, spin_density
from shoot_check import circularity

def check(g, nq=52):
    x,w=roots_legendre(nq)
    spin0=2*axes._source()[g.tau][1]['j_left']
    for r in (.2,.75,g.start,2.,4.,8.,16.,32.,64.,128.,256.,512.,1024.,2048.,4096.,8192.,16384.):
        jets=g.metric(r,x)
        G,H=quotient(*jets)
        R=max(np.max(abs(q)) for q in normalized(G[0],H[0],*einstein(*G,*H)))
        circ=circularity(jets,G,H)
        spin=np.einsum('i,ij->j',w,spin_density(*G[:2],H[0]))
        drift=abs(spin[0]/spin0-1)
        if r>=g.start:
            vals=g.outer(r,x,raw=True)
            res=sh.einstein(np.linalg.inv(vals[0]),[],vals)[0]
            gnc=np.max(abs(res))
        else: gnc=np.nan
        uv=g.source(r)
        moments=g.moments(r)
        yield dict(r=r,gram=R,curl=circ,spin=drift,gnc=gnc,T=uv['T'],omega=uv['omega'],
                   min_dU=min(uv['dU']),min_E=min(uv['E']),min_F=min(uv['F']),min_N=min(uv['N']),
                   **{k+str(j):moments[k][j] for k in ['q','N','E','F','V']
                      for j in (range(1,9,2) if k=='V' else range(0,11,2))})

def run():
    rows=[]
    for tau,n in [(0,16),(.1,16),(.25,16),(.5,16),(.25,12),(.5,12),(.25,14),(.5,14),(.25,18),(.5,18)]:
        ex=Exterior(tau,n)
        for d in check(ex):
            row=dict(tau=tau,angular=n,**d)
            rows.append(row)
            print(tau,n,*['%.5g'%d[k] for k in ['r','gram','curl','spin','gnc','q4']],flush=True)
    with (Path(__file__).parent/'audit.csv').open('w') as f:
        out=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
if __name__=='__main__': run()
