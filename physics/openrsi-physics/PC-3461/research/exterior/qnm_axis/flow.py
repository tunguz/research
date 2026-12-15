"""Real determinant sign and log-variation along the positive growth axis."""
from axis import Axis,np,HERE
import csv,sys


def scan(tau,n,degrees,amplitude,scale,trace_fix):
    p=Axis(tau,n,degrees,scale=scale,trace_fix=trace_fix)
    p.balance(amplitude)
    p.prep()
    # The second interval adds enough shoulders to see the j=2 sign change.
    x=np.r_[np.geomspace(.001,.005,25)[:-1],np.geomspace(.005,50.,129)]
    results=np.array([p.signs(s) for s in x])
    signs,logs=results.T
    yield from (dict(tau=tau,n=n,jmin=degrees[0],jmax=degrees[-1],
                     amplitude=amplitude,scale=scale,trace_fix=trace_fix,
                     growth=s,sign=int(sign),logabs=z)
                for s,sign,z in zip(x,signs,logs))


def summarize(rows):
    x=np.array([r['growth'] for r in rows],float)
    signs=np.array([r['sign'] for r in rows],int)
    flips=np.flatnonzero(np.diff(signs)!=0)
    logs=np.array([r['logabs'] for r in rows],float)
    # A close missed double crossing affects finite differences of the logs.
    # These smoothness indicators have no interval guarantee.
    tail=logs[x>=.005]
    r=rows[0]
    return dict(tau=r['tau'],n=r['n'],jmin=r['jmin'],jmax=r['jmax'],
                changes=len(flips),
                lower=x[flips[0]] if len(flips) else None,
                upper=x[flips[0]+1] if len(flips) else None,
                changes_above_005=(x[flips]>=.005).sum(),
                max_abs_d4=max(abs(np.diff(tail,n=4))),
                min_d2=min(np.diff(tail,n=2)))


def jobs(fine):
    n,j,scale,amp,fix=(11,8,3.6,6.,.5) if fine else (8,6,4.,3.,0.)
    for tau in (0.,.1,-.1,.25):
        sectors=([p] for p in range(j+2)) if not tau else (range(p,j+p+1,2) for p in (0,1))
        for sector in sectors:
            yield tau,n,sector,amp,scale,fix


if __name__=='__main__':
    fine='--fine' in sys.argv
    name='flow_fine' if fine else 'flow_coarse'
    with (HERE/(name+'.csv')).open('w') as f,(HERE/(name+'_summary.csv')).open('w') as g:
        for i,job in enumerate(jobs(fine)):
            rows=list(scan(*job)); result=summarize(rows)
            if i==0:
                full=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
                summary=csv.DictWriter(g,fieldnames=result,lineterminator='\n')
                full.writeheader();summary.writeheader()
            full.writerows(rows);summary.writerow(result)
            f.flush();g.flush()
            print(result,flush=True)
