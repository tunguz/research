"""Replay short-time waves and archive the resolved invariant response."""
import csv
import numpy as np
from tensor_wave import Pulse, HERE, BOX, geom_jets

def scan(key,n,nt,save=False):
    data=np.load(HERE/(key+'.npz'))
    wave=Pulse(data,n)
    center=slice(n//2,n//2+1)
    _,dg,_=geom_jets(data,wave.z[center],wave.x[center])
    labels=dg[:,3:,1,1:3]
    rank=np.linalg.det(labels)[0]
    assert abs(rank)>.1
    h,v=wave.run(.016,nt)
    audit,observable=wave.inspect(h,v)
    assert wave.safe>.03
    if n>=144:
        assert audit['div']<3.e-8 and audit['rel']<4.e-8
    if save:
        np.savez_compressed(HERE/(key+'_pulse.npz'),du=BOX[0]*(np.arange(n)*2/n-1),
                            mu=wave.x,t=.016,delta_phi=observable)
    return dict(file=key,n=n,nt=nt,guard=wave.safe,det_labels=rank,**wave.meta,**audit)


if __name__=='__main__':
    rows=[]
    for key in ['fine25','test25','fine10','fine50']:
        runs=[(48,16),(96,32),(144,48),(192,64)] if key=='fine25' else [(144,48)]
        for n,nt in runs:
            r=scan(key,n,nt,n==192)
            rows.append(r)
            print(key,n,'energy %.9g guard %.4g div %.2g E %.2g center %.10g'%
                  (r['E'],r['guard'],r['div'],r['ein'],r['center']),flush=True)
    with (HERE/'pulse.csv').open('w') as f:
        out=csv.DictWriter(f,rows[0].keys(),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)
