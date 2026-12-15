"""Compare resolutions, replay representative saved modes, and summarize."""
from itertools import groupby
import csv
from growth import HERE, read, ck
from rotation_refine import orbit_signal
import numpy as np
import sweep


def records(name):
    with (HERE/(name+'.csv')).open() as f:
        return list(csv.DictReader(f))


def number(row):
    return complex(float(row['re']),float(row['im']))


def replay(row,path):
    m=read(HERE/path)
    assert abs(m.om-number(row))<1.e-12 and m.K==int(row['K'])
    assert abs(m.bg.frequency(m.omega,2*m.K)-m.om)<1.e-12
    assert m.om.imag>0 and m.omega.real<0
    # Sample each segment on a denser set of angles and different radii.
    d=ck.inspect(m,n=13,nq=43)
    signal=orbit_signal(m,mu=np.polynomial.legendre.leggauss(37)[0])
    assert max(d['ein'],d['horizon'])<.001 and d['lorenz']<1e-5
    assert d['ward']<.001 and d['stress']>.1 and signal>.05
    return dict(audit_ein=d['ein'],audit_horizon=d['horizon'],
                audit_lorenz=d['lorenz'],audit_trace=d['trace'],
                audit_ward=d['ward'],audit_bdy_trace=d['bdy_trace'],
                audit_stress=d['stress'],audit_orbit=signal)


def growing(label,tau):
    rows=[]
    for name in ('growing_'+label, 'growing_'+label+'_alt', 'refined_'+label):
        for r in records(name):
            r['name']=name
            rows.append(r)
    for r in records('balanced'):
        if float(r['tau'])==tau:
            r['name']='balanced'
            rows.append(r)
    if label=='large':
        for r in records('large20'):
            r.update(name='large20',k=-.85)
            rows.append(r)
    byK=lambda r:int(r['K'])
    for K,sub in groupby(sorted(rows,key=byK),byK):
        cases=list(sub)
        if K<=3:
            r,=[c for c in cases if c['name']=='balanced' and
                int(c['degree'])==28 and float(c['k'])<0]
        else:
            r,=[c for c in cases if c['name']=='refined_'+label]
        om=number(r)
        assert len(cases)>=3 and any(float(c['k'])==0 for c in cases)
        delta=max(abs(om-number(c)) for c in cases)
        assert delta<1.e-6 and all(number(c).imag>0 for c in cases)
        path='modes/'+('balanced' if K<=3 else 'rot')+f'_{tau}_{K}.npz'
        yield dict(tau=tau,m_psi=2*K,m_phi=0,re=om.real,im=om.imag,
                   e_time=1/om.imag,horizon_shift=om.real-float(r['offset']),
                   max_delta=delta,**replay(r,path),file=path)


def damped():
    for label in ('plus','minus'):
        for r,v,k in zip(records(label), records(label+'_coarse'),records('control')):
            assert r['key']==v['key']==k['key']
            key=r['key']
            delta=abs(number(r)-number(v))
            assert number(r).imag<0 and delta<1.e-5
            assert float(r['orbit'])>.01 and float(r['stress'])>.1
            assert max(float(r[x]) for x in ('ein','lorenz','ward','trace'))<1.e-4
            if label=='plus':
                m=sweep.read(HERE/'modes'/f'mode_{key}.npz')
                assert abs(m.om-number(r))<1.e-12
            yield dict(tau=r['tau'],key=key,seed_j=sweep.seeds[key][0],
                       re=r['re'],im=r['im'],max_delta=delta,
                       kerr_re=k['re'],kerr_im=k['im'],ein=r['ein'],ward=r['ward'],orbit=r['orbit'])


def save(name,rows):
    with (HERE/(name+'.csv')).open('w') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0],lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


if __name__=='__main__':
    control={int(r['K']):complex(float(r['Re']),float(r['Im']))
             for r in records('../qnm_kerr/charged_modes') if float(r['s'])==1.4}
    differences=[abs(number(r)-control[int(r['K'])]) for r in records('growing_kerr')]
    assert max(differences)<1.e-8
    print('Largest discrepancy from the independent rotating Kerr control',max(differences))
    neutral=list(damped())
    assert len(neutral)==38
    save('damped',neutral)
    rotating=[]
    for name,tau in [('plus',.1),('minus',-.1),('large',.25)]:
        rows=list(growing(name,tau))
        print(name,len(rows),{k:max(r[k] for r in rows) for k in ('max_delta','audit_ein','audit_ward')})
        rotating.extend(rows)
    assert len(rotating)==17
    save('growing',rotating)
