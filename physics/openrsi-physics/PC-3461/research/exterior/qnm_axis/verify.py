"""Fast checks of the real-axis computation and archived physical modes."""
import csv
from axis import Axis,np,linalg,HERE,Grid
from flow import summarize
from transfer import transfer
from sweep import read
from filter_mode import orbit_signal
from modes import seeds
from compare import compare
import charged_check


def dense_check():
    p=Axis(.1,6,(0,2),mesh=Grid([0.,.025,.27,.63,1.],[6,6,6,8]))
    p.balance(5.)
    p.prep()
    A,B=p.dense()
    for x in [.03,.25,1.]:
        M=A+x*B
        lu,piv=linalg.lu_factor(M)
        u=((-1)**np.count_nonzero(piv!=np.arange(len(piv)))*np.prod(np.sign(lu.diagonal())),
           np.log(abs(lu.diagonal())).sum())
        s=p.signs(x)
        assert s[0]==u[0] and abs(s[1]-u[1])<1.e-6
        # Compare factorized application against a direct dense solve.
        X=transfer(p,x)
        ix=np.r_[np.concatenate([r[1] for r in p.parts]),p.grid.inter]
        perm=(ix[:,None]*p.d+np.arange(p.d)).ravel()
        direct=linalg.lu_solve((lu,piv),B)[np.ix_(perm,perm)]
        err=np.linalg.norm(X-direct)/np.linalg.norm(direct)
        print('transfer discrepancy',x,err)
        assert err<1.e-6


def load(name):
    with (HERE/(name+'.csv')).open() as f:
        return list(csv.DictReader(f))


def check_flows():
    counts=[]
    for label in ('coarse','fine'):
        rows=load('flow_'+label)
        summaries=load('flow_'+label+'_summary')
        assert len(rows)==len(summaries)*153
        for k,s in enumerate(summaries):
            expected=int((float(s['tau'])==0 and int(s['jmin'])==2) or
                         (float(s['tau'])!=0 and int(s['jmin'])==0))
            r=summarize(rows[153*k:153*(k+1)])
            assert r['changes']==expected and r['changes_above_005']==0
            assert r['min_d2']>0 and r['max_abs_d4']<.03
            if label=='coarse':
                counts.append((r,expected))
    qr=load('qr')
    assert len(qr)==len(counts)
    for a,(r,n) in zip(qr,counts):
        assert a['tau']==r['tau'] and a['jmin']==r['jmin'] and a['jmax']==r['jmax']
        assert int(a['nreal'])==n
        if n:
            assert r['lower']<float(a['real'])<r['upper']
    print('sign and QR tables consistent')


def check_modes():
    with (HERE/'audit.csv').open('w') as f:
        writer=None
        for row,alt,tau in zip(load('modes'),load('arpack_check'),seeds):
            m=read(HERE/f'axis_{tau}.npz')
            assert abs(m.om-1j*float(row['sigma']))<1.e-13
            assert abs(m.om-1j*float(alt['sigma']))<1.e-8
            m.K=0
            d=charged_check.inspect(m,n=13,nq=43)
            orbit=orbit_signal(m,mu=np.polynomial.legendre.leggauss(43)[0])
            assert m.om.imag>.002 and d['ein']<5e-4 and d['horizon']<5e-4
            assert d['stress']>.7 and orbit>.15 and d['ward']<1e-3
            audit=dict(tau=tau,sigma=m.om.imag,orbit=orbit,**d)
            if writer is None:
                writer=csv.DictWriter(f,fieldnames=audit,lineterminator='\n')
                writer.writeheader()
            writer.writerow(audit)
            print(tau,m.om,d['ein'],d['ward'],orbit)
    assert min(r['overlap'] for r in compare())>.9997


if __name__=='__main__':
    dense_check()
    check_modes()
    check_flows()
