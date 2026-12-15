"""Audit the stored comparison and replay small direct matrix checks."""
from pathlib import Path
import csv
import numpy as np
from count import Blocks, Multi, Grid, Background
from near_zero import Regular
from direct_kerr import build, locate
from scipy import linalg

HERE=Path(__file__).resolve().parent


def load(file):
    with (HERE/(file+'.csv')).open() as f:
        return [{k:float(v) for k,v in row.items()} for row in csv.DictReader(f)]


def determinant_check():
    # Direct, unscaled, uncondensed collocation including every interface row.
    g=Grid([0.,.017,.25,.62,1.],[5,6,6,7])
    g.z=g.z.real
    p=Multi(Background(.1,scale=4.),g,(0,2))
    blocks=Blocks(p)
    d=p.d
    A,B=[np.zeros((p.n*d,p.n*d)) for _ in range(2)]
    for k,sl in enumerate(g.sections):
        D,DD=g.D[k]
        for i,r in enumerate(range(sl.start,sl.stop)):
            rows=slice(r*d,(r+1)*d)
            cols=slice(sl.start*d,sl.stop*d)
            if r in g.inter:
                A[rows,cols]+=(1 if i else -1)*np.kron(D[i],np.eye(d))
            else:
                G,J,K,T,V=[a[r] for a in p.ops]
                A[rows,rows]=G
                A[rows,cols]+=np.kron(D[i],J)+np.kron(DD[i],K)
                B[rows,rows]=T
                B[rows,cols]+=np.kron(D[i],V)
    errs=[]
    for x in (.22,.05+.5j,1.1j):
        L,piv=linalg.lu_factor(A+x*p.bg.clock*B)
        val=np.log(L.diagonal().astype(complex)).sum()+1j*np.pi*np.sum(piv!=np.arange(len(piv)))
        errs.append(blocks.logdet(x)-val)
    drift=max(abs(np.expm1(np.array(errs)-errs[0])))
    print('complex determinant versus full matrix',drift)
    assert drift<2.e-6
    w=np.array([0.,1.e-9,1.e-4,.05,.2,.9,1.])
    args=w,np.array([-.51,.24,.79])
    jets=[c(0.,scale=3.6).jet(*args,compact=True) for c in (Regular,Background)]
    err=max(np.max(abs(u-v)/(1+abs(v))) for u,v in zip(*jets))
    print('regularized versus original Kerr jets',err)
    assert err<1.e-10


def audit():
    for J in (4,5,6,7):
        tab=load(f'ring{J}')
        assert len(tab)==9
        assert all(max(abs(x['turn']),abs(x['coarse']))<1.e-6 and x['largest']<.4 for x in tab)
    for J in (4,5):
        tab=[x for x in load(f'stable{J}') if x['tau']]
        assert len(tab)==9
        assert all(max(abs(x['turn']),abs(x['coarse']))<1.e-6 and x['largest']<.15 for x in tab)
    for n in (9,10):
        tab=load(f'reference{n}')
        assert len(tab)==(18 if n==9 else 24)
        assert max(x['norm_error'] for x in tab)<.025
        assert all(x['count']==int(x['level']==6 and x['j']==2) for x in tab)
    tab=load('stagger')
    assert len(tab)==12 and {x['expected'] for x in tab}=={-1,0,1}
    assert all(abs(x['turn']-x['expected'])<1.e-5 and abs(x['coarse']-x['expected'])<1.e-5 for x in tab)
    print('reference spectra, common windows and shifted windows consistent')
    fine=load('branch_fine')
    coarse=load('branch_coarse')
    assert len(fine)==len(coarse)==10
    assert all(u['tau']<v['tau'] and u['sigma']>v['sigma']>0 for u,v in zip(fine,fine[1:]))
    assert max(abs(x['re']) for x in fine)<1.e-9
    assert min(r['min_overlap'] for r in fine)>.9997
    diff=max(abs(r['sigma']-v['sigma']) for r,v in zip(fine,coarse))
    print('two branch sweeps, largest shift',diff)
    assert diff<4.e-7
    assert abs(load('alternate')[0]['sigma']-fine[-1]['sigma'])<1.e-8
    assert max(x['ein'] for x in fine)<.0002
    matched=[x for x in load('matched') if x['n']==21]
    assert len(matched)==4
    assert all(x['minimum']/x['next']<1.e-6 for x in matched)
    rate,*_=locate(build(n=16))
    assert abs(rate-matched[0]['exterior'])<5.e-9
    print('direct all-equations Kerr growth',rate)
    for v in matched:
        print('tau %+.2f relative change %+.5f%%'%(v['tau'],(v['ratio']-1)*100))


if __name__=='__main__':
    determinant_check()
    audit()
