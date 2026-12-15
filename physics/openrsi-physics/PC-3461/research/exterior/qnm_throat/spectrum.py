"""Numerical levels and exponents. The interval proof is in certify.py."""
import csv
import numpy as np
from check_form import HERE, get, bg, weyl
import transverse


def levels(tau,kind,cut=20):
    profile=get(tau)
    if kind=='matched':
        profile=bg.kerr(profile['m'])
    mat=weyl.assemble(profile,cut)
    vals,U=np.linalg.eigh((mat+mat.T)/2)
    vals,U=vals[:6],U[:,:6]
    residual=weyl.strong_residuals(profile,cut,vals,U)
    (other,other_res)=transverse.solve(profile,cut,67,6)[0]['DR']
    smaller=weyl.spectrum(profile,cut-6)[:6]
    assert max(residual)<1e-8 and max(other_res)<1e-8
    assert max(abs(other-vals))<1e-9 and max(abs(vals-smaller))<1e-9
    labels=np.array([j for j,s,T in weyl.channels(cut)])
    for i,val in enumerate(vals):
        j=labels[abs(U[:,i]).argmax()]
        assert np.linalg.norm(U[labels%2!=j%2,i])<1e-8
        if not tau:
            assert min(abs(weyl.homogeneous(7/26,j)-val))<1e-9
        nu=np.sqrt(.25+val)
        yield dict(tau=tau,kind=kind,rank=i+1,dominant_j=j,parity='odd' if j%2 else 'even',
                   eigenvalue=val,bf_gap=val+.25,h_plus=.5+nu,h_minus=.5-nu,twice_nu=2*nu,
                   strong_residual=residual[i],transverse_residual=other_res[i],
                   transverse_shift=other[i]-val,grid_shift=smaller[i]-val)


def radial():
    """Verify the scalar equation and the exact horizon curvature derivative."""
    import sympy as sy
    a,r,h=sy.symbols('a r h',positive=True)
    F=a**(-h)*(1+r*a/2)**(-h)
    f=F.diff(a)
    for q in (F,f):
        assert sy.simplify((2*q.diff(a,r)+(r**2*q.diff(r)).diff(r))/q-h*(h-1))==0
    assert sy.simplify(f.diff(r,2).subs(r,0)-h*(h+1)*(2-h)*a**(1-h)/4)==0
    print('PASS reduced radial equation and horizon curvature power')


if __name__=='__main__':
    rows=list(levels(0.,'seed'))
    for tau in (.1,-.1,.25):
        for kind in ('non-Kerr','matched'):
            rows.extend(levels(tau,kind))
    with (HERE/'spectrum.csv').open('w') as f:
        w=csv.DictWriter(f,rows[0].keys(),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
    for k in ('strong_residual','transverse_residual','transverse_shift','grid_shift'):
        print(k,max(abs(r[k]) for r in rows))
    radial()
