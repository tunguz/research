"""First stationary radial derivative in Gaussian null coordinates.

This numerical illustration uses the actual two profiles, with trace
normalized to one. The rigorous solvability proof is separate in local.md.
"""
import csv
from math import factorial
from pathlib import Path
import sys
import numpy as np
from numpy.polynomial.legendre import Legendre
from numpy.polynomial.chebyshev import Chebyshev
from scipy.linalg import solve, eigvalsh

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'spectrum'))
sys.path.insert(0,str(HERE.parent/'reconstruction'))
from einstein import Jet, curvature
from backgrounds import load
import transverse as LL


def fields(tau):
    name,path = {-6:('n1_-6_N64','audit_profiles.json'),
                 4:('n1_4_N80','fourier_profiles.json'),
                 0:('n1_0','profiles.json')}[tau]
    return load(name,HERE.parent/'spectrum'/path)


def solve_first(bg,n=32):
    nq = 2*n+24
    Y,U,g,weights,_ = LL.evaluate(bg,n,nq)
    x = LL.basis(n,nq)[0]
    A = (1-x*x)*bg['B'](x)/g
    h = np.stack([-A**.5*bg['G'].deriv()(x),np.zeros_like(x),bg['P'](x)**.5],axis=1)/g[:,None]
    source = np.einsum('ai,aj->aij',h,h)/2-(h*h).sum(axis=1)[:,None,None]*np.eye(3)/6
    # k=I/3+Y*c, with LL(I/3)=source.
    B = LL.flatten(LL.scalar(g**3*weights)*Y)
    H = LL.dgemm(1,B,LL.flatten(U),trans_b=True)
    rhs = -np.einsum('ij,j->i',B,source.ravel())
    assert np.max(abs(H-H.T)) < 2.e-10
    c = solve((H+H.T)/2,rhs,assume_a='sym')
    M = LL.dgemm(1,LL.flatten(LL.scalar(g**2*weights)*Y),LL.flatten(Y),trans_b=True)
    gap = np.min(abs(2*eigvalsh((H+H.T)/2,M)))
    amps = np.zeros((5,n+1))
    spins = (0,1,1,2,2)
    i=0
    for r in range(n+1):
        for component,s in enumerate(spins):
            if r<s: continue
            norm = (1.5 if not s else 2)*2*factorial(r+s)/((2*r+1)*factorial(r-s))
            amps[component,r] = c[i]/np.sqrt(norm)
            i+=1
    return [Legendre(row).deriv(s) for row,s in zip(amps,spins)],gap


def first_jet(bg,coeff,x0):
    """Section components in the same orthonormal frame as transverse.py."""
    def jet(p):
        return Jet(*(p.deriv(i)(x0)/factorial(i) for i in range(5)))
    x = Jet(x0,1)
    g,b,p = (jet(bg[k]) for k in ('G','B','P'))
    q = 1-x*x
    A = q*b/g
    u,j = A**.5,p**.5
    a = u*p.der()/(2*p)
    v = u.der()-a
    t = np.sqrt(bg['K'])/(2*g*p)
    omega = (np.sqrt(bg['K'])/(g*p*p)).integ()
    # The x-dependent frame is smooth away from the poles.
    z = Jet(0)
    def skew(x,y,z):
        return [[0,-x,-y],[x,0,-z],[y,z,0]]
    conn = (skew(0,0,-t),skew(v,t,0),skew(t,a,0))
    h = [-u*g.der()/g,z,j/g]
    f = p/g**2-1/g
    Y,V,W,D,E = [jet(c)*q**(s/2) for c,s in zip(coeff,(0,1,1,2,2))]
    k = [[1/3-Y/2+D,E,V],[E,1/3-Y/2-D,W],[V,W,1/3+Y]]
    I = range(3)
    def dot(y,z):
        return sum(a*b for a,b in zip(y,z))
    def cov(w,i,j):
        return (u*w[j].der() if i==0 else 0)+dot(conn[i][j],w)
    def div_k(i):
        return u*k[0][i].der()+sum(dot(conn[b][b],k[i])+dot(conn[b][i],k[b]) for b in I)
    div = [div_k(i) for i in I]
    kh = [dot(row,h) for row in k]
    h1 = [(kh[i]-div[i])/2-h[i]/4 for i in I]
    f1 = (dot(h,h1)-sum(cov(h1,i,i) for i in I)/3-dot(kh,h)/3+dot(h,div)/6
          +sum(cov(h,i,m)*k[i][m] for i in I for m in I)/6-f/6+dot(h,h)/12)
    frame = [[1/u,z,z],[z,z,u/j],[z,j,j*omega]]
    def lower(h):
        return [sum(frame[a][i]*h[a] for a in I) for i in I]
    def tensor(K):
        return [[sum(frame[a][i]*K[a][b]*frame[b][m] for a in I for b in I)
                 for i in I] for m in I]
    def metric(Q,h,F,power):
        # Value, first and second derivatives at rho=1.
        val = [np.zeros((5,)*(l+2)) for l in range(3)]
        def set_entry(i,j,w,k):
            a,b,c = w.v[:3].real
            for i,j in ((i,j),(j,i)):
                val[0][i,j] = a
                val[1][1,i,j] = k*a
                val[1][2,i,j] = b
                val[2][1,1,i,j] = k*(k-1)*a
                val[2][1,2,i,j] = val[2][2,1,i,j] = k*b
                val[2][2,2,i,j] = 2*c
        if not power: set_entry(0,1,Jet(1),0)
        set_entry(0,0,F,power+2)
        for i,w in enumerate(lower(h)):
            set_entry(0,2+i,w,power+1)
        for i,row in enumerate(tensor(Q)):
            for l,w in enumerate(row): set_entry(2+i,2+l,w,power)
        return val
    identity = [[Jet(int(i==j)) for i in I] for j in I]
    back = metric(identity,h,f,0)
    pert = metric(k,h1,f1,1)
    Ek = np.max(abs(curvature(back,pert)[-1]))
    read = lambda j:j.v[0].real
    K = np.array([[read(y) for y in row] for row in k])
    assert abs(K.trace()-1)<1.e-13
    return K,np.array(list(map(read,h1))),read(f1),Ek


def expansion_range(bg,coeff):
    """Sample the quadratic coefficient of theta_n at b=0 (see local.md)."""
    xs = np.cos((np.arange(64)+.5)*np.pi/64)
    flux = []
    for x in xs:
        k,h,_,_ = first_jet(bg,coeff,x)
        g,b,p = (bg[m](x) for m in ('G','B','P'))
        u = ((1-x*x)*b/g)**.5
        flux.append(u*(g*g*h[0]-g*k[0,2]*p**.5))
    fit = Chebyshev.fit(xs,flux,35,domain=[-1,1])
    x = np.linspace(-1,1,501)
    quadratic = bg['G'](x)/4-fit.deriv()(x)
    return quadratic.min(),quadratic.max()


def run():
    fields_out = []
    for tau in (0,-6,4):
        bg = fields(tau)
        for degree in (16,24,32,40):
            coeff,gap = solve_first(bg,degree)
            values = []
            for x in np.linspace(-.9,.9,19):
                k,h,f,res = first_jet(bg,coeff,x)
                values.append(res)
                if tau==0: assert abs(k[2,2]+7/17)<1.e-11
                if degree==40 and tau:
                    fields_out.append([tau,x,*k[np.triu_indices(3)],*h,f,res])
            print(tau,degree,'gap at 2',gap,'max full Einstein residual',max(values))
            if degree>=32:
                lo,hi = expansion_range(bg,coeff)
                print("sampled quadratic expansion coefficient",lo,hi)
                assert lo>0.04
            if degree==40: assert max(values)<1.e-7
    with (HERE/'local.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['tau','x','k00','k01','k02','k11','k12','k22','h1_0','h1_1','h1_2','F1','residual'])
        out.writerows(fields_out)


if __name__=='__main__':
    run()
