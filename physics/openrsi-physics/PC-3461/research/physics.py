"""Horizon charges on two non-affine AdS slices. See physics.md for units.
Run python3 -B research/physics.py 32 48 > research/physics.csv
Uses the independent collocation code from review/ and only numpy, mpmath.
"""
import csv
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'review' / 'independent-2026-12-14'))
from branch_check import Solver, even_constraints, np, mp

mp.mp.dps = 80
sqrt = mp.sqrt

def kerr(m, z):
    """(Area, left spin, right spin) in scaled units, G=m+zx."""
    u = 1-3*m
    a = sqrt(2*m*(m*m-z*z)*(1-2*m))/(u*u-z*z)
    def spin(y):
        return a*sqrt((m-y)*(1-2*m)*(1-m+y)/(m+y))/(u+y)
    return a, spin(z), spin(-z)


def standard(m,z):
    """Independent test with the usual extremal Kerr–AdS5 formulas, L=1."""
    t = 1/m
    s = z/m
    r2 = (1-s*s)/(2*(t-2))
    u = [(1+y)/(2*(1+r2)) for y in (-s,s)]
    a,b = (sqrt(r2*(1/y-1)) for y in u)
    p,q = 1-a*a,1-b*b
    product = (r2+a*a)*(r2+b*b)
    mass2 = (1+r2)*product/r2
    # For positive slope, the larger rotation belongs to the right generator.
    return product/(sqrt(r2)*p*q), mass2*b/(p*q*q), mass2*a/(p*p*q)


def endpoint(Gm,Gp,Pm,Pp,qm,qp,K):
    """q_-, q_+ are the positive magnitudes of the two Q slopes."""
    U = (4-qm-qp)/6
    width = 4*(1-U)/sqrt(K)
    lm,lp = 2*Gm*sqrt(Pm)/qm, 2*Gp*sqrt(Pp)/qp
    a = lm*lp*width/2
    return a, a*lm*width*(qm+2*U)/4, a*lp*width*(qp+2*U)/4


@lru_cache(maxsize=2)
def chebyshev_integrals(n):
    """Maps node values to coefficients, then coefficients to nodal primitives."""
    T = np.array([[mp.cos(mp.pi*j*k/n) for k in range(n+2)]
                  for j in range(n+1)],dtype=object)
    coeff = T[:,:n+1].T.copy()*mp.mpf(2)/n
    coeff[[0,-1],:] /= 2
    coeff[:,[0,-1]] /= 2
    primitive = np.empty_like(coeff)
    primitive[:,0] = T[:,1]
    primitive[:,1] = T[:,2]/4
    for k in range(2,n+1):
        primitive[:,k] = T[:,k+1]/(2*k+2)-T[:,k-1]/(2*k-2)
    return coeff, primitive-primitive[-1,:]


def quadrature(G,P,Q1,K):
    """Independent of angular-equation integration. Integrate omega and h(v_i)."""
    coeff,primitive = chebyshev_integrals(len(G)-1)
    omega = primitive.dot(coeff.dot(sqrt(K)/(G*P**2)))
    lm,lp = 2*G[-1]*sqrt(P[-1])/Q1[-1], -2*G[0]*sqrt(P[0])/Q1[0]
    area = lm*lp*omega[0]/2
    def spin(integrand):
        return area*primitive[0].dot(coeff.dot(integrand))/4
    return area,spin(lm*P/G*omega),spin(lp*P/G*(omega[0]-omega))


def audit_kerr():
    for m,z in [(mp.mpf(3)/14,mp.mpf(0)),(mp.mpf('.22'),mp.mpf('.11')),
                (mp.mpf('.28'),mp.mpf('-.14'))]:
        K = 8*m*(m*m-z*z)*(1-2*m)*((1-m)**2-z*z)
        values = endpoint(m-z,m+z,2*m*(1-m-z),2*m*(1-m+z),
                          2*(1-3*m+z),2*(1-3*m-z),K)
        for check in (kerr(m,z),standard(m,z)):
            assert max(abs(x/y-1) for x,y in zip(values,check)) < mp.mpf('1e-65')


def compute(s,n,amplitude):
    x,i = s.x,s.mid
    if n == 0:
        def conditions(G):
            a,b = s.D1[i,:], s.D3[i,:].copy()
            b[i] -= amplitude
            return np.array([a.dot(G),b.dot(G)],dtype=object), np.vstack([a,b])
        m = mp.mpf(3)/14
        guess = m+amplitude*x**3/28
    else:
        m = mp.mpf(7)/26
        conditions = even_constraints(s,amplitude)
        guess = m*(1+amplitude*x**4/24)
    G,_ = s.solve(guess,conditions,maxit=14,tol=mp.mpf('1e-53'))
    d = s.diagnostics(G)
    P,Q,Q1,K = [d[key] for key in ('P','Q','Q1','K')]
    assert min(G)>0 and min(P)>0 and min(Q[1:-1])>0 and Q1[-1]>0>Q1[0] and min(K)>0
    assert sum(a*b<0 for a,b in zip(d['G3'],d['G3'][1:])) <= n
    if n:
        assert d['G3'][0]*d['G3'][-1]<0
    a,jl,jr = endpoint(G[-1],G[0],P[-1],P[0],Q1[-1],-Q1[0],K[i])
    quad = quadrature(G,P,Q1,K[i])
    agreement = max(abs(x/y-1) for x,y in zip(quad,(a,jl,jr)))
    def fn(u,v):
        _,left,right = kerr(u,v)
        return left-jl,right-jr
    u,v = mp.findroot(fn,(m,mp.mpf(0)))
    assert 0 <= abs(v) < u and 3*u+abs(v)<1
    ak,k1,k2 = standard(u,v)
    assert max(abs(k1-jl),abs(k2-jr))<mp.mpf('1e-60')
    e = max(abs(y) for y in d['E'])
    dk = max(abs(y-K[i]) for y in K)
    assert max(e,dk,agreement)<mp.mpf('1e-8')
    return [K[i],a,jl,jr,u,v,ak,a/ak-1,e,dk,agreement]


if __name__ == '__main__':
    audit_kerr()
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('N,order,amplitude,K,area,j_left,j_right,m_kerr,z_kerr,area_kerr,relative_excess,max_abs_E,max_K_drift,max_quad_discrepancy'.split(','))
    for arg in sys.argv[1:] or ['32','48']:
        s = Solver(int(arg))
        for n,samples in [(0,['.0001','.1','1','2']), (1,['-.6','-.1','.1','.6','1.372583029644867'])]:
            for amp in samples:
                row = compute(s,n,mp.mpf(amp))
                out.writerow([arg,n,amp]+[mp.nstr(y,20) for y in row])
                sys.stdout.flush()
