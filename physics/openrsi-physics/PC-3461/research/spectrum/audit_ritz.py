"""Independent weak-form check of the invariant gravitational angular spectrum.

Uses Gauss quadrature of the Durkee-Reall quadratic form on regular trial
tensors in a moving orthonormal frame. See audit.md for conventions.
"""
import math
import numpy as np
from scipy import linalg, special
from numpy.polynomial import Chebyshev


def homogeneous(X):
    m = X/(1+3*X)
    return dict(G=Chebyshev([m]), B=Chebyshev([1-3*m]),
                P=Chebyshev([2*m*(1-m)]), K=8*m**3*(1-m)**2*(1-2*m))


def geometry(data, x):
    G,B,P = (data[name](x) for name in ('G','B','P'))
    K = data['K']
    g,b,p = (data[name].deriv()(x) for name in ('G','B','P'))
    G2 = data['G'].deriv(2)(x)
    assert min(G.min(),B.min(),P.min(),K)>0
    # Orthogonal coframe dx/u, sqrt(P)*eta, u/sqrt(P)*dphi^2.
    rho = (1-x*x)*B/G
    u = np.sqrt(rho)
    u1 = ((1-x*x)*b-2*x*B-rho*g)/(2*u*G)
    A = u*p/(2*P)
    F = np.sqrt(K)/(2*G*P)
    C = u1-A
    O = np.zeros((3,len(x),3,3))
    O[0,:,2,1] = F
    O[1,:,1,0] = A
    O[1,:,2,0] = F
    O[2,:,1,0] = F
    O[2,:,2,0] = C
    O -= O.swapaxes(-1,-2).copy()
    # Ric from the horizon equation.
    h = np.stack([-u*g/G, np.sqrt(P)/G, np.zeros_like(x)], axis=-1)
    dh = np.einsum('iqab,qb->qia',O,h)
    dh[:,0,0] += -u*u1*g/G-rho*(G2/G-g*g/G**2)
    dh[:,0,1] += u*h[:,1]*(p/(2*P)-g/G)
    Ric = np.einsum('qa,qb->qab',h,h)/2-(dh+dh.swapaxes(-1,-2))/2-np.eye(3)
    W = G[:,None]*h
    return G,P,u,O,W,Ric


def basis(N,x):
    # Legendre and associated Legendre functions of orders 0,1,2
    # with the endpoint powers required by smooth tensor fields.
    pieces = [(0,np.diag([-1.,2.,-1.])),(1,[(0,1)]),(1,[(1,2)]),
              (2,np.diag([1.,0.,-1.])),(2,[(0,2)])]
    values, derivs, modes = [], [], []
    for l in range(N+1):
        for m,tensor in pieces:
            if m>l:
                continue
            if type(tensor) is list:
                i,j=tensor[0]
                tensor=np.zeros((3,3))
                tensor[i,j]=tensor[j,i]=1.
            t = special.lpmv(m,l,x)
            t1 = (l*x*t-(l+m)*special.lpmv(m,l-1,x))/(x*x-1) if l>m else -m*x*t/(1-x*x)
            norm = math.sqrt((2*l+1)/2*math.factorial(l-m)/math.factorial(l+m))
            E = tensor*norm/np.linalg.norm(tensor)
            values.append(t[:,None,None]*E)
            derivs.append(t1[:,None,None]*E)
            modes.append(l)
    return np.array(values),np.array(derivs),np.array(modes)


def matrices(data,N,nq=None):
    x,w = special.roots_legendre(nq or 2*N+30)
    G,P,u,O,W,Ric = geometry(data,x)
    Y,Yx,modes = basis(N,x)
    # Pair two tensor families with arbitrary quadrature weights.
    def dot(left,right,weights):
        size = len(left)
        shape = (1,len(x)) + (1,)*(left.ndim-2)
        # Some Apple Accelerate builds leave exception flags set on return.
        with np.errstate(over='ignore', divide='ignore', invalid='ignore'):
            product = left.reshape(size,-1) @ (right*weights.reshape(shape)).reshape(size,-1).T
        assert np.all(np.isfinite(product))
        return product
    mass = w*G**2
    metric = dot(Y,Y,mass)
    alpha = 6-4*P/G+2*G+G*np.trace(Ric,axis1=1,axis2=2)
    energy = dot(Y,Y,mass*alpha)+dot(Y,Ric@Y,6*G*mass)
    YW = np.einsum('nqij,qj->nqi',Y,W)
    for i in range(3):
        D = O[i]@Y-Y@O[i]
        if i==0:
            D += Yx*u[None,:,None,None]
        energy += dot(D,D,G*mass)
        DW = np.einsum('nqij,qj->nqi',D,W)
        energy += 2*(dot(YW,D[:,:,:,i],mass)-dot(Y[:,:,:,i],DW,mass))
    return (energy+energy.T)/2, metric, modes


def expected(l,X):
    S = 4*l*(l+1)
    D,d = S-8,4+6*X
    F,H = S+24+32*X,S+16+24*X
    if l==0:
        return np.array([F])
    M = [[F,np.sqrt(12*S*d),0.],[np.sqrt(12*S*d),H,np.sqrt(4*D*d)],[0.,np.sqrt(4*D*d),D]]
    if l==1:
        return np.sort(np.r_[np.linalg.eigvalsh(np.array(M)[:2,:2]),H])
    return np.sort(np.r_[np.linalg.eigvalsh(M),np.linalg.eigvalsh(np.array(M)[1:,1:])])


def test_homogeneous():
    for X in [.6,1.4]:
        E,H,J = matrices(homogeneous(X),6)
        assert np.max(np.abs(E[J[:,None]!=J[None,:]])) / np.max(H) < 1e-10
        for l in range(7):
            mask = J==l
            real=linalg.eigvalsh(E[mask][:,mask],H[mask][:,mask])
            np.testing.assert_allclose(real,expected(l,X)/(4+12*X),rtol=0,atol=1e-10)


def scan():
    import csv, json
    from pathlib import Path
    from backgrounds import load, kerr
    here = Path(__file__).resolve().parent
    path = here/'audit_profiles.json'
    def eig(data,L,nq=None):
        E,H,_ = matrices(data,L,nq)
        return linalg.eigvalsh(E,H)[:4]
    rows = []
    for name in json.loads(path.read_text()):
        data = load(name,path)
        v = eig(data,22)
        k = eig(kerr(data['m'],data['z']),22)
        delta = np.max(np.abs(v-eig(data,16)))
        quad = np.max(np.abs(v-eig(data,22,112)))
        rows.append([data['tau'],data['N'],name,data['K'],data['m'],*v,*k,delta,quad])
        if name in ('n1_-6_N64','n1_-5.63180_N64','n1_-5.63182_N64'):
            print(name, 'lowest', v[0], 'matched Kerr', k[0])
    print('largest changes for angular truncation and quadrature',
          max(row[-2] for row in rows),max(row[-1] for row in rows))
    with (here/'audit.csv').open('w',newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(['tau','N','name','K','matched_m','lambda1','lambda2','lambda3','lambda4',
                    'kerr1','kerr2','kerr3','kerr4','max_delta_L16_22','max_delta_q74_112'])
        w.writerows(sorted(rows, key=lambda row:(-row[0],row[1])))


if __name__ == '__main__':
    test_homogeneous()
    scan()
