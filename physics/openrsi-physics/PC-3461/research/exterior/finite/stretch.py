"""Optional power mesh for the logarithms near the conformal boundary."""
import numpy as np
from scipy.linalg import inv
import solve

original = solve.transform


def power_grid(n, depth, power):
    return np.exp(-depth*np.cos(np.pi*np.arange(n+1)/(2*n))**(2*power))


def transform(z,u,rz,ru,p):
    if z[0] <= 0 or len(z)<3:
        return original(z,u,rz,ru,p)
    n = len(z)-1
    d = -np.log(z[0])
    k = int(round(np.log(-np.log(z[n//2])/d)/np.log(np.cos(np.pi*(n//2)/(2*n))**2)))
    if k not in (2,3,4) or not np.allclose(z,power_grid(n,d,k),atol=1e-13,rtol=0):
        return original(z,u,rz,ru,p)
    # x=1-2v, log z = -d v**k.  Use exact v at collocation points.
    v0=np.cos(np.pi*np.arange(n+1)/(2*n))**2
    v=(-np.log(rz)/d)**(1/k)
    for node,r in zip(v0,z):
        v[rz==r]=node
    A = np.einsum('aij,jk->aik',solve.basis(1-2*v,n+1,span=-2),
                  inv(solve.basis(1-2*v0,n+1)[0]))
    F = -(1-rz)/(d*k*np.maximum(v,1.e-30)**(k-1))
    Fp = -rz-(k-1)*F/np.maximum(v,1.e-30)
    A[2] = A[2]*F[:,None]**2+A[1]*(F*Fp)[:,None]
    A[1] *= F[:,None]
    B = np.einsum('aij,jk->aik',solve.basis(ru,len(u),p),inv(solve.basis(u,len(u),p)[0]))
    return A,B


def install():
    """Use the new chain rule only on the new meshes in this process."""
    solve.transform=transform


def remesh(prob,power):
    from solve import mesh
    install()
    prob.power=power
    prob.z=power_grid(prob.n,prob.depth,power)
    prob.zz,prob.uu=mesh(prob.z[prob.part],prob.u)
    for p in (1,-1):
        a,b=transform(prob.z,prob.u,prob.z[prob.part],prob.u,p)
        a=a[:,:,prob.part].copy()
        a[0]=np.eye(prob.n)
        b[0]=np.eye(prob.m)
        prob.operators[p]=np.stack([np.kron(a[i],b[j]) for i,j in
                                  [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]])
    prob.initial=prob.initial[0]*((1-prob.z[:,None,None])/(1-prob.z[0]))**3
