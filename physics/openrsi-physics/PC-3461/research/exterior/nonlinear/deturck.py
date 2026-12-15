"""Stationary biaxial Einstein-DeTurck equations on a compact radial strip.

Coordinates along the orbits are t, psi, phi. Base coordinates are
log(x-s), mu. The supplied independent jets are in that base, even
though the grid uses z=1-s/x. Unit AdS radius. See README.md.
"""
import numpy as np
from axes import horizon, _source

# a, B, c, n, b, d, H, w, v. Parity under mu,phi -> -mu,-phi.
PARITY = np.array([1,1,-1,1,1,1,-1,1,-1])


def size(tau):
    m = _source()[tau][1]['m']
    return m/(1-3*m)


def inner(tau,mu,s):
    h = horizon(tau,mu)
    q = 1-mu**2
    a = np.log(h['Gamma']*(4+12*s)/s)
    j = np.log(4*h['E']/s)
    k = np.sqrt((1+2*s)/(4*(1+s)))/(1+3*s)
    # k_Kerr = W'_H / sqrt((N0^2/y^2)/A0) where y=x-s.
    return np.stack([a,j,0*mu,a,np.log(h['b']/(2*s*(1+s))),
                     np.log(h['F']/h['E'])/q,(h['C']-mu/2)/q,
                     0*mu+h['k']/k-1,0*mu],axis=-1)


class Jet:
    """Scalar with two derivatives and three symmetric Hessian entries."""
    __slots__ = ('q',)
    def __init__(self,*q):
        self.q = q
    def __neg__(self):
        return Jet(*(-a for a in self.q))
    def __add__(self,other):
        if isinstance(other,Jet):
            return Jet(*(a+b for a,b in zip(self.q,other.q)))
        return Jet(self.q[0]+other,*self.q[1:])
    __radd__ = __add__
    def __sub__(self,other):
        return self+(-other)
    def __rsub__(self,other):
        return (-self)+other
    def __mul__(self,other):
        if not isinstance(other,Jet):
            return Jet(*(a*other for a in self.q))
        a,b,c,d,e,f = self.q
        A,B,C,D,E,F = other.q
        return Jet(a*A,a*B+b*A,a*C+c*A,
                   a*D+2*b*B+d*A,a*E+b*C+c*B+e*A,a*F+2*c*C+f*A)
    __rmul__ = __mul__
    def chain(self,v,v1,v2):
        a,b,c,d,e,f = self.q
        return Jet(v,b*v1,c*v1,d*v1+b*b*v2,e*v1+b*c*v2,f*v1+c*c*v2)
    def inv(self):
        v = 1/self.q[0]
        return self.chain(v,-v*v,2*v*v*v)
    def exp(self):
        v = np.exp(self.q[0])
        return self.chain(v,v,v)
    def __truediv__(self,other):
        return self*(other.inv() if isinstance(other,Jet) else 1/other)


def matrix(A):
    m = np.stack([np.stack([a.q[i] for row in A for a in row],axis=-1)
                  for i in range(6)],axis=1)
    m = m.reshape(len(m),6,len(A),len(A))
    return m[:,0],m[:,1:3],m[:,[3,4,4,5]].reshape(len(m),2,2,len(A),len(A))


def metric(s,z,mu,fields):
    """All arrays use a single flattened point index. fields is (n,6,9)."""
    y = s*z/(1-z)
    zero = np.zeros_like(z)
    Y = Jet(y,y,zero,y,zero,zero)
    U = Jet(mu,zero,np.ones_like(z),zero,zero,zero)
    q = 1-U*U
    x = Y+s
    d = s*s*(1+2*s)
    a,j,c,n,b,l,H,w,v = [Jet(*vals.T) for vals in fields.transpose(2,0,1)]
    A0 = x/(4*(Y+1+3*s))
    A = A0*a.exp()
    C = A0*c
    B = x/4*j.exp()
    N2 = Y*Y*(Y+1+3*s)/(x*x+d)*n.exp()
    b = (x+x.inv()*d)*b.exp()
    F = B*(q*l).exp()
    H = U/2+q*H
    W0 = Y*(x+s)/(x*x+d)*np.sqrt((1+2*s)/(2*s))
    W = W0*(w+1)
    V = W0*v
    T = W+H*V
    G = matrix([[-N2+b*T*T+F*q*V*V, b*T,b*H*T+F*q*V],
                [b*T, b,b*H],[b*H*T+F*q*V,b*H,b*H*H+F*q]])
    h = matrix([[A,C],[C,B/q]])
    vals = [a.q[0] for a in (A0,A,B,q,N2,b,F,H,W0,W,V)]
    return G,h,vals


def inv2(h):
    a,b,c = h[:,0,0],h[:,1,1],h[:,0,1]
    t = 1/(a*b-c*c)
    return np.stack([b*t,-c*t,-c*t,a*t],axis=1).reshape(-1,2,2)


def christoffel(h):
    """Connection, derivative and contravariant base metric."""
    m,dm,ddm = h
    I = inv2(m)
    dI = -I[:,None] @ dm @ I[:,None]
    low = (dm+dm.swapaxes(1,2)-dm.transpose(0,2,3,1))*.5
    dl = (ddm+ddm.swapaxes(2,3)-ddm.transpose(0,1,3,4,2))*.5
    # Coefficients stored as Gamma_ij^k.
    E = np.einsum
    g = E('pija,pak->pijk',low,I)
    dg = E('prija,pak->prijk',dl,I)+E('pija,prak->prijk',low,dI)
    return I,dI,g,dg


def reference(s,z,u,f):
    G,h,_ = metric(s,z,u,f)
    I,dI,g,dg = christoffel(h)
    return I,dI,g,dg,G[1],G[2]


def residual(s,z,u,f,ref,diagnostics=False):
    (G,dG,ddG),base,v = metric(s,z,u,f)
    h,dh,ddh = base
    A0,A,B,q,N2,b,F,H,W0,W,V = v
    I,dI,g,dg = christoffel(base)
    Ib,dIb,gb,dgb,dGb,ddGb = ref
    E = np.einsum
    Gi = np.linalg.inv(G)
    J = Gi[:,None] @ dG
    t = E('pab,piba->pi',Gi,dGb)*.5
    dt = (E('pab,priba->pri',Gi,ddGb)
          -E('prab,piba->pri',J@Gi[:,None],dGb))*.5
    Z = E('pij,pijk->pk',I,g-gb)+E('pki,pi->pk',Ib,t)
    dZ = (E('prij,pijk->prk',dI,g-gb)+E('pij,prijk->prk',I,dg-dgb)
          +E('prki,pi->prk',dIb,t)+E('pki,pri->prk',Ib,dt))
    eg = (4*G + .5*E('pk,pkab->pab',E('pij,pijk->pk',I,g)-Z,dG)
          -.5*E('pij,pijab->pab',I,ddG-dG[:,:,None]@J[:,None]))
    K = (ddh[:,0,1,0,1]-.5*(ddh[:,0,0,1,1]+ddh[:,1,1,0,0])
         +E('pi,pij,pj->p',g[:,0,1],h,g[:,0,1])
         -E('pi,pij,pj->p',g[:,0,0],h,g[:,1,1]))/(h[:,0,0]*h[:,1,1]-h[:,0,1]**2)
    R = dZ@h
    eh = ((K+4)[:,None,None]*h-E('piab,pjba->pij',J,J)*.25
          -.5*(R+R.swapaxes(1,2)+E('pk,pkij->pij',Z,dh)))
    eta = np.zeros_like(G)
    eta[:,0,0]=eta[:,1,1]=eta[:,2,2]=1
    eta[:,1,0],eta[:,2,0],eta[:,1,2]=-W,-V,-H
    e = eta.swapaxes(1,2)@eg@eta
    ej = eh[:,1,1]*q/B
    ev = e[:,0,2]/(q*F)
    out = np.stack([eh[:,0,0]/A,ej,eh[:,0,1]/A0,-e[:,0,0]/N2,
                    e[:,1,1]/b,(e[:,2,2]/(F*q)-ej)/q,e[:,1,2]/(b*q),
                    (e[:,0,1]/b-H*ev)/W0, ev/W0],axis=-1)
    if diagnostics:
        xi = Z-E('pij,pjaa->pi',I,J)*.5
        return out,xi,eh,eg
    return out,I
