"""Independent numerical test of both fixed Arb trial tensors.

Project each into the complex Jacobi basis and form its Rayleigh quotient
with the unmodified Fourier operator. No interval operations are used for
the projection, so this serves only as a consistency test.
"""
import numpy as np
from scipy.special import roots_legendre
from numpy.polynomial.polynomial import polyval
from audit_bound import WITNESS, bound as negative_bound
from weyl_bound import TRIAL, bound as positive_bound
from backgrounds import HERE,load
from fourier import tensors,radial,assemble


def quotient(a,degree=30):
    x,w = roots_legendre(112)
    s = np.sqrt(1-x*x)
    if a==2:
        bg = load('n1_4_N80',HERE/'fourier_profiles.json')
        c = [polyval(x,r)+1j*polyval(x,i) for r,i in TRIAL]
        modes = np.column_stack(c)*(1-x[:,None])**((a+np.arange(-2,3))/2) * (
            1+x[:,None])**((a-np.arange(-2,3))/2)
    else:
        bg = load('n1_-6_N64',HERE/'audit_profiles.json')
        A,C,E,H,J = (polyval(x,row) for row in WITNESS)
        # Reflect both angles to convert k, and swap horizontal and fibre.
        Y = np.array([[-A+s*s*H, -s*s*J, -s*C],
                      [-s*s*J,-A-s*s*H,s*E],
                      [-s*C,s*E,2*A]])
        modes = np.einsum('ijq,sij->qs',Y,tensors().conj())
    basis,_ = radial(x,a,-a,degree)
    v = np.einsum('q,qsi,qs->si',w*bg['G'](x),basis,modes).ravel()
    M,kappa = assemble(bg,a,-a,degree,112)
    assert abs(kappa)<1.e-13
    return (np.einsum('i,ij,j',v.conj(),M,v)/np.vdot(v,v)).real


if __name__=='__main__':
    for a,method in ((0,negative_bound),(2,positive_bound)):
        value = quotient(a)
        central = method(tube='0')[2]
        print((a,-a),'projected quotient',value,'Arb on the central polynomial',central)
        assert abs(float(central.mid())-value)<1.e-8 and value < -.25
