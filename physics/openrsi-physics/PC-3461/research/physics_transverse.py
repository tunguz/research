"""Li–Lucietti transverse equation (22) on a Berger section, trace-free part."""
import sympy as S
A,B,C,D,E,lam,c,H,w,Y,Z,Sig = S.symbols('A B C D E l c H w Y Z Sig')
def deriv(f):
    return S.expand(-(1+w*w)*f.diff(w)+Z*f.diff(Y)-(w*Z+lam*Y)*f.diff(Z))
def sym(X):
    return (X+X.T)/2

def operator():
    # e^1=dtheta, e^2=sin(theta)dphi, e^3=c(dpsi+cos(theta)dphi).
    # Y'' + w Y' + l Y=0, Z=Y', w=cot(theta).
    t = -w*Z-lam*Y/2
    k = S.Matrix([[(Sig-A)*Y/2+D*t,E*t,B*Z],
                  [E*t,(Sig-A)*Y/2-D*t,C*Z],
                  [B*Z,C*Z,A*Y]])
    h = S.Matrix([0,0,H])
    omega = [S.Matrix([[0,0,0],[0,0,-c/2],[0,c/2,0]]),
             S.Matrix([[0,-w,c/2],[w,0,0],[-c/2,0,0]]),
             S.Matrix([[0,c/2,0],[-c/2,0,0],[0,0,0]])]
    def cov(M,i):
        derivative = M.applyfunc(deriv) if i==0 else S.zeros(3)
        return derivative+omega[i]*M-M*omega[i]
    dk = [cov(k,i) for i in range(3)]
    lap = sum((cov(dk[i],i) for i in range(3)), S.zeros(3))+w*dk[0]
    div = sum((dk[i][:,i] for i in range(3)),S.zeros(3,1))
    dh = S.Matrix([(g*h).T for g in omega])
    ric = S.diag(1-c*c/2,1-c*c/2,c*c/2)
    # In three dimensions the sectional curvatures K_12, K_13, K_23
    # determine the action of curvature on symmetric two-tensors.
    sect = S.Matrix([[0,1-3*c*c/4,c*c/4],[1-3*c*c/4,0,c*c/4],[c*c/4,c*c/4,0]])
    Rk = S.diag(*(sect*k.diagonal().T))-sect.multiply_elementwise(k)
    L = -lap/2+sym(ric*k)-Rk
    Dkh = S.Matrix([(dk[i]*h).T for i in range(3)])
    T = L+3*H*dk[2]/2-sym(Dkh)+sym(h*div.T)-H**2*k/2+Sig*Y*h*h.T/2+sym((dh-dh.T)*k)
    grad = S.Matrix([Z,0,0])
    hess = S.Matrix([[-w*Z-lam*Y,0,0],[0,w*Z,-c*Z/2],[0,-c*Z/2,0]])
    T += Sig*(hess/2-3*sym(h*grad.T)/2)
    T = T.applyfunc(S.expand)
    assert T.trace().expand()==0
    gauge = {Sig:-lam,A:0,B:-H/2,C:-c/2,D:1,E:0}
    assert (k.subs(gauge)-hess+sym(h*grad.T)).applyfunc(S.expand)==S.zeros(3)
    assert T.subs(gauge).applyfunc(lambda f:S.rem(f,H**2-2*c**2+2,H))==S.zeros(3)
    S0 = T.subs({Sig:0,w:0,Y:1,Z:1})
    V = S.Matrix([S0[2,2],S0[0,2],S0[1,2],-(S0[0,0]-S0[1,1])/lam,-2*S0[0,1]/lam])
    M = V.jacobian([A,B,C,D,E]).applyfunc(S.cancel)
    a,b,u,d,e = list(M*S.Matrix([A,B,C,D,E]))
    rebuilt = S.Matrix([[-a*Y/2+d*t,e*t,b*Z],[e*t,-a*Y/2-d*t,u*Z],[b*Z,u*Z,a*Y]])
    assert (T.subs(Sig,0)-rebuilt).applyfunc(S.expand)==S.zeros(3)
    # The trace-one homogeneous solution can also be read off directly.
    seed = T.subs({Z:0,lam:0,Y:1,Sig:1,A:(2-c**2)/(c**2+2)})
    assert seed.applyfunc(lambda f:S.rem(S.cancel(f*(c**2+2)),H**2-2*c**2+2,H))==S.zeros(3)
    print('Trace, pure gauge, harmonic invariance and constant mode checks passed.')
    return M
if __name__=='__main__':
    M = operator()
    t = c**2-1
    full = lam**2*(lam-6*t)*(lam**2-14*t*lam+21*t*t+3)/32
    for ell,k,target in ((0,1,(t+3)/2),(2,3,-7*(t-1)),(lam,5,full)):
        det = M[:k,:k].subs(lam,ell).det(method='domain-ge').expand()
        assert S.expand(det.subs(H**2,2*c**2-2)-target)==0
    # Only integer roots of the determinant can be spherical harmonics.
    resonances = []
    for n in range(50):
        u = S.Rational((n+1)*(n+6),10)
        seed_t = 1+2*u
        assert seed_t>1
        poly = S.Poly(full.subs(c**2,seed_t+1),lam)
        for root in poly.ground_roots():
            if root.is_integer and root >= 6 and S.sqrt(1+4*root).is_integer:
                rank = (S.sqrt(1+4*root)-1)/2
                assert rank.is_integer
                resonances.append((n, rank))
    assert resonances == [(49, 57)]
    print("No trace-free kernel for n = 0,...,48. First singular block at n=49, r=57.")
