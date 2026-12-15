"""Polynomial identity tests for the local reconstruction in hertz.md.

No numerical ODE data or eigenvalues enter. Run with python3 -B hertz_check.py.
The tests check algebra in the proof, not existence or regularity theorems.
"""
from sympy import I, Function, symbols, diff, expand, exp, simplify, conjugate


def zero(z):
    z = expand(z)
    if z != 0 and simplify(z) != 0:
        raise ArithmeticError(z)


def radial():
    r,v,p,s,lam = symbols('r v p s lambda',real=True)
    f = Function('f')(r,v)

    def c(d):
        return lam+s*s-d*(d-1)+(1-2*d)*I*s

    def B(d,y):
        return 2*diff(y,v)+r**2*diff(y,r)+2*(1-d-I*s)*r*y

    def L(d,y):
        return (2*diff(y,v,r)+r**2*diff(y,r,2)
                +2*(1-d-I*s)*r*diff(y,r)-c(d)*y)

    for d in range(1,5):
        zero(diff(B(d,f),r)-L(d-1,f)-c(d)*f)
        zero(B(d,diff(f,r))-L(d,f)-c(d)*f)
    a,b = (Function(name)(v) for name in ('a','b'))
    zero(L(0,a+r*b)-2*diff(b,v)+conjugate(c(1))*a+r*conjugate(c(2))*b)
    # Ingoing power law and the neutral static-patch Hertz equation.
    z = symbols('z')
    P = p*(p+1)-2*I*s*p-c(0)
    zero(P.subs(p,z+I*s)-z*(z+1)+lam)
    T = symbols('T')
    psi = Function('psi')(r,T)
    def dr(y):
        return diff(y,r)-diff(y,T)/r**2
    J = r**2*psi
    eq = 2*diff(dr(J),T)+r**2*dr(dr(J))-2*r*dr(J)+(2-lam)*J
    zero(eq-r**2*(-diff(psi,T,2)/r**2+diff(r**2*diff(psi,r),r)
                   +4*diff(psi,T)/r-lam*psi))
    # Outgoing u=v+2/r and phase r^{2 i s}. Here T temporarily denotes u.
    def outgoing(d,y):
        return 2*diff(y,T)+r**2*(diff(y,r)-2*diff(y,T)/r**2
                                 +2*I*s*y/r)+2*(1-d-I*s)*r*y
    zero(outgoing(1,psi)-r**2*diff(psi,r))
    zero(outgoing(2,outgoing(1,psi))-r**4*diff(psi,r,2))
    print('PASS  KG ladders, affine gauge obstruction, powers and Hertz equation')


def constraint_conversion():
    # K, dG and G div Y contracted into Y, C, Z and W in the proof.
    r,G,f,F,J = symbols('r G f F J')
    KC,dC,KD,dD,divZ,divW = symbols('KC dC KD dD divZ divW')
    KZ,dZ = KC+G*KD,dC+G*dD
    KW,dW = KC-dC,dC-symbols('ggY')
    # D(GF)=(F-rf)dG, D(G^2 J)=G(2J-rF)dG in the rho chart.
    # First constraint in generic component i.
    C,grad,div = symbols('C grad div')
    A = r*f*(C-grad)-F*(C-grad)-(F-r*f)*grad-G*F*div
    zero(A-r*f*C+F*(C+G*div))
    # The divergence argument rho h.I - div P - 3h.P in the vv term.
    arg = r*F*(C-grad)-G*J*div-(2*J-r*F)*grad-3*J*(C-grad)
    zero(arg-r*F*C+J*(C+(C+G*div)+(C-grad)))
    # Div of G[rF C - J(C+Z+W)], using div C=K.div Y.
    darg = (G*r*F*KD-r*r*f*dC
            -G*J*(KD+divZ+divW)-(J-r*F)*(dC+dZ+dW))
    N = (r*(r*f*(KC-dC)-F*(KZ-dZ))+(J-r*F)*(KW-dW)-darg)
    M = KZ+dZ+G*divZ+G*divW
    zero(N-r*r*f*KC+2*r*F*KZ-J*M)
    print('PASS  Gaussian radial constraints to ingoing metric components')


def connection_products():
    # Exact contractions at an arbitrary normal frame point of gamma.
    # Positions 0,1 mean v,rho. Entries not participating at first order
    # in the targeted quadratic Christoffel products can be omitted.
    n = 3
    idx = range(n)
    r = symbols('rho')
    h = symbols('h0:3')
    A = symbols('Ap0:3')
    dh = [[symbols('dh%d%d'%(i,j)) for j in idx] for i in idx]
    H = [[symbols('Hp%d%d'%(min(i,j),max(i,j))) for j in idx] for i in idx]
    HH = [sum(h[k]*H[i][k] for k in idx) for i in idx]
    ga,dga = {},{}
    def put(t,a,b,c,y):
        t[a,b,c] = t[a,c,b] = y
    for i in idx:
        u = i+2
        put(ga,0,u,0,-h[i]/2)
        put(dga,0,u,0,-A[i]/2)
        put(ga,1,u,1,h[i]/2)
        put(dga,1,u,1,(A[i]-r*HH[i])/2)
        put(ga,u,1,0,h[i]/2)
        # The inverse variation of a' in Gamma^i_{rho v} cancels
        # between the two radial products. Allow arbitrary variation.
        put(dga,u,1,0,symbols('V%d'%i))
        for j in idx:
            w = j+2
            put(dga,0,u,w,-H[i][j]/2)
            put(dga,u,1,w,H[i][j]/2)
            put(ga,1,u,w,r*(dh[i][j]+dh[j][i])/2)
            put(ga,w,0,u,r*(dh[i][j]-dh[j][i]+h[i]*h[j])/2)

    def prod(i,j):
        return -sum(ga.get((a,i,b),0)*dga.get((b,j,a),0)
                    +dga.get((a,i,b),0)*ga.get((b,j,a),0)
                    for a in range(5) for b in range(5))

    zero(prod(1,0))
    for i in idx:
        zero(prod(1,i+2))
        for j in idx:
            def terms(i,j):
                return -h[i]*A[j]+r*sum(H[i][k]*(h[j]*h[k]-dh[k][j]) for k in idx)
            zero(prod(i+2,j+2)-(terms(i,j)+terms(j,i))/2)
    print('PASS  linearized connection products in radial and angular Ricci entries')


def angular():
    p,s,lam,G,h2,divh,Lambda = symbols('p sigma lambda G h2 divh Lambda')
    b = h2/2+divh/2-Lambda
    # Symbols denote independent index contractions on T.
    # drift = h.D T, X = S(h_i div_j), Y = S(h^k D_i T_jk)
    # A,B = S((D_i h_k)T_jk), S((D_k h_i)T_jk), H = S(h_i h^k T_kj)
    R,drift,X,Y,A,B,H,divdiv,T = symbols('R drift X Y A B H divdiv T')
    ricci = R+divdiv-Lambda*T
    first = p*(divh*T+drift)/2-p*(p+1)*b*T/2
    mixed = p*(A+Y)-divdiv-p*H+X
    connection = -(p+1)*(Y-drift/2)+p*(H-B)
    LL = R+3*drift/2-h2*T/2+X-Y+A-B
    correction = (p-1)*(drift+A-B)-(p-1)*((p+2)*b-divh)*T/2
    zero(ricci+first+mixed+connection-LL-correction)
    # Substituting T=G^{1-p} U in the corrected expression.
    a = p-1
    u2,du = symbols('u2 du')
    hu = -u2
    # Scalar terms after product rules, div h=-div u, b=u^2+1/G.
    scalar = ((a*du-a**2*u2)/2-3*a*hu/2-a*a*hu
              -a*((p+2)*(u2+1/G)+du)/2)
    zero(scalar+a*(p+2)/(2*G))
    # Extra derivative terms and action of antisymmetric endomorphisms.
    dU,hU,dK,wedge = symbols('dU hU dK wedge')
    extra = a*dU-a*wedge+a*(hU+dK/G+wedge)
    zero(G*extra-a*(G*(dU+hU)+dK))
    # O_K U=lambda U, Lie_K U=i*s U.
    lhs = (lam-2+3*I*s+s*s)+2*a*I*s+2*G*scalar
    zero(lhs-(lam+s*s+I*s-p*(p+1)+2*I*s*p))
    print('PASS  angular reduction, warp rescaling and Fourier drift')


def flat():
    v,r,x = symbols('v rho x')
    y = exp(I*(r+x-v/2))
    zero(2*diff(y,r,v)+diff(y,x,2))
    A = diff(y,r,x)
    error = diff(A,r,x)
    zero(error-y)
    zero(error-diff(y,x,2,r,2))
    print('PASS  flat radial constraint requires the double divergence')


if __name__=='__main__':
    radial()
    constraint_conversion()
    connection_products()
    angular()
    flat()
