"""Order zero, G'(0) = a tau and W(0) = tau, W = G'''/G.
Exact bivariate Taylor check with rational polynomials, independent of
physics_series.py. Solve the undifferentiated equation, integrate the two
Komar densities, then match the two squared extremal Kerr spins.
"""
import sympy as s
from sympy.polys.rings import ring

r = s.Rational
x, a = s.symbols("x a")
seed = r(3,14)
b0 = 1 - 3*seed


def primitive(f):
    h = s.integrate(s.expand(f), x)
    return h - h.subs(x, 0)


def dirichlet(g):
    q = 6*primitive(primitive(g))
    return s.expand(q - (1+x)*q.subs(x,1)/2 - (1-x)*q.subs(x,-1)/2)


def solve(degree):
    g = [seed]
    q = [b0*(1-x*x)]
    w = [s.S.Zero]
    c, d = s.symbols("c d")
    for k in range(1, degree+2):
        # Unknowns are W_k minus its prescribed value at x=0,
        # G_k''(0) and, from k=2, the preceding G_{k-1}(0).
        terms = s.symbols("v1:"+str(3*(k-1)+1))
        unknown = list(terms)+[d]+([c] if k>1 else [])
        w.append(s.Integer(k == 1)+sum(v*x**j for j,v in enumerate(terms,1)))
        g3 = sum(g[j]*w[k-j] for j in range(k))
        g2 = d+primitive(g3)
        residual = 10*g2+sum(q[j]*w[k-j].diff(x)+3*q[j].diff(x)*w[k-j]
                             for j in range(k))
        equations = s.Poly(residual,x).all_coeffs()
        A, B = s.linear_eq_to_matrix(equations, unknown)
        assert A.is_square and A.det() != 0
        sol = dict(zip(unknown, A.inv()*B))
        assert residual.subs(sol).expand() == 0
        if k>1:
            g[-1] = g[-1].subs(sol)
            q[-1] = q[-1].subs(sol)
        w[-1] = w[-1].subs(sol)
        if k > degree:
            break
        g.append(c+(a*x if k==1 else 0)+primitive(primitive(g2.subs(sol))))
        q.append(dirichlet(g[-1]))
    return g, q


R, X, A, T = ring("x,a,tau", s.QQ)
N = 4


def cut(p):
    return R.from_dict({m: v for m,v in p.items() if m[2] <= N})


def inv(p):
    b = p[0,0,0]
    z = R.one
    for _ in range(N):
        z = 1 + cut(z*(1-p/b))
    assert cut(p*z/b) == 1
    return z/b


def dx(p):
    return p.diff(X)


def integrate(p):
    return R.from_dict({(i+1,j,k): v/(i+1) for (i,j,k),v in p.items()})


def total(p):
    z = integrate(p)
    return z.subs(X,1)-z.subs(X,-1)


def geometry():
    G,Q = (sum(R.from_expr(z)*T**i for i,z in enumerate(terms)) for terms in solve(N))
    W = cut(dx(dx(dx(G)))*inv(G))
    assert W.subs(X,0) == T and dx(G).subs(X,0) == A*T
    assert cut(Q*dx(W)+3*dx(Q)*W+10*dx(dx(G))) == 0
    assert dx(dx(Q)) == 6*G-2 and Q.subs(X,1) == Q.subs(X,-1) == 0
    P = cut(G*dx(Q*dx(G)*inv(G))+2*G*(1-G))
    K = cut(G*P**2*dx(Q*dx(P)*inv(P))-2*G**2*P**2+P**3)
    assert dx(K) == 0
    omega = integrate(inv(G*P**2))  # omega / sqrt(K)
    L = cut(P*inv(G))
    rods, spins = [], []
    for i in (-1,1):
        rod = cut((4*G**2*P).subs(X,i)*inv(dx(Q).subs(X,i)**2))
        integral = total(cut(L*(omega-omega.subs(X,i))))
        rods.append(rod)
        spins.append(cut(rod*K*integral**2/16))
    area = cut(rods[0]*rods[1]*K*(omega.subs(X,1)-omega.subs(X,-1))**2/4)
    return area, cut(area*spins[0]), cut(area*spins[1])


def kerr(m,z):
    area = cut(2*m*(m**2-z**2)*(1-2*m)*inv(((1-3*m)**2-z**2)**2))
    def spin(u):
        return cut(area*(m-u)*(1-2*m)*(1-m+u)*inv((m+u)*(1-3*m+u)**2))
    return area,spin(z),spin(-z)


def part(p,i):
    return R.from_dict({(m[0],m[1],0):v for m,v in p.items() if m[2]==i})


def main():
    area, left, right = geometry()
    m = R.from_expr(seed)
    z = R.zero
    dm = part(kerr(m+T,z)[1],1)[0,0,0]
    dz = part(kerr(m,z+T)[1],1)[0,0,0]
    assert dm*dz != 0
    for i in range(1,N+1):
        _,l,r_ = kerr(m,z)
        u,v = part(left-l,i), part(right-r_,i)
        m += (u+v)*T**i/(2*dm)
        z += (u-v)*T**i/(2*dz)
    ak,l,r_ = kerr(m,z)
    assert l==left and r_==right
    diff = cut(area*inv(ak)-1)
    assert all(part(diff,j)==0 for j in range(4))
    c4 = part(diff,4).as_expr()/2
    assert c4 == r(3683,1805895000)-r(13,123750)*a
    m2,z1 = part(m,2).as_expr(),part(z,1).as_expr()
    assert z1==a+r(3,140)
    assert m2==-7*a*a/45+14*a/825-r(22091,105945840)
    # Regular lowest eigenvalue of H_t. Normalize at zero and project
    # the t^2 equation on the constant ground state with weight (1-x^2)^3.
    p = 7*x/2
    assert 8*x*p.diff(x) == 28*x
    H1p = 4*(1-3*x*x)*p.diff(x)-28*x*p
    weight = (1-x*x)**3
    e2 = s.integrate(weight*H1p,(x,-1,1))/s.integrate(weight,(x,-1,1))
    assert e2 == -r(14,9)
    sigma2 = s.expand((e2*z1**2-10*m2)/b0**2)
    assert sigma2 == r(181543,16891875)-r(2548,1375)*a
    print("Matched Kerr m2 =", m2, " z1 =", z1)
    print("Area ratio coefficient =", c4)
    print("Resonance coefficient =", sigma2)
    print("Area zero at a =", s.solve(c4,a)[0])
    for slope in [0,r(1,100),r(3,100),-r(3,140)]:
        print("a =", slope, " area =", c4.subs(a,slope), " sigma =", sigma2.subs(a,slope))


if __name__=="__main__":
    main()
