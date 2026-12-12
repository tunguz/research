"""Algebra and rational bounds for TAIL_FACES.md and FACE_DOUBLE.md."""
import sympy as s

Q, R, G, A, d = s.symbols("Q R G A d")
D = s.Rational

def dx(f):
    return s.factor(s.diff(f, Q)*R + s.diff(f, R)*(6*G-2)
                    + s.diff(f, G)*G*A/Q + s.diff(f, A)*(2*G-2)
                    + s.diff(f, d)*(4*G-2))

# At L=0 the log germ gives the scalar germ.
W = dx(dx(dx(G)))/G
assert s.factor(Q*dx(W)+3*R*W+10*dx(dx(G))) == 0
energy = R*(A+d)-A*A+A*d-d*d-Q*(6*G-4)
assert dx(energy) == 0
for c, orders in [(1, (0, 1)), (-D(1, 2), (0, 2)), (-2, (1, 2))]:
    for order in orders:
        assert energy.subs({Q:0, R:1, A:order, d:2*(1-c)/s.Integer(3)}) == 0

x = s.Symbol("x")
ratio = 10*(D(1,3)-x/2+x**2/5)/(1-x)**3
rem = s.cancel(((D(10,3)+10*x)-ratio)*(1-x)**3/x)
assert s.expand(rem-10*(D(1,2)-D(11,5)*x+D(8,3)*x*x-x**3)) == 0
assert rem.subs(x,D(1,4)) > 0
assert -D(11,5)+D(16,3)/4 < 0
assert (D(10,3)+D(5,4))*D(5,6)/4 < 1
weight = s.integrate((D(1,4)-x)*(1-D(10,3)*x-5*x*x),(x,0,D(1,4)))
assert weight > D(1,48)

# Polynomial proper-time system in R,p,L,H and the positive-end block.
p, L, H, k, a, b, h, u, v, w, l = s.symbols("p L H k a b h u v w l")
Z = (p*p+p*H+H*H)/3
G = (4-L+4*R*p-2*Z)/6
flow = s.Matrix([(3*G-1)/2-R**2, R*p-Z, L*H, 1-L-R*H])
X = s.Matrix([R,p,L,H])
assert s.expand((G.diff(R)*flow[0]+G.diff(p)*flow[1]+G.diff(L)*flow[2]
                 +G.diff(H)*flow[3])-G*(p-H)/3) == 0
for base, scale in [(1,k),(0,s.Integer(1))]:
    f = flow.subs({p:scale**2*h,L:base+scale*a,H:scale*b,R:D(1,2)+u})
    f = s.diag(1,scale**-2,scale**-1,scale**-1)*f
    z = (scale**2*h**2+scale*h*b+b*b)/3
    g = s.Matrix([(1-base)/4-u-u*u+scale**2*((u+D(1,2))*h-z/2)-scale*a/4,
                  (u+D(1,2))*h-z,(base+scale*a)*b,1-base-a-(u+D(1,2))*b])
    assert (f-g).applyfunc(s.expand).is_zero_matrix
    if base:
        g0 = g.jacobian([u,h,a,b]).subs({u:0,h:0,a:0,b:0})
        y = s.Matrix([u-k**2*h/3+k*(a-2*b)/12,h,a+b/4,b])
        mat = y.jacobian([u,h,a,b])
        target = s.diag(-1,D(1,2),s.Matrix([[-D(1,4),D(15,16)],[-1,-D(1,4)]]))
        assert (mat*g0-target*mat).applyfunc(s.expand).is_zero_matrix

U, M = D(160,100), D(104,100)
assert M**2 > D(16,15)
assert 1+D(1,3)+M/4 < U
z = (1+M+M**2)/3
nh = U+z
nr = U**2+U+z/2
nw = nr + nh/3 + (M**2+2*U*M)/12
na = M**2+U*M/4
nb = U*M
assert nh < D(27,10) and nw < 6
assert na**2+nb**2 < D(25,4)
assert D(2,3)*D(100,94)**3 < 1
assert D(51,1000)*(1+2*z) < 4*(D(1,2)-U*D(51,1000))

# Exact eigenbasis and quadratic bounds on the A+ block.
r5 = s.sqrt(5)
nu = (r5-1)/2
E = s.Matrix.hstack(s.Matrix([3/(2*(2+nu)), D(3,2), 0, -3/(2*(2+nu)*(1+nu))]),
                     s.Matrix([nu,2*nu-1,0,1]),s.Matrix([0,1,0,1]),
                     s.Matrix([D(1,4),D(7,8),1,-D(5,8)]))
T = s.Matrix([[r5/15+D(1,3), D(1,6)+r5/10, -r5/6-D(1,3), -r5/10-D(1,6)],
              [D(1,2)+3*r5/10, -D(1,4)-r5/20, D(1,4), r5/20+D(1,4)],
              [-1,D(1,2),D(1,8),D(1,2)], [0,0,1,0]])
assert (T*E-s.eye(4)).applyfunc(s.simplify).is_zero_matrix
q = s.Matrix([u,v,w,l])
new = s.Matrix([1,1,0,1])+E*q
at = dict(zip(X,new))
F = (T*flow.subs(at)-s.diag(nu,-1-nu,-1,1)*q).applyfunc(s.simplify)
assert s.expand(F[3]-(new[3]-1)*l).simplify()==0
assert all(s.Poly(f,*q).is_homogeneous and s.Poly(f,*q).total_degree()==2 for f in F)
box = [D(1,32),D(1,256),D(1,256),D(1,2048)]
cone = [1,D(1,16),D(1,16),2*box[3]]

def bound(f):
    out = 0
    for powers, coeff in s.Poly(s.expand(f),*q).terms():
        a,b=s.expand(s.radsimp(coeff)).as_coeff_Add()
        b=s.simplify(b/r5)
        assert a.is_Rational and b.is_Rational
        upper=max(abs(a+b*D(2236067,1000000)),abs(a+b*D(2236068,1000000)))
        out += upper*s.prod(radius**j for radius,j in zip(box,powers))
    return out

assert 2236067**2 < 5*10**12 < 2236068**2
def deriv(f):
    return sum(bound(f.diff(t))*scale for t,scale in zip(q,cone))

assert bound(new[3]-1)<D(1,50)
assert deriv(new[3])<D(1,2)
assert bound(F[1]) < D(1,1000) and bound(F[2]) < D(1,1000)
assert all(deriv(f)<D(1,32) for f in F[:3])
assert bound(s.simplify(G.subs(at)-1-u)) < D(1,100)
print("PASS axis identities, scaled equations and two block estimates.")

# Differentiating the angular energy in FACE_DOUBLE.md.
m, ell, y, n, z, r, l1 = s.symbols("m ell y n z r l1")
def dt(f):
    return s.expand(f.diff(ell)*H+f.diff(H)*(1-L-R*H)+f.diff(Q)*Q*R
                    + f.diff(R)*r+f.diff(L)*L*H)
theta = (L-1)/ell-r/2+R**2/4
assert s.simplify(2*H*H/Q-((H+R*ell/2)**2+theta*ell**2)/Q
                  -dt((ell*H+R*ell**2/2)/Q))==0
assert s.simplify(dt(dt(s.sqrt(Q)*ell))+
                  ((L-1)/ell-r/2-R**2/4)*s.sqrt(Q)*ell)==0
eng=ell**2+H**2+R*ell*H
assert s.expand(dt(eng)+R*eng-r*ell*H+(L-1-ell)*(2*H+R*ell))==0
print("PASS double-end angular identities.")
