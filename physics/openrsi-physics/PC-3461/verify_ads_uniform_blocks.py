"""Exact identity and arithmetic checks for ADS_UNIFORM_BLOCKS.md."""
import sympy as s

T = s.Rational
k, R, p, a, b, j, q = s.symbols("k R p a b j q", real=True)
h = k**2
m = (1 + 2*h)/3
L0, J0 = 2*(1-m), 2*(1-2*m)
l = a+j/2
L, J = L0+h*l, J0+h*j
z = (h*p**2 + k*p*b + b**2)/3
d = 4*R*p-2*z
F = -(l+j)/4 + h*d/4
G = m+2*h*F/3
V = (k*p-b)/3
D0 = L0 + 2
flow = {
    R: 1-R**2+F,
    p: R*p-z,
    q: R*q,
    a: (1+J0)*b/k+k*(l+j/2)*b+J*p/2,
    b: -a/k-R*b,
    j: -J*(p+b/k),
}

def dt(v):
    return sum(s.diff(v, X)*dx for X, dx in flow.items())

def zero(expr):
    assert s.cancel(expr) == 0

zero(6*G+L+J-4-h**2*d)
zero(dt(G)-k*V*G)
zero(dt(L)-k*b*L)
zero(dt(J)+J*h*(p+b/k))
zero(3*k*V+2*k*b-h*(p+b/k))
zero(dt(V)-(G-1+L/2)/k**3+R*V)
c = J0/(1+J0)
w = j+c*a
zero(dt(w)+(1-c/2)*J*p-k*(c*(l+j/2)-j)*b)
S = a**2+(1+J0)*b**2+k*R*a*b
zero(dt(S)+R*S-k*dt(R)*a*b-(2*a+k*R*b)*(k*(l+j/2)*b+J*p/2))

y = ((L+2)*b+2*(L-1)*k*p)/D0
X = a-k**3*p*b-2*k*R*(y-b)
B = (X+2*k*R*y)/3
C = D0*y/3
zero(B-(k*dt(V)+h*V**2-k*R*V))
zero(dt(B)-C/(2*k)+2*R*B)
zero(dt(C)+(L+2)*B/k-(R-k*V)*C)
g = -k*l*(X+2*k*R*y)/D0-k*V*y
f = -2*k*(F*y+R*g)
zero(dt(y)+X/k+R*y-g)
zero(dt(X)-(1+J0)*y/k-f)
c1 = D0/(L+2)
c2 = 2*(L-1)/(L+2)
zeta = (h*(1-c2+c2**2)*p + k*c1*(1-2*c2)*y)/3
zero(b-c1*y+c2*k*p)
zero(z-c1**2*y**2/3-zeta*p)
print("PASS scaled energy, affine modes and angular equations.")

R, q, B, C, rho, F, f, g = s.symbols("R q B C rho F f g", positive=True)
flow = {R: 1-R**2+F, q:R*q, B:rho*C+f, C:-rho*B-R*C+g}
X = s.sqrt(q)*B
Z = s.sqrt(q)*(C+R*B/(2*rho))
D = dt(R)/2 + R**2/4
theta = 1 - dt(R)/(2*rho**2) + R**2/(4*rho**2)
F1, F2 = s.sqrt(q)*f, s.sqrt(q)*(g+R*f/(2*rho))
zero(dt(X)-rho*Z-F1)
zero(dt(Z)+(rho-D/rho)*X-F2)
zero(2*C**2/q-(Z**2+theta*X**2-(F1*Z+F2*X)/rho)/q**2-dt(X*Z/q**2/rho))
print("PASS oscillator energy integral.")

# Loose rational estimates. The analytic proof gives the kernel, integral
# and coefficient estimates. Check the margins at the main transitions.
def d(s):
    return T(str(s))

assert (1+d(.55)/(2))**2 < 2
assert 1/(1-d(.55)**2/4) < d(1.05)**2
assert (d(.08)**2/4+d(.084)**2+d(1.3)/64)/(4-d(1.3)/4) < d(.009)
assert d(.084)+d(.375)*d(.009) < d(.088)
assert d(.76)*d(.088)+d(.74)*d(.009)<d(.074)
assert d(1.3)*(d(.088)**2+d(.009)**2)<d(.011)
assert (d(.011)+d(.08)**2/4+d(.084)**2)/d(3.6)<d(.006)
assert d(.9)*d(.08)**2 > (
    d(.12)*d(.084)**2+2*d(.08)*(d(.5)*d(.095)*d(.084)+d(.74)*d(.006)/2))
assert d(.9)-d(.006)-d(.076)>d(.8)
assert d(.56)+d(.25)*d(1.42)*d(.006)+d(.5)*(
    (d(.4)*d(.095)+d(.074))*d(1.05)+d(2.44)*d(.084)) < d(.75)
assert -d(.45)+d(.07)+d(.5)*(d(.095)*d(1.05)+d(2.55)*d(.084))+(
    T(1,3)+d(.25)*d(1.42)*d(.006)/2+d(1.3)*d(.084)) < d(.40)

assert d(1.3)*d(1.7)**2*d(.0005)**2*1000**2 < 1
assert (d(.99)*d(.74)**2-d(.014))*d(1.84)-d(.000001)>d(.94)
assert 5 / (d(.47)*d(.97)) < 12
assert d(.000078)**2 > 12*d(.0000005)/1000
assert d(1.4)*d(.000078)*d(5.8)<d(.00065)
assert (d(.27)*d(.00065)+d(.66)*d(.00000065))/(1-d(.0031)) < d(.00019)
assert (d(.99)*d(.93)**2-d(.0002))*d(1.999)*d(.9998)/2-d(.000001)>d(.84)
assert (d(1.15)+d(.0002))*d(2.001)*d(1.0002)/2+d(.000001)<d(1.17)
assert d(.84)*6>5

assert d(1.001)*d(1.001)*29*d(.0000005)+12*d(.000078)**2 < d(.00002)
assert 2*(2*d(.00019)+d(.00022))<d(.00125)
assert (d(.00125)+d(.00019)+d(.00022))/2<d(.001)
assert d(1.08)*(19*d(.000002)+d(.54)/2)<d(.292)
assert d(1.08)*(19*d(.00125)+d(.54)*d(.001)+d(.010))<d(.038)
ratio=(2+d(.292))/(1-d(.00125)-d(.038))
assert ratio<d(2.40) and d(.292)+d(.038)*ratio<d(.39)
assert 2*(d(1.999)*d(.99)*d(.93)**2-d(.0031)*d(2.001)*d(1.15)) > d(3.36)
assert 2*d(1.15)*d(.39)*d(2.001)<d(1.80)
assert (d(3.36)-d(1.80)-d(.44)-d(.04)-d(.00001))/2 > d(.53)
assert 20*d(.0031)*d(1.17)<d(.073)<d(.53)-d(.02)
print("PASS rational margins for both block tests.")
