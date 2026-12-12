"""Exact algebra checks for ADS_STABLE_PAIRS.md."""
import sympy as s


def check(lhs, rhs=0):
    assert s.factor(lhs - rhs) == 0, (lhs, rhs)


gamma, omega, phase, I, a_t, B = s.symbols("γ ω θ I a_t B")
a = 3*omega**2/gamma
dI, dphase, dt, dlambda = s.symbols("dI dθ dt λ")
du = -a*dI-3*omega*I*dphase-B*dt
dZ = -du-a*dI-a_t*I*dt
p1, p2 = 3*omega*I, B-a_t*I
check(a*I-3*omega*I*omega/gamma)
check(p1*dphase+p2*dt, dZ)
check((p1*(dphase+dlambda*dZ)+p2*dt)/(1+dlambda*p1), dZ)

# Leading fast coefficients in proper time, then fixed volume.
c = s.symbols("c")
lnq = -c/(4*gamma)
dx = c/(4*gamma**2)
check(-2*gamma*lnq, c/2)
check(-gamma*dx, lnq)
check(2*lnq-2*gamma*dx, -c/gamma)
check(c+2*gamma*lnq-2*gamma**2*dx)

G, L, J, R, A, D = s.symbols("G L J R A D")
# A=Q(log G)_x, D=Q(log(GP))_x.
v, M, N, N1 = s.symbols("v M N N1")
j, f = J/L, 6*G/L
components = {R: 1+M-2*s.Symbol("x"), A: M/3-2*s.Symbol("x")+v,
              D: 2*M/3-2*s.Symbol("x")+N}
Yv = R+D-2*A
Yjv = j*(R+A-2*D)
check(Yv.subs(components), 1+M+N-2*v)
check(Yjv.subs(components), j*(1+v-2*N))
Yj = (1+v)*N-N**2-N1
check(s.diff(Yj,v)+s.diff(Yj,N)*j+s.diff(Yj,N1)*N, Yjv.subs(components))
check(((6*G-2)+(4*G-2+J)-2*(2*G-2+L))/L, f+j-2)
print("Verified the stable pair projection, fast coefficients and angular moment identities.")
