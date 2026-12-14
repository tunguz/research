"""Cross-check of two separately derived 5x5 matrices in the repository's follow-up work.

(a) research/literature.md transcribes the scalar-derived gravitational matrix of Durkee and
    Reall, arXiv:1012.4805, eq. (B.58), for N = 1 and zero fibre charge. I re-typed it below
    from the paper's PDF (pages 37-38, with (3.9), (3.10), (B.8), (B.39)).
(b) research/physics.md derives a different matrix from Li and Lucietti's first-order
    transverse-deformation equation, arXiv:1509.03469 eq. (22), on a Berger sphere. It is
    typed below from the display in physics.md section 5.

A first-order transverse deformation is a metric perturbation scaling like r^1. In Durkee
and Reall's separation the weights obey Delta (Delta - 1) = lambda with lambda = mu/(r_+^2/L^2),
and a perturbation scaling like r^gamma has Delta = -gamma. So gamma = 1 corresponds to
lambda = 2. If both matrices are right, the transverse matrix must be singular exactly where
(B.58) has the eigenvalue mu = 2 (4 + 12 x).

Result printed below: the two determinants agree identically, up to the constant 32768.

Also printed: facts that follow from (B.58) alone and matter for interpretation.

Run:  python3 spectrum_crosscheck.py      (needs sympy)
"""
import sympy as sp

x, S, mu, l, t, z = sp.symbols('x S mu l t z')

# ---------------------------------------------------------------- (a) Durkee-Reall (B.58), N = 1
lam = -4*x                    # Lambda r_+^2, Lambda = -4/ell^2, x = r_+^2/ell^2
scale = 4 + 12*x              # r_+^2 / L^2                       (3.9)
bb = 2*(1 + x)                # B^2 / r_+^2                       (3.10)
e = (lam + scale)/2           # r_+^2 / E^2 from Lambda = 2/E^2 - 1/L^2   (B.8)
assert sp.simplify(lam - (-2*e + 2*bb)) == 0 and sp.simplify(lam - (4 - 2*bb)) == 0   # rest of (B.8)
d = e + bb                    # |xi|^2 r_+^4/L^4 with xi = (L^2/r_+)(1/E + i B/r_+^2)   (B.39)
zb = d/z                      # complex conjugate of z = xi r_+^2/L^2
u = sp.sqrt(S)                # S = lambda^S = 4 kappa (kappa + 1)   (3.22)
Dd = S - 8                    # lambda^S - 4(N+1)
A = 2*lam + 12*bb + 4*e       # 2 Lambda + 4(N+2)B^2/r_+^4 + 4/E^2
C = lam + 2*e + 10*bb         # Lambda + 2/E^2 + 2(N+4)B^2/r_+^4
M = Dd*sp.eye(5) + sp.Matrix([
    [A,       2*zb*u, 2*z*u,  0,       0],
    [3*z*u,   C,      0,      Dd*zb/u, 0],
    [3*zb*u,  0,      C,      0,       Dd*z/u],
    [0,       4*z*u,  0,      0,       0],
    [0,       0,      4*zb*u, 0,       0]])
charpoly = sp.factor(sp.simplify((M - mu*sp.eye(5)).det(method='berkowitz')))

# ---------------------------------------------------------------- (b) transverse matrix, physics.md
b, H = sp.symbols('b H')
v = l - 2
T = sp.Matrix([
    [(l + t + 3)/2, -H*l,        b*l,         0,                 0],
    [-3*H/4,        (l + 2)/2,   0,           -H*v/4,            b*v/4],
    [3*b/4,         0,           (l + 2)/2,   -b*v/4,            -H*v/4],
    [0,             -H,          -b,          (l - 3*t - 1)/2,   0],
    [0,             b,           -H,          0,                 (l - 3*t - 1)/2]])
detT = sp.expand(T.det(method='berkowitz'))
detT = sp.expand(detT.subs(H**4, (2*b**2 - 2)**2).subs(H**2, 2*b**2 - 2))
detT = sp.factor(sp.expand(detT.subs(b**6, (t + 1)**3).subs(b**4, (t + 1)**2).subs(b**2, t + 1)))
assert not detT.has(H) and not detT.has(b)

# ---------------------------------------------------------------- comparison at lambda = 2
at2 = sp.factor(charpoly.subs(mu, 2*scale).subs({S: 4*l, x: (t - 1)/2}))
ratio = sp.simplify(at2/detT)
print('det of transverse matrix         :', detT)
print('det(M - 2(4+12x)) with S=4l, x=(t-1)/2 :', at2)
print('ratio                            :', ratio)
assert ratio == 32768

# ---------------------------------------------------------------- consequences of (B.58) alone
det0 = sp.factor(charpoly.subs(mu, 0))
print()
print('det M =', det0)
k = sp.symbols('k')
print('zero of det M at x =', sp.factor(sp.solve(det0.subs(S, 4*k*(k + 1)), x)[0]), ' (k = kappa)')
print('kappa = 2: det M =', sp.factor(det0.subs(S, 24)),
      ' -> negative for every x > 0: one eigenvalue is negative at every size')
for kk, xx in [(2, sp.Rational(3, 5)), (3, sp.Rational(3, 5)), (3, sp.Rational(1, 2)), (3, sp.Rational(7, 10))]:
    ev = sp.Poly(charpoly.subs({S: 4*kk*(kk + 1), x: xx}), mu).nroots(n=12)
    lowest = min(sp.re(r) for r in ev)
    print('  kappa = %d, x = %-5s lowest lambda = mu/(4+12x) = %s' % (kk, xx, sp.N(lowest/(4 + 12*xx), 8)))
print('ALL OK')
