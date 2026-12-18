"""Check algebra and selected margins in contact_germ.md.

Exact arithmetic with SymPy. This checks constants, not ODE enclosures
or the analytic proof of the propagation estimates.
"""
import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions")

r = s.Rational
epsilon, amin, amax = r(1, 10**50), r(1, 256), r(1, 2)
m, z, d, x = s.symbols("m z d x")
a = 3 * m - 1
angular = 8 * m**3 * (1 - m)**2 * (1 - 2 * m)
assert s.expand(s.diff(angular, m) + 8 * m**2 * (1 - m) * (3 - 4*m)*a) == 0
assert 20 / (8 * r(1, 3)**2 * r(1, 2)) < 50
variation = a * (1 - d) * x**2 + a**2 * d * x**3
assert s.cancel((variation / (x * z**2)).subs(x, (1-z)/a)
                - (1-z)*(1-d*z)/z**2) == 0

# Volume estimates. Each comparison is monotone in epsilon after cancelling
# common factors, so the right endpoint suffices.
assert 216 * 16 + 180 < 10**5
assert 256 * epsilon**(100-6) < epsilon**9
assert (1 + 2*256) * epsilon**9 < 10**3 * epsilon**9
assert 256 * (10**5 + 10**10) < 10**13
assert 10**13 * epsilon**91 < r(1, 10**10) * amin**2 * epsilon
assert 2 * epsilon**9 < r(1, 10**12) * amin**2
assert 10**3 * epsilon**9 < r(1, 10**12) * amin * epsilon**2
assert 3 * 10**3 * 256 * epsilon**9 < r(1, 10**12) * epsilon**3
assert 6 * 10**3 * epsilon**9 < r(1, 10**12) * amin * epsilon**2
assert r("1.01") * epsilon**94 / (amin**2 * r(".249")) < r("1e-10")

# Conversion to cut data.
assert 2560**251 < (5 * 10**9)**100
q2_min, q2_max = r(".99") / amax, r("1.01") / amin
assert 1 < q2_min and q2_max < 17**2
assert q2_min * r("1e-10") / (amax * 20) > epsilon
assert q2_max * 20 / (amin * r(".249")) < 10**8
assert r("1.3")**2 * 2 / amin < 30**2

# The fixed-t variation of R gains -beta*R/2 - beta*t*Rdot/2.
assert 100 + 75*amax + 200 * 8 * amax < 2000
assert r(".5") - 2000*epsilon > r(".49")
assert 400*(10**5 * 2**9 * 10**10 + 17) + 20*10**8 + 10**10 + 12 + 150 + 21 + 408*40 < 10**22

# Bounds on z |Delta H| and z |Delta L|/a. For z <= 1/2 multiply each term
# by the stated power of z before evaluating at the right endpoint.
b = r(1, 2)
assert 8*b + r("1.01") * (2 + 200*b) < 120
assert 120 / r(".249") < 500
assert r("1.43")*(5 + 200*b + 83*b**2 + 500*amax*b) < 10**3
assert (5*b**2 + r("1e-10") * (210 + 150*b**2 + 500*amax*b)) < 10
assert (2*120 + 150*(2+1+1)*b + 2*(r(".5") + 2000*b)*r("1.43")
        + 2*1000 + 10*b + 2*1000) < 10**5
assert 3*120 + 3*50*b + 150*r("3.01")*b**2 < 10**3
assert 75*b**2 + r(".5") + 2000*b < 2000
assert (10**5 + 100*b)/3 + (75 + r(50, 3))*b**2 < 10**5
assert 2*10**5 + 2000 + 1000 + 50*r("2.4")*b**2 < 3*10**5

# Relative variation through the cut.
e_lower = sum(1/s.factorial(i) for i in range(12))
assert e_lower**116 > 1/epsilon
integrand = (1+10**7*z)*(1+2*z)*(r(1, 2)/z**2 + 10**12/z)
coeff = s.Poly(s.cancel(integrand*z**2), z)
initial = 10**22 * epsilon * b * (1 + 5*10**6)
bound = (coeff.nth(0) + epsilon * (116*coeff.nth(1)
         + b*coeff.nth(2) + b**2*coeff.nth(3)/2))
assert initial + bound < r(".51")
Amax = 10**8 * epsilon**96
assert 40*Amax < epsilon
assert 21*epsilon < r("5e-7")
assert Amax**2 < r(".0005")**2 * 8*epsilon
p0_rel = (5 + 200*epsilon + (83+150)*epsilon**2
          + (500+2*10**5)*amax*epsilon)
other = 40*Amax*(r(".51") + 2*10**5*amax*epsilon + 200*epsilon**2)
assert p0_rel * (1 + 40*Amax/(8*epsilon)) + other/(8*epsilon) < 6
assert 6 < 20*r(".49") and r(".51") < 10*r(".49")
print("PASS moving-angle finite cut, algebra and selected numerical margins")
