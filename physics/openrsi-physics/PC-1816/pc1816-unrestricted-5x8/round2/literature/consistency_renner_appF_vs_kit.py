"""Consistency check (exact, sympy): Renner et al. arXiv:2604.26605v1 App. F, Eq. (62) states that
Alice's five bases of Eq. (57) give full nonlocality (every word antidistinguishable, i.e. G in W) for
(22 - sqrt(259))/18 <= lambda_min <= 1/3.  The variable-state kit (pc1816-variable-state/PROOF.md, Sec. 2)
proves W(Cabello) is contained in {Tr G^2 <= 661/1800} and diag condition 3*max(d) <= 4*min(d).
Check: the largest purity in Renner's region is below 661/1800, and its extreme spectrum satisfies 3x <= 4z
(diagonal of a G with that spectrum in its eigenbasis). Also check the root of 36 l^2 - 88 l + 25."""
import sympy as sp
l = sp.symbols('l')
m = (22 - sp.sqrt(259)) / 18
roots = sp.solve(36*l**2 - 88*l + 25, l)
assert any(sp.simplify(r - m) == 0 for r in roots)
# max of sum lambda_i^2 over {lambda_i >= m, sum = 1} is attained at the vertex (1-2m, m, m)
pmax = sp.nsimplify((1 - 2*m)**2 + 2*m**2)
cap = sp.Rational(661, 1800)
assert sp.N(pmax, 30) < sp.N(cap, 30)
x, z = 1 - 2*m, m
assert sp.N(3*x - 4*z, 30) < 0
print({'lambda_min_threshold': str(sp.N(m, 12)), 'max_purity_in_Renner_region': str(sp.N(pmax, 12)),
       'kit_cap_661_over_1800': str(sp.N(cap, 12)), 'gap': str(sp.N(cap - pmax, 12)),
       'extreme_spectrum': [str(sp.N(x, 12)), str(sp.N(z, 12)), str(sp.N(z, 12))],
       '3x_minus_4z': str(sp.N(3*x - 4*z, 12))})
print('CONSISTENT')
