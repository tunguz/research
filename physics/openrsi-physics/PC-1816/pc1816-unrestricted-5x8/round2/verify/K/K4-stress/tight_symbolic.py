#!/usr/bin/env python3
"""K4-stress: symbolic check of the two equality constructions found in tight_check.py (side observation).
(a) asymF, theta = 1 - s2/T: outcomes (p=s1, h=+z, q+) and (p=s2, h=-z, q-), q- = s2^2/(s1+s3), q+ = s3 - q-:
    tau_- = 2 theta (1 + q-/s2) - 1 == 1 (so outcome '-' is bad on all of S^2) and the bad set {n_z <= tau_+}
    has measure (1 + tau_+)/2 == (s1 - s2 + s3)/s1 = the asymF bound.
(b) pdF, theta(n) = 1 - (S + Delta n_z)/(2T), frame E' (q+ = 0, q- = s3): outcome '+' bad iff n_z <= s3/(2 s1 + s3);
    outcome '-' bad at the south pole iff s2^2 <= s3 (s1+s3); measure (s1+s3)/(2 s1+s3) equals the pdF bound
    (s3+Delta) T/(s1 (2 s1 + s3)) iff s2^2 = s3 (s1 + s3)."""
import json, os
import sympy as sp
s1, s2, s3, nz = sp.symbols('s1 s2 s3 n_z', positive=True)
S, D, T = s1 + s2, s1 - s2, s1 + s2 + s3
out = {}
th = 1 - s2 / T
qm = s2 ** 2 / (s1 + s3); qp = s3 - qm
tau_m = 2 * th * (1 + qm / s2) - 1
tau_p = 2 * th * (1 + qp / s1) - 1
out['a_tau_minus_eq_1'] = bool(sp.simplify(tau_m - 1) == 0)
out['a_measure_eq_bound'] = bool(sp.simplify((1 + tau_p) / 2 - (s1 - s2 + s3) / s1) == 0)
thn = 1 - (S + D * nz) / (2 * T)
# outcome '+': r = (1 + n_z)/2 <= theta(n)  <=>  n_z <= c
c = sp.solve(sp.Eq((1 + nz) / 2, thn), nz)[0]
out['b_cap_height'] = str(sp.simplify(c))
out['b_cap_height_ok'] = bool(sp.simplify(c - s3 / (2 * s1 + s3)) == 0)
# outcome '-' at the south pole: r = s2/(s2+s3) <= 1 - s2/T  <=>  s2^2 <= s3 (s1 + s3)
lhs = sp.simplify((1 - s2 / T) * (s2 + s3) * T - s2 * T)     # >= 0 iff bad at south pole
out['b_south_pole_condition'] = str(sp.factor(sp.expand(lhs)))
meas = (1 + c) / 2
bnd = (s3 + D) * T / (s1 * (2 * s1 + s3))
diff = sp.factor(sp.simplify(meas - bnd))
out['b_measure_minus_bound'] = str(diff)
out['b_zero_on_curve'] = bool(sp.simplify(diff.subs(s2, sp.sqrt(s3 * (s1 + s3)))) == 0)
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'tight_symbolic.json'), 'w'), indent=1)
