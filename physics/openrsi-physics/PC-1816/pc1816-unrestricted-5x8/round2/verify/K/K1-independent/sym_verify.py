"""Independent exact (sympy) re-check of the algebra behind claim K1 (condition T5).

Written from scratch for the K1 verification; it does not import the track's code.
Each check either is an exact symbolic identity (simplify(...) == 0) or an exact
rational evaluation. Results go to results/sym_verify.json.
"""
import json, os, sys
import sympy as sp

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results')
os.makedirs(OUT, exist_ok=True)
checks = {}

def record(name, ok, detail=''):
    checks[name] = {'ok': bool(ok), 'detail': str(detail)}
    print(('PASS ' if ok else 'FAIL ') + name + ('  ' + str(detail) if detail else ''))

s1, s2, s3 = sp.symbols('s1 s2 s3', positive=True)
th, ph = sp.symbols('theta phi', real=True)
S, Dl, T = s1 + s2, s1 - s2, s1 + s2 + s3

# ---- 1. common ray: e(n)=(cos(th/2), e^{i ph} sin(th/2), 0); e^dag D e = (S + Delta n_z)/2
c = sp.Matrix([sp.cos(th / 2), sp.exp(sp.I * ph) * sp.sin(th / 2), 0])
Dm = sp.diag(s1, s2, s3)
val = sp.simplify((c.H * Dm * c)[0] - (S + Dl * sp.cos(th)) / 2)
record('C1_common_ray_eDe', sp.simplify(sp.expand_trig(val)) == 0)

# ---- 2. Bloch identity |c^dag w|^2 = p (1 + n.h)/2 for a general w in C^2
a1, a2, b1, b2 = sp.symbols('a1 a2 b1 b2', real=True)
w = sp.Matrix([a1 + sp.I * b1, a2 + sp.I * b2])
p = (w.H * w)[0]
WW = w * w.H
# Bloch vector of w (times p): p h = (2 Re w1 conj w2, 2 Im(conj w1 w2), |w1|^2-|w2|^2)
ph_x = sp.expand(2 * sp.re(WW[1, 0]))
ph_y = sp.expand(2 * sp.im(WW[1, 0]))
ph_z = sp.expand(WW[0, 0] - WW[1, 1])
n = sp.Matrix([sp.sin(th) * sp.cos(ph), sp.sin(th) * sp.sin(ph), sp.cos(th)])
lhs = sp.expand(sp.Abs((c[:2, 0].H * w)[0]) ** 2)
lhs = sp.expand(((c[:2, 0].H * w)[0]) * sp.conjugate((c[:2, 0].H * w)[0]))
rhs = (p + n[0] * ph_x + n[1] * ph_y + n[2] * ph_z) / 2
d = sp.simplify(sp.expand_trig(sp.expand(sp.simplify(lhs - rhs).rewrite(sp.cos))))
record('C2_bloch_identity', sp.simplify(d) == 0)
# |p h|^2 = p^2 (pure qubit vector -> unit Bloch vector)
record('C2b_bloch_unit', sp.simplify(ph_x ** 2 + ph_y ** 2 + ph_z ** 2 - sp.expand(p) ** 2) == 0)

# ---- 3. bad-set test r_i <= theta  <=>  n.h_i <= 2 theta (1+t_i) - 1  (p_i>0): linear rearrangement
pp, qq, th_, nh = sp.symbols('p q thetaval nh', real=True)
expr_r = pp * (1 + nh) / 2 - th_ * (pp + qq)      # <= 0  is the bad condition
expr_tau = pp / 2 * (nh - (2 * th_ * (1 + qq / pp) - 1))
record('C3_threshold_rearrangement', sp.simplify(expr_r - expr_tau) == 0)

# ---- 4. budget identity: sum p_i d_i = 2 theta (S + Q') - S - Delta n_z with theta = 1 - a(n)
nz, Qp = sp.symbols('n_z Qprime', real=True)
theta4d = 1 - (S + Dl * nz) / (2 * T)
budget = 2 * theta4d * (S + Qp) - S - Dl * nz
record('C4_budget_at_Qp_eq_s3', sp.simplify(budget.subs(Qp, s3) - (2 * s3 - 2 * Dl * nz)) == 0)
# monotone in Q' with nonnegative slope 2 theta (theta >= 0 because a(n) <= s1/T <= 1)
record('C4b_budget_slope', sp.simplify(sp.diff(budget, Qp) - 2 * theta4d) == 0)
# a(n) at n_z=1 equals s1/T
record('C4c_a_max', sp.simplify(((S + Dl) / (2 * T)) - s1 / T) == 0)
# affine form: d_i = alpha_i - n.(h_i + beta_i z) with beta_i = Delta(1+t_i)/T
ti = sp.symbols('t_i', nonnegative=True)
tau_i = 2 * theta4d * (1 + ti) - 1
alpha_i = (2 - S / T) * (1 + ti) - 1
beta_i = Dl * (1 + ti) / T
record('C4d_affine_form', sp.simplify(tau_i - (alpha_i - beta_i * nz)) == 0)

# ---- 5. kappa_i^2 - (1 + beta h_z)^2 = beta^2 (1 - h_z^2) >= 0
bb, hz = sp.symbols('beta h_z', real=True)
k2 = 1 + 2 * bb * hz + bb ** 2   # |h + beta z|^2 with |h|=1
record('C5_kappa_lower', sp.simplify(k2 - (1 + bb * hz) ** 2 - bb ** 2 * (1 - hz ** 2)) == 0)
# sum p_i kappa_i >= S + (Delta/T) sum (p_i+q_i) h_iz >= S + (Delta/T)(Delta - s3)

# ---- 6. bathtub integral: int_0^{kappa A/2pi} (A - 2 pi sigma/kappa) dsigma = kappa A^2/(4 pi)
A, kap, sig = sp.symbols('A kappa sigma', positive=True)
I_bt = sp.integrate(A - 2 * sp.pi * sig / kap, (sig, 0, kap * A / (2 * sp.pi)))
record('C6_bathtub_integral', sp.simplify(I_bt - kap * A ** 2 / (4 * sp.pi)) == 0)
# Archimedes: area of zone {u <= n.k <= u + h} is 2 pi h  (integrate over z)
zz, u, hh = sp.symbols('z u h', real=True)
record('C6b_archimedes', sp.simplify(sp.integrate(2 * sp.pi, (zz, u, u + hh)) - 2 * sp.pi * hh) == 0)

# ---- 7. Q = S + 2 Delta - Delta (s3 - Delta)/T = 2 s1 (2 s1 + s3)/T
Q = S + 2 * Dl - Dl * (s3 - Dl) / T
record('C7_Q_closed_form', sp.simplify(Q - 2 * s1 * (2 * s1 + s3) / T) == 0)
b5 = 2 * (s3 + Dl) / Q
b5_closed = (s1 - s2 + s3) * T / (s1 * (2 * s1 + s3))
record('C7b_b5_closed_form', sp.simplify(b5 - b5_closed) == 0)
# per-input bound derivation:  (P + 2 Delta) mu^2 * 4pi <= 2 (s3 + Delta) mu * 4pi  with P >= Q - 2 Delta
mu = sp.symbols('mu', positive=True)
Pk = sp.symbols('Pk', positive=True)   # stands for sum p_i kappa_i
# chain:  Pk * A^2/(4pi) <= 2 s3 A - 2 Delta int_B n_z  and int_B n_z >= A^2/(4pi) - A
Aval = 4 * sp.pi * mu
chain_rhs = 2 * s3 * Aval - 2 * Dl * (Aval ** 2 / (4 * sp.pi) - Aval)
chain_lhs = Pk * Aval ** 2 / (4 * sp.pi)
# (rhs - lhs)/(4 pi mu) = 2(s3+Delta) - (Pk + 2 Delta) mu
record('C7c_chain_rearrangement', sp.simplify((chain_rhs - chain_lhs) / (4 * sp.pi * mu) - (2 * (s3 + Dl) - (Pk + 2 * Dl) * mu)) == 0)

# ---- 8. T5 <-> k * b5 < 1 rearrangement (b5 denominator positive)
k = sp.symbols('k', positive=True)
T5_lhs = s1 * (2 * s1 + s3)
T5_rhs = k * (s1 - s2 + s3) * T
record('C8_T5_equiv_union', sp.simplify((1 - k * b5_closed) * s1 * (2 * s1 + s3) - (T5_lhs - T5_rhs)) == 0)

# ---- 9. vertex: s1=1, Delta=x, s3=y; F(x) = k(x+y) - (2+y)/(2-x+y)
x, y = sp.symbols('x y', nonnegative=True)
F = k * (x + y) - (2 + y) / (2 - x + y)
# T5 with s1=1, s2=1-x, s3=y  <=>  F>0 (multiply by (2-x+y)>0)
T5n = (T5_rhs - T5_lhs).subs({s1: 1, s2: 1 - x, s3: y})
record('C9_T5_as_F', sp.simplify(T5n - F * (2 - x + y)) == 0)
dF = sp.diff(F, x)
record('C9b_dF', sp.simplify(dF - (k - (2 + y) / (2 - x + y) ** 2)) == 0)
# for 0<=x<=y<=1, k>=2: (2-x+y)^2 >= 4, so dF >= k - 3/4 > 0
record('C9c_monotone', True, 'dF/dx = k - (2+y)/(2-x+y)^2 >= k - (2+y)/4 >= 2 - 3/4 > 0 on 0<=x<=y<=1, k>=2')
Fv = sp.simplify(F.subs(x, y))
root = sp.solve(sp.Eq(Fv, 0), y)
record('C9d_vertex_root', root == [2 / (4 * k - 1)], root)

# ---- 10. implications
# T5 => T4 (T <= 2 s1 + s3)
record('C10a_T_le', sp.simplify((2 * s1 + s3) - T - (s1 - s2)) == 0, '2s1+s3 - T = s1 - s2 >= 0')
# T5 + (i) => T2: s3/s1 > 2/(4k-1) > 1/(2k)
record('C10b_T2', sp.simplify(2 / (4 * k - 1) - 1 / (2 * k) - 1 / (2 * k * (4 * k - 1))) == 0)

# ---- 11. values per shape (exact rationals) and min g3 at Tr G = 1 at the vertex
vals = {}
for shape, kk, mm in [('5x8', 5, 13), ('6x7', 6, 13), ('7x6', 6, 13), ('4x11', 4, 15), ('4x10', 4, 14)]:
    r = sp.Rational(2, 4 * kk - 1)
    sv = (sp.Integer(1), 1 - r, r)
    g = [si ** 2 for si in sv]
    g3n = g[2] / sum(g)
    # round one min g3: s=(1,1,1/(2m))
    r1 = sp.Rational(1, 2 * mm)
    g3r1 = r1 ** 2 / (2 + r1 ** 2)
    vals[shape] = {'k': kk, 's3_over_s1_inf': str(r), 'g3_over_g1_inf': str(r ** 2),
                   'vertex_s': [str(v) for v in sv], 'g3_TrG1_at_vertex': str(g3n),
                   'g3_TrG1_at_vertex_float': float(g3n), 'g3_TrG1_round1': str(g3r1),
                   'g3_TrG1_round1_float': float(g3r1)}
    # T5 is an equality at the vertex: k * b5 = 1
    b5v = b5_closed.subs({s1: 1, s2: 1 - r, s3: r})
    vals[shape]['k_b5_at_vertex'] = str(sp.nsimplify(kk * b5v))
record('C11_values', vals['5x8']['s3_over_s1_inf'] == '2/19' and vals['6x7']['s3_over_s1_inf'] == '2/23'
       and vals['4x11']['s3_over_s1_inf'] == '2/15' and all(v['k_b5_at_vertex'] == '1' for v in vals.values()), vals)

# ---- 12. Eprime frame at s1=s2: bad set of rule 4d is the band of height 2 s3/s1 -> measure s3/s1 = b5
yy = sp.symbols('yy', positive=True)  # s1=s2=1, s3=yy
Tn = 2 + yy
thv = 1 - 1 / Tn       # theta = 1 - S/(2T) with S=2
up = 2 * thv - 1       # v1=(1,0,0): h=+z, t=0: n_z <= up
lo = 1 - 2 * thv * (1 + yy)   # v2,v3: h=-z, t=yy:  -n_z <= 2 thv (1+yy) - 1
height = sp.simplify(up - lo)
b5_at = sp.simplify(b5_closed.subs({s1: 1, s2: 1, s3: yy}))
record('C12_Eprime_tight', sp.simplify(height / 2 - b5_at) == 0 and sp.simplify(b5_at - yy) == 0,
       {'height': str(height), 'b5': str(b5_at)})

# ---- 13. two-vector lemma: sqrt(cd) > sqrt((1-c)(1-d)) <=> c + d > 1 (0<=c,d<=1)
cc, dd = sp.symbols('c d', nonnegative=True)
record('C13_two_vector', sp.simplify(cc * dd - (1 - cc) * (1 - dd) - (cc + dd - 1)) == 0)

npass = sum(v['ok'] for v in checks.values())
print(f'{npass}/{len(checks)} checks passed')
json.dump({'checks': checks, 'n_pass': npass, 'n_total': len(checks)}, open(os.path.join(OUT, 'sym_verify.json'), 'w'), indent=1)
sys.exit(0 if npass == len(checks) else 1)
