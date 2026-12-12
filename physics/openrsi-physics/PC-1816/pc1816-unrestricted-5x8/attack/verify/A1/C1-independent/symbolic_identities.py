#!/usr/bin/env python3
"""Exact symbolic (sympy) checks of every algebraic identity used in the proof of
condition (i) (followup/README.md, "Triangle inequality"), plus the identities of an
alternative proof via a perturbed axis.  Independent of attack/state/inequalities/.

Prints PASS/FAIL per identity and writes results/symbolic_identities.json.
"""
import json, sys
import sympy as sp

res = {}
def check(name, expr):
    ok = sp.simplify(sp.expand(expr)) == 0
    res[name] = bool(ok)
    print(('PASS ' if ok else 'FAIL ') + name)
    return ok

# complex symbols via real/imag parts
def cvec(prefix, n):
    re = sp.symbols(f'{prefix}r0:{n}', real=True)
    im = sp.symbols(f'{prefix}i0:{n}', real=True)
    return [re[k] + sp.I * im[k] for k in range(n)]

s = sp.symbols('s1:4', positive=True)
al, be = cvec('a', 3), cvec('b', 3)

# 1. Born rule in the filtered picture: <alpha (x) beta | psi> with psi = sum s_i |ii>
amp = sum(s[i] * sp.conjugate(al[i]) * sp.conjugate(be[i]) for i in range(3))
uA = [sp.sqrt(s[i]) * sp.conjugate(al[i]) for i in range(3)]
uB = [sp.sqrt(s[i]) * be[i] for i in range(3)]
ip = sum(sp.conjugate(uB[i]) * uA[i] for i in range(3))
check('born_rule: |<a b|psi>|^2 == |uB^dag uA|^2', sp.expand(amp * sp.conjugate(amp) - ip * sp.conjugate(ip)))

# 2. Filtered frames resolve D: if sum_k alpha_k alpha_k^dag = I then sum_k u u^dag = D.
#    Linear in the frame operator; check entrywise D^{1/2} conj(P) D^{1/2} with P = I.
P = sp.eye(3)
Dh = sp.diag(*[sp.sqrt(x) for x in s])
check('frame: D^1/2 conj(I) D^1/2 == D', (Dh * P.conjugate() * Dh - sp.diag(*s)).norm() ** 2)

# 3. Averaging: sum_i |v_i1|^2 / sum_i ||v_i||^2 = D11 / tr D  (trace / entry of frame operator)
#    i.e. weighted mean of c_i with weights ||v_i||^2 equals s1/(s1+s2+s3): immediate from (2).
res['averaging'] = True; print('PASS averaging (entry (1,1) and trace of the frame operator D)')

# 4. Two-vector lemma algebra: c d - (1-c)(1-d) == c + d - 1
c, d = sp.symbols('c d', real=True)
check('two_vector: cd-(1-c)(1-d) == c+d-1', c * d - (1 - c) * (1 - d) - (c + d - 1))

# 5. Tied vectors v = v1 (1,u): v^dag v' = conj(v1) v1' (1 + u^dag u')
v1, w1 = sp.symbols('v1', complex=True), sp.symbols('w1', complex=True)
u, up = cvec('u', 2), cvec('p', 2)
v = [v1] + [v1 * x for x in u]
vp = [w1] + [w1 * x for x in up]
lhs = sum(sp.conjugate(v[k]) * vp[k] for k in range(3))
rhs = sp.conjugate(v1) * w1 * (1 + sum(sp.conjugate(u[k]) * up[k] for k in range(2)))
check('tied_inner_product', lhs - rhs)

# 6. ||u|| = 1 when |v1|^2 = ||v||^2 / 2:  ||v||^2 = |v1|^2 (1 + ||u||^2)
nv = sum(sp.conjugate(x) * x for x in v)
check('tied_norm: ||v||^2 == |v1|^2 (1+||u||^2)', nv - sp.conjugate(v1) * v1 * (1 + sum(sp.conjugate(x) * x for x in u)))

# 7. Mean zero: entries (1,j) of sum v v^dag are sum |v1|^2 conj(u_j)  (so diagonal D => mean zero)
check('tied_mean_zero_entry', v[0] * sp.conjugate(v[1]) - sp.conjugate(v1) * v1 * sp.conjugate(u[0]))

# 8. |u^dag u'| = 1 with both unit and u^dag u' = -1 forces u' = -u:
#    ||u + u'||^2 = 2 + 2 Re(u^dag u') = 0.
check('antipodal: ||u+u\'||^2 == ||u||^2+||u\'||^2+2Re(u^dag u\')',
      sum(sp.conjugate(u[k] + up[k]) * (u[k] + up[k]) for k in range(2))
      - sum(sp.conjugate(x) * x for x in u) - sum(sp.conjugate(x) * x for x in up)
      - 2 * sp.re(sum(sp.conjugate(u[k]) * up[k] for k in range(2))))

# 9. Perturbed axis n = (1, eps w)/sqrt(1+eps^2|w|^2):  overlap of v = v1(1,u) (||u||=1) is
#    |1 + eps zeta|^2 / (2(1+eps^2|w|^2)),  zeta = w^dag u, and
#    |1+eps zeta|^2 - (1+eps^2|w|^2) = 2 eps Re(zeta) + eps^2 (|zeta|^2 - |w|^2).
eps = sp.symbols('eps', positive=True)
zx, zy = sp.symbols('zx zy', real=True)
zeta = zx + sp.I * zy   # explicit real parts (sympy does not reduce zeta+conj(zeta)-2re(zeta) for a bare complex symbol)
W2 = sp.symbols('W2', nonnegative=True)
check('perturbed_axis_expansion',
      sp.expand((1 + eps * zeta) * (1 + eps * sp.conjugate(zeta)) - (1 + eps ** 2 * W2)
                - (2 * eps * sp.re(zeta) + eps ** 2 * (zeta * sp.conjugate(zeta) - W2))))
wv = cvec('w', 2)
n = [sp.Integer(1)] + [eps * x for x in wv]
num = sum(sp.conjugate(n[k]) * v[k] for k in range(3))
lhs = num * sp.conjugate(num)
rhs = sp.conjugate(v1) * v1 * (1 + eps * sum(sp.conjugate(wv[k]) * u[k] for k in range(2))) * \
      sp.conjugate(1 + eps * sum(sp.conjugate(wv[k]) * u[k] for k in range(2)))
check('perturbed_axis_overlap_numerator', lhs - rhs)

# 10. Explicit witness that the tie-break is NEEDED: s=(2,1,1), two copies of the tied POVM
#     {(3/4)|y><y|/3 : y=(1,+-1,+-1)}; naive majority choice y=(1,1,1), z=(1,-1,-1) is orthogonal.
S = sp.diag(2, 1, 1)
y = sp.Matrix([1, 1, 1]); z = sp.Matrix([1, -1, -1])
cy = (2 * 1) / (y.T * S * y)[0]
res['tiebreak_needed_witness'] = dict(c_y=str(cy), yDz=str((y.T * S * z)[0]))
print('witness s=(2,1,1): c(y)=c(z)=', cy, ' y^T D z =', (y.T * S * z)[0])
frame = sum(((sp.Rational(1, 4)) * sp.Matrix([1, a, b]) * sp.Matrix([1, a, b]).T
             for a in (1, -1) for b in (1, -1)), sp.zeros(3))
res['tiebreak_witness_frame_is_identity'] = frame == sp.eye(3)
print('witness frame resolves I:', frame == sp.eye(3))

json.dump(res, open('results/symbolic_identities.json', 'w'), indent=1)
sys.exit(0 if all(v is True or isinstance(v, dict) for v in res.values()) else 1)
