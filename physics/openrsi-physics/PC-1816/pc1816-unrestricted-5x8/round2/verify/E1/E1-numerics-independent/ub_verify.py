"""Re-check: closures of the 297 cg_sub columns as columns of the FULL 729-word covering LP."""
import json, numpy as np
from scipy.optimize import linprog
import e1lib as L
perms = json.load(open('sym_perms.json'))['perms']
orb, orbits = L.word_orbits(perms)
W0 = sorted(w for k in (0, 2, 4, 5, 6) for w in orbits[k])
cg = json.load(open('../../../e57/unresolved/cg_sub_02456.json'))
O1 = L.Oracle('SCS'); O2 = L.Oracle('CLARABEL')
cols, info = [], []
for hx in cg['cols']:
    T = sum(1 << W0[i] for i in L.bits(int(hx, 16)))
    E = L.gens_of(T)
    Tc = L.T_of(E)
    Ec = L.gens_of(Tc)
    assert Ec == E or (Ec & E) == E
    v1, _ = O1.value(Ec); v2, _ = O2.value(Ec, solver='CLARABEL')
    lp = L.lp_primal(Ec) if (Ec >> L.NL) == 0 else (None, None, None)
    cols.append(Tc); info.append((bin(Tc).count('1'), v1, v2, lp[0], lp[1], (Ec >> L.NL) != 0))
print('closure sizes: min %d max %d' % (min(i[0] for i in info), max(i[0] for i in info)))
print('oracle values SCS min %.2e, Clarabel min %.2e' % (min(i[1] for i in info), min(i[2] for i in info)))
print('line-only closures', sum(1 for i in info if not i[5]), 'LP-primal feasible among them', sum(1 for i in info if (not i[5]) and i[3]),
      'max residual', max((i[4] for i in info if i[3]), default=None))
A = np.zeros((L.NW, len(cols)))
for j, T in enumerate(cols):
    A[L.bits(T), j] = 1
print('words covered by some column:', int((A.sum(1) > 0).sum()), 'of', L.NW)
r = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(L.NW), bounds=[(0, None)] * len(cols), method='highs')
print('status', r.status, r.message, 'LP value', r.fun)
x = r.x
cov = A @ x
print('min coverage %.9f, sum x %.9f, columns used %d' % (cov.min(), x.sum(), int((x > 1e-9).sum())))
used = [j for j in range(len(cols)) if x[j] > 1e-9]
print('used column sizes', sorted(info[j][0] for j in used)[:10], '...', 'min oracle value over used SCS %.2e Clarabel %.2e' % (min(info[j][1] for j in used), min(info[j][2] for j in used)))
# exact rational check of the LP solution coverage after rounding x to rationals
from fractions import Fraction
xr = [Fraction(float(t)).limit_denominator(1000) for t in x]
covr = [sum(xr[j] for j in range(len(cols)) if (cols[j] >> w) & 1) for w in range(L.NW)]
print('rounded x: sum', sum(xr), 'min coverage', min(covr))
json.dump({'n_cols': len(cols), 'lp_status': int(r.status), 'lp_value': r.fun, 'min_coverage': float(cov.min()),
           'rounded_sum': str(sum(xr)), 'rounded_min_coverage': str(min(covr)),
           'min_scs_value': min(i[1] for i in info), 'min_clarabel_value': min(i[2] for i in info),
           'x': {str(j): str(xr[j]) for j in used}, 'cols_used_hex': {str(j): hex(cols[j]) for j in used}}, open('ub_verify.json', 'w'), indent=1)
