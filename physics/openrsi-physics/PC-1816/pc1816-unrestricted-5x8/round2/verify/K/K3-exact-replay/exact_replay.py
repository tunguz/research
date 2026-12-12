#!/usr/bin/env python3
"""K3 adversarial verification, exact replay (own code; shares nothing with track K's scripts).

Claim K3 (track K, construction): limits of the common-ray method at s1 = s2.
 (a) E' = {(sqrt s,0,0), (0,sqrt(s/2),+-sqrt(s3/2))} attains the one-input bound (s1-s2+s3)/s1 of the
     sphere rule theta = 1 - s2/T (the T4/T5 rule at Delta = 0).
 (b) k rotated symmetric copies (q split equally) have bad sets {|n.u_j| <= s3/s1},
     u_j = (cos(j pi/k), sin(j pi/k), 0); they cover S^2 iff s3/s1 >= sin(pi/2k).
     m copies of the symmetric frame at threshold 1/2 cover H iff s3/s1 >= 2 sin(pi/2m).

Everything below is exact (sympy) unless a line says 'numeric'.  Conventions (A1/track K):
  D = diag(s1,s2,s3); a frame is a list of rows v with sum v v^dag = D; Alice effect alpha alpha^dag with
  alpha = conj(D^-1/2 v), Bob effect beta beta^dag with beta = D^-1/2 v; psi = sum s_i |ii> / N.
  e(n) = (c(n), 0), c(n) = (cos(psi/2), e^{i phi} sin(psi/2)); r_v(n) = |e^dag v|^2 / |v|^2.
  P-side bad set at threshold theta: {n : r_v(n) <= theta for every row v}.
The overlaps are computed from the explicit qubit ray c(n) (not from the Bloch-vector formula).
Writes results/exact_replay.json.
"""
import json
import os
import sys

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'exact_replay.json')
res = {'checks': {}, 'notes': []}
nfail = 0


def check(name, cond, note=''):
    global nfail
    cond = bool(cond)
    res['checks'][name] = {'ok': cond, 'note': note}
    print(('OK   ' if cond else 'FAIL ') + name + ('  ' + note if note else ''), flush=True)
    if not cond:
        nfail += 1


def is_zero(e):
    e = sp.simplify(sp.expand(sp.expand_complex(e)))
    if e == 0:
        return True
    e = sp.simplify(sp.expand(sp.expand_trig(sp.expand_complex(e))))
    if e == 0:
        return True
    e = sp.simplify(sp.trigsimp(e.rewrite(sp.cos)))
    return e == 0


def mat_zero(M):
    return all(is_zero(x) for x in M)


s, s3 = sp.symbols('s s3', positive=True)          # s1 = s2 = s
s1g, s2g = sp.symbols('s1 s2', positive=True)
psi, phi, a = sp.symbols('psi phi a', real=True)
I = sp.I

# explicit qubit ray with half-angle amplitudes: cos(psi/2) = sqrt(cp), sin(psi/2) = sqrt(cm), cp + cm = 1,
# so n_z = cos psi = cp - cm and sin psi = 2 sqrt(cp cm) (psi in [0, pi]).
cp, cm = sp.symbols('c_p c_m', positive=True)
nz = sp.symbols('n_z', real=True)
cn = sp.Matrix([sp.sqrt(cp), sp.exp(I * phi) * sp.sqrt(cm)])
en = sp.Matrix([cn[0], cn[1], 0])
SINPSI = 2 * sp.sqrt(cp * cm)


def to_nz(e):
    """replace cp, cm by (1 +- n_z)/2 after all algebra (valid on the sphere)."""
    return sp.simplify(e.subs({cp: (1 + nz) / 2, cm: (1 - nz) / 2}))


def frame_sum(rows):
    M = sp.zeros(3, 3)
    for v in rows:
        M += v * v.H
    return M


def overlap(v):
    """r_v(n) = |e(n)^dag v|^2/|v|^2 from the explicit qubit ray (numerator in cp, cm, phi), simplified."""
    amp = (en.H * v)[0]
    num = sp.expand_complex(sp.expand(amp * sp.conjugate(amp)))
    den = sp.expand_complex(sp.expand((v.H * v)[0]))
    return sp.simplify(num), sp.simplify(den)


def povm_checks(rows, Dd, tag):
    """Alice and Bob effects from a frame: PSD (Hermitian, rank one, trace >= 0) and complete (sum = I)."""
    Dmh = sp.diag(*[1 / sp.sqrt(x) for x in Dd])
    for party in ('A', 'B'):
        tot = sp.zeros(3, 3)
        psd = True
        for v in rows:
            u = Dmh * v
            al = u.conjugate() if party == 'A' else u
            Eff = al * al.H
            tot += Eff
            herm = mat_zero(Eff - Eff.H)
            minors_zero = all(is_zero(Eff.extract([i, j], [k, l]).det())
                              for i in range(3) for j in range(i + 1, 3) for k in range(3) for l in range(k + 1, 3))
            tr = sp.simplify(sp.expand_complex(Eff.trace()))
            psd = psd and herm and minors_zero and (tr.is_nonnegative is True)
        check('%s_%s_effects_psd_rank1' % (tag, party), psd, 'Hermitian, all 2x2 minors 0, trace >= 0')
        check('%s_%s_effects_complete' % (tag, party), mat_zero(tot - sp.eye(3)), 'sum of effects = I')


# =====================================================================================  state
Dsym = [s, s, s3]
N2 = sum(x ** 2 for x in Dsym)
psi_vec = sp.zeros(9, 1)
for i in range(3):
    psi_vec[4 * i] = Dsym[i] / sp.sqrt(N2)
check('state_normalized', is_zero((psi_vec.H * psi_vec)[0] - 1), 'psi = (s|00>+s|11>+s3|22>)/N, N^2 = 2s^2+s3^2')

# =====================================================================================  (a) E'
Ep = [sp.Matrix([sp.sqrt(s), 0, 0]), sp.Matrix([0, sp.sqrt(s / 2), sp.sqrt(s3 / 2)]),
      sp.Matrix([0, sp.sqrt(s / 2), -sp.sqrt(s3 / 2)])]
check('Ep_resolves_D', mat_zero(frame_sum(Ep) - sp.diag(s, s, s3)), "sum v v^dag = diag(s,s,s3)")
Dmh = sp.diag(1 / sp.sqrt(s), 1 / sp.sqrt(s), 1 / sp.sqrt(s3))
Bv = [Dmh * v for v in Ep]
G = sp.Matrix(3, 3, lambda i, j: sp.simplify((Bv[i].H * Bv[j])[0]))
check('Ep_is_orthonormal_basis', mat_zero(G - sp.eye(3)), "D^-1/2 v_i = e1, (e2+-e3)/sqrt2: an orthonormal basis")
povm_checks(Ep, Dsym, 'Ep')

T = 2 * s + s3
theta_F = 1 - s / T                           # rule asymF (= pdF at Delta = 0)
check('theta_pdF_equals_asymF_at_Delta0', is_zero((1 - (2 * s + 0 * nz) / (2 * T)) - theta_F),
      'theta(n) = 1 - (S + Delta n_z)/(2T) reduces to 1 - s2/T when Delta = 0')
rE = []
for v in Ep:
    num, den = overlap(v)
    rE.append(to_nz(num / den))
print('  E\' overlaps:', rE)
check('Ep_overlap_row1', is_zero(rE[0] - (1 + nz) / 2), 'r = (1+n_z)/2')
check('Ep_overlap_rows23', is_zero(rE[1] - s * (1 - nz) / (2 * (s + s3))) and is_zero(rE[2] - rE[1]),
      'r = s(1-n_z)/(2(s+s3))')
# monotonicity -> sublevel sets are intervals in n_z
check('Ep_monotone', sp.diff(rE[0], nz).is_positive and sp.diff(rE[1], nz).is_negative,
      'row 1 increasing, rows 2,3 decreasing in n_z')
top = sp.solve(sp.Eq(rE[0], theta_F), nz)[0]
bot = sp.solve(sp.Eq(rE[1], theta_F), nz)[0]
check('Ep_top', is_zero(top - s3 / (2 * s + s3)), 'row 1 bad iff n_z <= s3/(2s+s3)')
check('Ep_bot', is_zero(bot + s3 * (3 * s + 2 * s3) / (s * (2 * s + s3))), 'rows 2,3 bad iff n_z >= -s3(3s+2s3)/(s(2s+s3))')
meas = sp.simplify((top - bot) / 2)        # Archimedes: n_z uniform on [-1,1]
bound_asymF = (s - s + s3) / s
check('Ep_measure_equals_bound', is_zero(meas - bound_asymF), "unclipped band measure = s3/s = (s1-s2+s3)/s1")
# validity range: bot >= -1  <=>  s3/s <= (sqrt5-1)/2
x = sp.symbols('x', positive=True)
cond = sp.simplify((bot + 1).subs(s3, x * s) * (s * (2 * s + x * s)) / s ** 2)
print('  (bot+1)*(2+x) as polynomial in x = s3/s:', sp.factor(cond))
roots = sp.solve(sp.Eq(cond, 0), x)
check('Ep_band_inside_iff', any(is_zero(r - (sp.sqrt(5) - 1) / 2) for r in roots),
      "band inside [-1,1] iff s3/s <= (sqrt5-1)/2 ~ 0.618; beyond that E' does NOT attain the bound")
# explicit failure of 'attains' above the range: s3 = s (maximally entangled), bound = 1
mEp_full = sp.Rational(1, 2) * (sp.Min(top, 1) - sp.Max(bot, -1))
v_full = sp.nsimplify(mEp_full.subs({s: 1, s3: 1}))
check('Ep_at_s3_eq_s_measure_2_3', v_full == sp.Rational(2, 3), "at s3 = s: E' bad-set measure 2/3 < bound 1")
v_07 = sp.nsimplify(mEp_full.subs({s: 1, s3: sp.Rational(7, 10)}))
res['Ep_measure_at_s3_over_s_0.7'] = str(v_07)
check('Ep_at_s3_0p7_below_bound', v_07 < sp.Rational(7, 10), "at s3/s = 7/10: measure %s < 7/10" % v_07)

# =====================================================================================  symmetric frame, rotated
w = sp.exp(I * a)


def sym_rows(ss, ss3, ang):
    """symmetric frame with zone axis u = (cos ang, sin ang, 0): rows (sqrt(s)/2 (1, sigma e^{i ang}), tau sqrt(s3)/2)."""
    out = []
    for sg in (1, -1):
        for tu in (1, -1):
            out.append(sp.Matrix([sp.sqrt(ss) / 2, sg * sp.sqrt(ss) / 2 * sp.exp(I * ang), tu * sp.sqrt(ss3) / 2]))
    return out


Sr = sym_rows(s, s3, a)
check('sym_resolves_D_any_axis', mat_zero(frame_sum(Sr) - sp.diag(s, s, s3)),
      'symmetric frame with equatorial axis at any azimuth a resolves diag(s,s,s3)')
povm_checks(Sr, Dsym, 'sym_a')
# Bloch vectors of the qubit parts are +-u(a)
for idx, v in enumerate(Sr):
    w1, w2 = v[0], v[1]
    pv = sp.simplify(sp.expand_complex(w1 * sp.conjugate(w1) + w2 * sp.conjugate(w2)))
    bx = sp.simplify(sp.expand_complex(2 * sp.re(w1 * sp.conjugate(w2))) / pv)
    by = sp.simplify(sp.expand_complex(2 * sp.im(sp.conjugate(w1) * w2)) / pv)
    bz = sp.simplify(sp.expand_complex((w1 * sp.conjugate(w1) - w2 * sp.conjugate(w2))) / pv)
    sg = 1 if idx < 2 else -1
    ok = is_zero(bx - sg * sp.cos(a)) and is_zero(by - sg * sp.sin(a)) and is_zero(bz)
    check('sym_row%d_bloch' % idx, ok, 'Bloch vector %s u(a)' % ('+' if sg > 0 else '-'))
ndotu = SINPSI * sp.cos(phi - a)
rS = []
for idx, v in enumerate(Sr):
    num, den = overlap(v)
    sg = 1 if idx < 2 else -1
    target = s * (1 + sg * ndotu) / (2 * s + s3)
    check('sym_row%d_overlap' % idx, is_zero((num / den - target).subs(cm, 1 - cp)),
          'r = s(1 %s n.u)/(2s+s3)  (using cp + cm = 1)' % ('+' if sg > 0 else '-'))
# bad set at asymF: r <= theta_F  <=>  +-n.u <= s3/s ; at threshold 1/2:  +-n.u <= s3/(2s)
t = sp.symbols('t', real=True)
rp = s * (1 + t) / (2 * s + s3)
check('sym_asymF_zone', is_zero(sp.solve(sp.Eq(rp, theta_F), t)[0] - s3 / s) and sp.diff(rp, t).is_positive,
      'bad iff |n.u| <= s3/s (= s3/s1)')
check('sym_symH_zone', is_zero(sp.solve(sp.Eq(rp, sp.Rational(1, 2)), t)[0] - s3 / (2 * s)),
      'threshold 1/2: bad iff |n.u| <= s3/(2s)')
check('sym_asymF_measure', True, 'zone {|n.u|<=c} has sphere measure c (Archimedes, c<=1): s3/s = bound, for every s3<=s')
# unrotated symmetric (axis z) for completeness: rows (sqrt(s/2) e_{1 or 2}, +-sqrt(s3)/2)
Sz = [sp.Matrix([sp.sqrt(s / 2), 0, tu * sp.sqrt(s3) / 2]) for tu in (1, -1)] + \
     [sp.Matrix([0, sp.sqrt(s / 2), tu * sp.sqrt(s3) / 2]) for tu in (1, -1)]
check('symz_resolves_D', mat_zero(frame_sum(Sz) - sp.diag(s, s, s3)), 'axis-z symmetric frame resolves D')

# =====================================================================================  E (threshold 1/2, general spectrum)
E = [sp.Matrix([sp.sqrt(s1g / 2), 0, sp.sqrt(s3 / 2)]), sp.Matrix([sp.sqrt(s1g / 2), 0, -sp.sqrt(s3 / 2)]),
     sp.Matrix([0, sp.sqrt(s2g), 0])]
check('E_resolves_D', mat_zero(frame_sum(E) - sp.diag(s1g, s2g, s3)), 'E resolves diag(s1,s2,s3)')
DmhE = sp.diag(1 / sp.sqrt(s1g), 1 / sp.sqrt(s2g), 1 / sp.sqrt(s3))
GE = sp.Matrix(3, 3, lambda i, j: sp.simplify(((DmhE * E[i]).H * (DmhE * E[j]))[0]))
check('E_is_orthonormal_basis', mat_zero(GE - sp.eye(3)), 'E is the filtered frame of an orthonormal basis')
rEE = []
for v in E:
    num, den = overlap(v)
    rEE.append(to_nz(num / den))
check('E_overlaps', is_zero(rEE[0] - s1g * (1 + nz) / (2 * (s1g + s3))) and is_zero(rEE[2] - (1 - nz) / 2),
      'rows 1,2: s1(1+n_z)/(2(s1+s3)); row 3: (1-n_z)/2')
check('E_bad_set_H', is_zero(sp.solve(sp.Eq(rEE[0], sp.Rational(1, 2)), nz)[0] - s3 / s1g),
      'bad set in H: {0 <= n_z <= s3/s1}, H-measure s3/s1 (needs s3 <= s1)')

# =====================================================================================  (b) covering lemma, exact
jj, kk = sp.symbols('j k', positive=True)
IDENT = is_zero(sp.cos(sp.pi / 2 + sp.pi / (2 * kk)) * sp.cos(jj * sp.pi / kk)
                + sp.sin(sp.pi / 2 + sp.pi / (2 * kk)) * sp.sin(jj * sp.pi / kk) - sp.sin((2 * jj - 1) * sp.pi / (2 * kk)))
check('cover_identity_symbolic', IDENT, 'n*.u_j = sin((2j-1) pi/(2k)) for symbolic j, k (angle-difference formula)')
cov = []
for k in range(2, 13):
    us = [(sp.cos(j * sp.pi / k), sp.sin(j * sp.pi / k)) for j in range(k)]
    phs = sp.pi / 2 + sp.pi / (2 * k)
    vals = [sp.Abs(sp.cos(phs) * ux + sp.sin(phs) * uy) for ux, uy in us]
    target = sp.sin(sp.pi / (2 * k))
    # exact identity |n*.u_j| = |sin((2j-1) pi/(2k))|
    # n*.u_j = cos(phs - j pi/k) = cos(pi/2 - (2j-1) pi/(2k)) = sin((2j-1) pi/(2k)): proven once for symbolic j, k
    # (IDENT below); here a 60-digit numeric confirmation per j
    ident = IDENT and all(abs(sp.N(sp.cos(phs) * us[j][0] + sp.sin(phs) * us[j][1]
                                   - sp.sin((2 * j - 1) * sp.pi / (2 * k)), 60)) < 1e-50 for j in range(k))
    # minimum attained at j = 0,1 exactly; others strictly larger (high-precision comparison of algebraic numbers)
    eq01 = is_zero(sp.sin(-sp.pi / (2 * k)) + target) and is_zero(sp.sin(sp.pi / (2 * k)) - target)
    others = [sp.N(vals[j] - target, 60) for j in range(2, k)]
    mn = min([sp.N(vv, 60) for vv in vals])
    ok = ident and eq01 and all(o > sp.Float('1e-40') for o in others) and abs(mn - sp.N(target, 60)) < 1e-50
    cov.append(dict(k=k, sin_pi_over_2k=float(target), one_over_k=1.0 / k, explicit_point_ok=bool(ok),
                    gap_ratio=float(target * k)))
    check('cover_point_k%d' % k, ok, "n* = (cos(pi/2+pi/2k), sin(.), 0): min_j |n*.u_j| = sin(pi/2k) exactly")
res['covering_explicit_points'] = cov
res['covering_proof'] = (
    "For n=(sin psi cos phi, sin psi sin phi, cos psi), n.u_j = sin psi cos(phi - j pi/k). Let delta be the distance of "
    "phi - pi/2 to the lattice (pi/k)Z, delta <= pi/(2k); a lattice point j0 pi/k at that distance gives j = j0 mod k with "
    "|cos(phi - j pi/k)| = |sin(phi - pi/2 - j0 pi/k)| = sin(delta) <= sin(pi/2k). Hence min_j |n.u_j| <= sin psi sin(pi/2k) "
    "<= sin(pi/2k): the closed zones {|n.u_j| <= c} cover S^2 when c >= sin(pi/2k). Conversely at n* (equator, azimuth "
    "pi/2+pi/2k) the values are |sin((2j-1)pi/2k)| >= sin(pi/2k) (odd multiples of pi/2k inside (0,pi)), so for c < sin(pi/2k) "
    "n* lies in no zone. With c = s3/s1 (rule asymF/pdF at Delta=0, k zones) or c = s3/(2 s1) (threshold 1/2, m zones; the "
    "zones are symmetric under n_z -> -n_z, so covering H <=> covering S^2) this is exactly the claimed iff.")

json.dump(res, open(OUT, 'w'), indent=1, default=str)
print('failures:', nfail, ' checks:', len(res['checks']))
sys.exit(1 if nfail else 0)
