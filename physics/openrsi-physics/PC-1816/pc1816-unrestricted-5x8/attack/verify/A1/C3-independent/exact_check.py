#!/usr/bin/env python3
"""Independent EXACT re-check of claim C3 (common frame representation).

Claim: for |psi> = sum_i s_i |ii> (Schmidt amplitudes s_i >= 0), Alice rank-one
effect alpha alpha^dag, Bob rank-one effect beta beta^dag,
    p = <psi| (alpha alpha^dag) (x) (beta beta^dag) |psi> = |u_B^dag u_A|^2,
    u_A = D^{1/2} conj(alpha),  u_B = D^{1/2} beta,  D = diag(s),
and every filtered frame (rank-one refinement of a POVM) obeys sum u u^dag = D
for BOTH parties. Conjugation is needed for the Born rule / zero pattern but not
for the frame identity.

Written from scratch (no code from attack/state/inequalities is imported).
Parts:
  S  symbolic (sympy) identities with fully general complex vectors / matrices
  G  exact Gaussian-rational random instances: a GENERAL pure state
     Psi = U_A diag(s) U_B^T with exact Cayley unitaries, exact POVMs from exact
     isometries (effects of rank 0..3), arbitrary non-orthogonal rank-one
     refinements; Born rule evaluated by the 4-index sum on Psi (no frames).
  E  exact zero-pattern counts with Eisenstein rays (Z[omega]) at several
     spectra: the frame rule reproduces every Born zero; the unconjugated rule
     changes the zero pattern.
Writes results/exact_check.json.
"""
import itertools
import json
import os
import random
import sys
import time
from fractions import Fraction as Fr

import sympy as sp
from sympy.physics.quantum import TensorProduct

HERE = os.path.dirname(os.path.abspath(__file__))


# ============================================================ S: symbolic part
def symbolic_part():
    out = {}
    t = sp.symbols('t1:4', real=True, nonnegative=True)   # t_i = sqrt(s_i)
    s = [ti ** 2 for ti in t]
    ar = sp.symbols('ar1:4', real=True)
    ai = sp.symbols('ai1:4', real=True)
    br = sp.symbols('br1:4', real=True)
    bi = sp.symbols('bi1:4', real=True)
    alpha = sp.Matrix([ar[k] + sp.I * ai[k] for k in range(3)])
    beta = sp.Matrix([br[k] + sp.I * bi[k] for k in range(3)])
    e = [sp.Matrix([1 if j == i else 0 for j in range(3)]) for i in range(3)]
    psi = sp.zeros(9, 1)
    for i in range(3):
        psi += s[i] * TensorProduct(e[i], e[i])           # Alice factor first
    Dh = sp.diag(*t)
    D = sp.diag(*s)

    amp = sp.expand((TensorProduct(alpha, beta).H * psi)[0])   # <alpha (x) beta|psi>
    uA = Dh * alpha.conjugate()
    uB = Dh * beta
    ip = sp.expand((uB.H * uA)[0])
    out['S1_amplitude_equals_uBdag_uA'] = sp.expand(amp - ip) == 0

    # Born probability for rank-one effects
    M = TensorProduct(alpha * alpha.H, beta * beta.H)
    p = sp.expand((psi.H * M * psi)[0])
    out['S2_prob_equals_abs2'] = sp.expand(p - sp.expand(ip * sp.conjugate(ip))) == 0

    # bilinear form for ARBITRARY 3x3 complex A, B (so rank-one sums add up)
    Ar = sp.Matrix(3, 3, lambda i, j: sp.Symbol('Ar%d%d' % (i, j), real=True)
                   + sp.I * sp.Symbol('Ai%d%d' % (i, j), real=True))
    Br = sp.Matrix(3, 3, lambda i, j: sp.Symbol('Br%d%d' % (i, j), real=True)
                   + sp.I * sp.Symbol('Bi%d%d' % (i, j), real=True))
    pAB = sp.expand((psi.H * TensorProduct(Ar, Br) * psi)[0])
    bil = sp.expand(sum(s[i] * s[j] * Ar[i, j] * Br[i, j] for i in range(3) for j in range(3)))
    out['S3_bilinear_form_sum_ij_si_sj_Aij_Bij'] = sp.expand(pAB - bil) == 0

    # frame identities (pointwise; summation over a POVM refinement is linear)
    FA = (uA * uA.H - Dh * (alpha * alpha.H).conjugate() * Dh).expand()
    FB = (uB * uB.H - Dh * (beta * beta.H) * Dh).expand()
    out['S4_uA_uAdag_eq_Dh_conj(aa^dag)_Dh'] = FA == sp.zeros(3, 3)
    out['S4_uB_uBdag_eq_Dh_bb^dag_Dh'] = FB == sp.zeros(3, 3)
    out['S4_Dh_conj(I)_Dh_eq_D'] = (Dh * sp.eye(3).conjugate() * Dh - D) == sp.zeros(3, 3)

    # unconjugated variant: frame identity still pointwise Dh aa^dag Dh -> sums to D
    uAw = Dh * alpha
    FAw = (uAw * uAw.H - Dh * (alpha * alpha.H) * Dh).expand()
    out['S5_noconj_frame_pointwise_Dh_aa^dag_Dh'] = FAw == sp.zeros(3, 3)
    ipw = sp.expand((uB.H * uAw)[0])
    out['S5_noconj_amplitude_identically_equal'] = sp.expand(amp - ipw) == 0
    # conjugation on Bob's side instead: amplitude becomes conj(amp), same modulus
    uA2 = Dh * alpha
    uB2 = Dh * beta.conjugate()
    ip2 = sp.expand((uB2.H * uA2)[0])
    out['S6_conj_on_Bob_gives_conj_amplitude'] = sp.expand(ip2 - sp.conjugate(amp)) == 0
    # wrong metric (probabilities s_i^2 instead of amplitudes in D)
    uA3 = D * alpha.conjugate()
    uB3 = D * beta
    ip3 = sp.expand((uB3.H * uA3)[0])
    out['S7_D_of_squares_amplitude_identically_equal'] = sp.expand(amp - ip3) == 0
    # explicit exact counterexample to the unconjugated rule (zero pattern flips)
    sub = {t[0]: 1, t[1]: 1, t[2]: 1, ar[0]: 1, ai[0]: 0, ar[1]: 0, ai[1]: 1, ar[2]: 0, ai[2]: 0,
           br[0]: 1, bi[0]: 0, br[1]: 0, bi[1]: 1, br[2]: 0, bi[2]: 0}
    out['S8_example_alpha=beta=(1,i,0),s=(1,1,1)'] = dict(
        true_amplitude=str(sp.simplify(amp.subs(sub))),
        noconj_amplitude=str(sp.simplify(ipw.subs(sub))))
    return out


# ============================================================ Gaussian rationals
class GQ:
    __slots__ = ('re', 'im')

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Fr) else Fr(re)
        self.im = im if isinstance(im, Fr) else Fr(im)

    def __add__(self, o):
        o = gq(o)
        return GQ(self.re + o.re, self.im + o.im)
    __radd__ = __add__

    def __sub__(self, o):
        o = gq(o)
        return GQ(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        o = gq(o)
        return GQ(o.re - self.re, o.im - self.im)

    def __mul__(self, o):
        o = gq(o)
        return GQ(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__

    def __neg__(self):
        return GQ(-self.re, -self.im)

    def conj(self):
        return GQ(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def inv(self):
        n = self.abs2()
        return GQ(self.re / n, -self.im / n)

    def __truediv__(self, o):
        return self * gq(o).inv()

    def iszero(self):
        return self.re == 0 and self.im == 0

    def __eq__(self, o):
        o = gq(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))


def gq(x):
    return x if isinstance(x, GQ) else GQ(x, 0)


Z = GQ(0, 0)
ONE = GQ(1, 0)


def mat(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def mmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum((A[i][l] * B[l][j] for l in range(k)), Z) for j in range(m)] for i in range(n)]


def dag(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def eye(n):
    return mat(n, n, lambda i, j: ONE if i == j else Z)


def inv(A):
    n = len(A)
    M = [row[:] + eye(n)[i] for i, row in enumerate(A)]
    for c in range(n):
        piv = next(r for r in range(c, n) if not M[r][c].iszero())
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c].inv()
        M[c] = [x * pv for x in M[c]]
        for r in range(n):
            if r != c and not M[r][c].iszero():
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def exact_rank(A):
    M = [row[:] for row in A]
    n, m = len(M), len(M[0])
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, n) if not M[i][c].iszero()), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c].inv()
        M[r] = [x * pv for x in M[r]]
        for i in range(n):
            if i != r and not M[i][c].iszero():
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def is_identity(A):
    n = len(A)
    return all(A[i][j] == (ONE if i == j else Z) for i in range(n) for j in range(n))


def rand_gq(rng, R=3):
    return GQ(rng.randint(-R, R), rng.randint(-R, R))


def cayley_unitary(n, rng):
    """U = (I-K)(I+K)^{-1} for random skew-Hermitian Gaussian-integer K: exactly unitary."""
    K = mat(n, n, lambda i, j: Z)
    for i in range(n):
        K[i][i] = GQ(0, rng.randint(-3, 3))
        for j in range(i + 1, n):
            z = rand_gq(rng, 2)
            K[i][j] = z
            K[j][i] = -z.conj()
    IpK = [[(ONE if i == j else Z) + K[i][j] for j in range(n)] for i in range(n)]
    ImK = [[(ONE if i == j else Z) - K[i][j] for j in range(n)] for i in range(n)]
    U = mmul(ImK, inv(IpK))
    assert is_identity(mmul(dag(U), U))
    return U


def exact_povm(rng):
    """POVM on C^3 from an exact isometry: rows of the first 3 columns of an n x n unitary.

    Returns list of effects, each given as list of rank-one vectors alpha with
    sum over everything alpha alpha^dag = I exactly. Effects may be empty (zero
    effect) or have 1..3 (or more) vectors; vectors of one effect are then
    re-mixed by an exact unitary so the refinement is non-orthogonal / arbitrary.
    """
    n = rng.randint(3, 6)
    U = cayley_unitary(n, rng)
    rows = [[U[r][c].conj() for c in range(3)] for r in range(n)]   # alpha_r = conj(W_r)
    # random grouping into effects (some empty)
    n_eff = rng.randint(2, n + 1)
    groups = [[] for _ in range(n_eff)]
    for r in range(n):
        groups[rng.randrange(n_eff)].append(rows[r])
    effects = []
    for g in groups:
        if len(g) >= 2 and rng.random() < 0.7:
            # remix: vectors v'_k = sum_j g_j V_jk with V unitary k x k -> same sum v v^dag
            V = cayley_unitary(len(g), rng)
            g = [[sum((g[j][c] * V[j][k] for j in range(len(g))), Z) for c in range(3)]
                 for k in range(len(g))]
        effects.append(g)
    # check completeness exactly
    S = mat(3, 3, lambda i, j: Z)
    for g in effects:
        for a in g:
            for i in range(3):
                for j in range(3):
                    S[i][j] = S[i][j] + a[i] * a[j].conj()
    assert is_identity(S)
    return effects


def effect_matrix(g):
    E = mat(3, 3, lambda i, j: Z)
    for a in g:
        for i in range(3):
            for j in range(3):
                E[i][j] = E[i][j] + a[i] * a[j].conj()
    return E


def born_general(Psi, A, B):
    """<psi|A (x) B|psi> for |psi> = sum_ij Psi_ij |i>|j>: sum conj(Psi_ij) A_ik B_jl Psi_kl."""
    tot = Z
    for i in range(3):
        for j in range(3):
            cij = Psi[i][j].conj()
            if cij.iszero():
                continue
            for k in range(3):
                if A[i][k].iszero():
                    continue
                for l in range(3):
                    tot = tot + cij * A[i][k] * B[j][l] * Psi[k][l]
    return tot


def matvec(M, v):
    return [sum((M[i][j] * v[j] for j in range(len(v))), Z) for i in range(len(M))]


def inner(u, v):  # u^dag v
    return sum((u[i].conj() * v[i] for i in range(len(u))), Z)


def gaussian_rational_part(n_instances=60, seed=91357):
    rng = random.Random(seed)
    spectra_t = [(1, 1, 1), (2, 1, 1), (3, 2, 1), (1, 1, 0), (2, 1, 0), (1, 0, 0), (5, 3, 3),
                 (Fr(7, 3), Fr(1, 2), Fr(1, 5)), (4, 4, 1), (1, Fr(1, 26), Fr(1, 26))]
    stats = dict(instances=0, spectra=[[str(x) for x in tt] for tt in spectra_t], outcome_pairs=0,
                 rank1_pairs=0, frame_checks=0, frame_identity_failures=0,
                 born_mismatches=0, noconj_frame_identity_failures=0,
                 noconj_born_mismatching_pairs=0, conj_on_bob_mismatches=0,
                 effect_refinement_sizes_seen={}, effect_matrix_ranks_seen={}, zero_pattern_constructed=0,
                 zero_pattern_true_zero=0, zero_pattern_noconj_nonzero=0)
    for inst in range(n_instances):
        tt = spectra_t[inst % len(spectra_t)]
        t = [Fr(x) for x in tt]
        s = [x * x for x in t]
        UA = cayley_unitary(3, rng)
        UB = cayley_unitary(3, rng)
        # general pure state Psi = U_A diag(s) U_B^T
        Psi = mmul(mmul(UA, mat(3, 3, lambda i, j: GQ(s[i]) if i == j else Z)),
                   [[UB[j][i] for j in range(3)] for i in range(3)])
        UAd, UBd = dag(UA), dag(UB)
        Apovms = [exact_povm(rng) for _ in range(2)]
        Bpovms = [exact_povm(rng) for _ in range(2)]
        # filtered frames in the Schmidt basis: alpha' = U_A^dag alpha, beta' = U_B^dag beta
        def frame(povm, side, conj_on):
            labs, vecs = [], []
            for lab, g in enumerate(povm):
                for a in g:
                    ap = matvec(UAd if side == 'A' else UBd, a)
                    if conj_on:
                        ap = [x.conj() for x in ap]
                    u = [GQ(t[i]) * ap[i] for i in range(3)]
                    labs.append(lab)
                    vecs.append(u)
            return labs, vecs

        def resolves_D(vecs):
            S = mat(3, 3, lambda i, j: Z)
            for u in vecs:
                for i in range(3):
                    for j in range(3):
                        S[i][j] = S[i][j] + u[i] * u[j].conj()
            return all(S[i][j] == (GQ(s[i]) if i == j else Z) for i in range(3) for j in range(3))

        FA = [frame(P, 'A', True) for P in Apovms]
        FAw = [frame(P, 'A', False) for P in Apovms]
        FB = [frame(Q, 'B', False) for Q in Bpovms]
        FA2 = [frame(P, 'A', False) for P in Apovms]       # conj moved to Bob
        FB2 = [frame(Q, 'B', True) for Q in Bpovms]
        for _, V in FA + FB + FB2:
            stats['frame_checks'] += 1
            if not resolves_D(V):
                stats['frame_identity_failures'] += 1
        for _, V in FAw:
            if not resolves_D(V):
                stats['noconj_frame_identity_failures'] += 1
        for P in Apovms + Bpovms:
            for g in P:
                r1 = str(len(g))
                rk = str(exact_rank(effect_matrix(g)))
                stats['effect_refinement_sizes_seen'][r1] = stats['effect_refinement_sizes_seen'].get(r1, 0) + 1
                stats['effect_matrix_ranks_seen'][rk] = stats['effect_matrix_ranks_seen'].get(rk, 0) + 1
        for x, P in enumerate(Apovms):
            la, VA = FA[x]
            _, VAw = FAw[x]
            _, VA2 = FA2[x]
            for y, Q in enumerate(Bpovms):
                lb, VB = FB[y]
                _, VB2 = FB2[y]
                for a, ga in enumerate(P):
                    EA = effect_matrix(ga)
                    for b, gb in enumerate(Q):
                        EB = effect_matrix(gb)
                        pt = born_general(Psi, EA, EB)
                        ia = [k for k, l in enumerate(la) if l == a]
                        ib = [k for k, l in enumerate(lb) if l == b]
                        pf = sum((inner(VB[l], VA[k]).abs2() for k in ia for l in ib), Fr(0))
                        pw = sum((inner(VB[l], VAw[k]).abs2() for k in ia for l in ib), Fr(0))
                        p2 = sum((inner(VB2[l], VA2[k]).abs2() for k in ia for l in ib), Fr(0))
                        stats['outcome_pairs'] += 1
                        stats['rank1_pairs'] += len(ia) * len(ib)
                        if not (pt.im == 0 and pt.re == pf):
                            stats['born_mismatches'] += 1
                        if pw != pf:
                            stats['noconj_born_mismatching_pairs'] += 1
                        if p2 != pf:
                            stats['conj_on_bob_mismatches'] += 1
        # constructed exact zeros: beta' chosen with u_B perpendicular to u_A
        for x in range(len(Apovms)):
            la, VA = FA[x]
            _, VAw = FAw[x]
            for k, uA in enumerate(VA):
                if all(v.iszero() for v in uA):
                    continue
                if t[2] != 0:
                    c = [rand_gq(rng), rand_gq(rng), rand_gq(rng)]
                    ca = [v.conj() for v in uA]
                    w = [ca[1] * c[2] - ca[2] * c[1], ca[2] * c[0] - ca[0] * c[2], ca[0] * c[1] - ca[1] * c[0]]
                    if all(v.iszero() for v in w):
                        continue
                    bp = [w[i] / GQ(t[i]) for i in range(3)]
                elif t[1] != 0:
                    w1, w2 = uA[1].conj(), -uA[0].conj()
                    if w1.iszero() and w2.iszero():
                        continue
                    bp = [w1 / GQ(t[0]), w2 / GQ(t[1]), rand_gq(rng)]
                else:
                    continue
                beta = matvec(UB, bp)               # physical Bob vector
                alpha = matvec(UA, [v.conj() / GQ(t[i]) if t[i] != 0 else Z for i, v in enumerate(uA)])
                # reconstruct physical alpha only when t has full rank (otherwise kernel part unknown)
                if t[2] == 0:
                    a_phys = None
                else:
                    a_phys = alpha
                if a_phys is None:
                    # use the original alpha from the POVM instead
                    idx = 0
                    for lab, g in enumerate(Apovms[x]):
                        for a in g:
                            if idx == k:
                                a_phys = a
                            idx += 1
                EA = [[a_phys[i] * a_phys[j].conj() for j in range(3)] for i in range(3)]
                EB = [[beta[i] * beta[j].conj() for j in range(3)] for i in range(3)]
                pt = born_general(Psi, EA, EB)
                stats['zero_pattern_constructed'] += 1
                if pt.iszero():
                    stats['zero_pattern_true_zero'] += 1
                uBw = [GQ(t[i]) * bp[i] for i in range(3)]
                if not inner(uBw, VAw[k]).iszero():
                    stats['zero_pattern_noconj_nonzero'] += 1
        stats['instances'] += 1
    return stats


# ============================================================ Eisenstein rays (exact zero pattern)
class ZW:
    """a + b*w with w = exp(i pi/3), w^2 = w - 1, conj(w) = 1 - w."""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a, self.b = a, b

    def __add__(self, o):
        return ZW(self.a + o.a, self.b + o.b)

    def __mul__(self, o):
        a, b, c, d = self.a, self.b, o.a, o.b
        return ZW(a * c - b * d, a * d + b * c + b * d)

    def scale(self, k):
        return ZW(k * self.a, k * self.b)

    def conj(self):
        return ZW(self.a + self.b, -self.b)

    def iszero(self):
        return self.a == 0 and self.b == 0


def eisenstein_rays():
    roots = [ZW(1, 0), ZW(0, 1), ZW(-1, 1), ZW(-1, 0), ZW(0, -1), ZW(1, -1)]   # w^0..w^5
    zero = ZW(0, 0)
    rays = []
    for supp in [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]:
        for phases in itertools.product(range(6), repeat=len(supp) - 1):
            v = [zero, zero, zero]
            v[supp[0]] = roots[0]
            for p, idx in zip(phases, supp[1:]):
                v[idx] = roots[p]
            rays.append(v)
    assert len(rays) == 57
    return rays


def eisenstein_part():
    rays = eisenstein_rays()
    out = {}
    for tt in [(1, 1, 1), (2, 1, 1), (3, 2, 1), (2, 2, 1), (1, 1, 0)]:
        s = [x * x for x in tt]
        # psi_ij = s_i delta_ij (Alice index i, Bob index j); amplitude via the full 9-dim sum
        n_zero_true = n_zero_frame = n_zero_noconj = 0
        mismatch_frame = 0
        noconj_flips_true_zero_to_nonzero = noconj_flips_nonzero_to_zero = 0
        for al in rays:
            uA = [al[i].conj().scale(tt[i]) for i in range(3)]
            uAw = [al[i].scale(tt[i]) for i in range(3)]
            for be in rays:
                amp = ZW(0, 0)
                for i in range(3):
                    for j in range(3):
                        if i == j:
                            amp = amp + (al[i].conj() * be[j].conj()).scale(s[i])
                uB = [be[i].scale(tt[i]) for i in range(3)]
                ipf = ZW(0, 0)
                ipw = ZW(0, 0)
                for i in range(3):
                    ipf = ipf + uB[i].conj() * uA[i]
                    ipw = ipw + uB[i].conj() * uAw[i]
                zt, zf, zw = amp.iszero(), ipf.iszero(), ipw.iszero()
                n_zero_true += zt
                n_zero_frame += zf
                n_zero_noconj += zw
                mismatch_frame += (zt != zf)
                noconj_flips_true_zero_to_nonzero += (zt and not zw)
                noconj_flips_nonzero_to_zero += (zw and not zt)
        out['t=%s' % (tt,)] = dict(pairs=57 * 57, true_zero_pairs=n_zero_true,
                                   frame_zero_pairs=n_zero_frame,
                                   frame_vs_true_zero_mismatches=mismatch_frame,
                                   noconj_zero_pairs=n_zero_noconj,
                                   noconj_true_zero_but_rule_nonzero=noconj_flips_true_zero_to_nonzero,
                                   noconj_true_nonzero_but_rule_zero=noconj_flips_nonzero_to_zero)
    return out


def main():
    t0 = time.time()
    res = {}
    res['symbolic'] = symbolic_part()
    print('symbolic done', json.dumps(res['symbolic'], indent=1), flush=True)
    res['eisenstein_zero_pattern'] = eisenstein_part()
    print('eisenstein done', json.dumps(res['eisenstein_zero_pattern'], indent=1), flush=True)
    n_inst = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    res['gaussian_rational'] = gaussian_rational_part(n_inst)
    print('gaussian rational done', json.dumps(res['gaussian_rational'], indent=1), flush=True)
    res['seconds'] = time.time() - t0
    S = res['symbolic']
    ok = all(S[k] for k in ['S1_amplitude_equals_uBdag_uA', 'S2_prob_equals_abs2',
                            'S3_bilinear_form_sum_ij_si_sj_Aij_Bij', 'S4_uA_uAdag_eq_Dh_conj(aa^dag)_Dh',
                            'S4_uB_uBdag_eq_Dh_bb^dag_Dh', 'S4_Dh_conj(I)_Dh_eq_D',
                            'S5_noconj_frame_pointwise_Dh_aa^dag_Dh', 'S6_conj_on_Bob_gives_conj_amplitude'])
    ok &= (not S['S5_noconj_amplitude_identically_equal']) and (not S['S7_D_of_squares_amplitude_identically_equal'])
    G = res['gaussian_rational']
    ok &= G['frame_identity_failures'] == 0 and G['born_mismatches'] == 0
    ok &= G['noconj_frame_identity_failures'] == 0 and G['conj_on_bob_mismatches'] == 0
    ok &= G['zero_pattern_true_zero'] == G['zero_pattern_constructed']
    ok &= all(v['frame_vs_true_zero_mismatches'] == 0 for v in res['eisenstein_zero_pattern'].values())
    res['all_expected_outcomes'] = bool(ok)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    with open(os.path.join(HERE, 'results', 'exact_check.json'), 'w') as f:
        json.dump(res, f, indent=1, default=str)
    print('ALL EXPECTED OUTCOMES:', ok, 'seconds %.1f' % res['seconds'])
    assert ok


if __name__ == '__main__':
    main()
