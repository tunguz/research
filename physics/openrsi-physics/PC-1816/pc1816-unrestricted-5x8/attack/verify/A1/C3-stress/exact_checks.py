#!/usr/bin/env python3
"""Adversarial EXACT checks of claim C3 (common frame representation).

Claim: for |psi> = sum_i s_i |e_i>|f_i> (Schmidt amplitudes s_i >= 0) and rank-one
effects alpha alpha^dag (Alice), beta beta^dag (Bob), written in the Schmidt bases,
    p(a,b) = |u_B^dag u_A|^2,  u_A = D^1/2 conj(alpha),  u_B = D^1/2 beta,  D = diag(s),
and both filtered frames resolve D (sum u u^dag = D).  Conjugation on Alice's side
is needed for the zero pattern but not for the frame identity.

Part 1 (symbolic, sympy): the rank-one Born identity as a polynomial identity in the
  real/imaginary parts of alpha, beta and t_i = sqrt(s_i); the same for the variants
  (no conjugation, conjugation on both sides, conjugation on Bob only, D -> diag(s^2)).
Part 2 (exact Gaussian-rational arithmetic, Q(i)): GENERAL states
  psi = (U_A (x) U_B) sum_i s_i |ii> with Gaussian-rational unitaries (Cayley transform),
  Parseval-frame POVMs (first three rows of an N x N Gaussian-rational unitary) with
  rank-1, rank-2, rank-3 and zero effects, and Bob bases built to contain exact zeros.
  The full 9x9 Born rule psi^dag (E (x) F) psi is compared with the frame formula after
  converting vectors into Schmidt coordinates; frame sums are compared with diag(s).
  One state is EXACTLY normalized with rational sqrt(s): t = (95800, 217519, 414560)/422481
  (Frye's solution of t1^4 + t2^4 + t3^4 = 1), so s_i = t_i^2 and sum s_i^2 = 1.
Part 3 (exact): explicit zero-pattern counterexamples for the variants.
Writes results/exact_checks.json.
"""
import json
import os
import random
from fractions import Fraction as Fr
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))


# ------------------------------------------------------------------ Q(i) arithmetic
class G:
    """Gaussian rational a + b i with Fraction parts."""
    __slots__ = ('a', 'b')

    def __init__(self, a, b=0):
        self.a = Fr(a)
        self.b = Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, G) else G(o)
        return G(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, G) else G(o)
        return G(self.a - o.a, self.b - o.b)

    def __rsub__(self, o):
        return G(o) - self

    def __neg__(self):
        return G(-self.a, -self.b)

    def __mul__(self, o):
        o = o if isinstance(o, G) else G(o)
        return G(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def conj(self):
        return G(self.a, -self.b)

    def abs2(self):
        return self.a * self.a + self.b * self.b

    def inv(self):
        n = self.abs2()
        return G(self.a / n, -self.b / n)

    def __truediv__(self, o):
        o = o if isinstance(o, G) else G(o)
        return self * o.inv()

    def iszero(self):
        return self.a == 0 and self.b == 0

    def __eq__(self, o):
        o = o if isinstance(o, G) else G(o)
        return self.a == o.a and self.b == o.b

    def __repr__(self):
        return '(%s%+si)' % (self.a, self.b) if self.b else str(self.a)


Z0, Z1 = G(0), G(1)


def mat(n, m, f=lambda i, j: Z0):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def eye(n):
    return mat(n, n, lambda i, j: Z1 if i == j else Z0)


def mmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Z0) for j in range(len(B[0]))]
            for i in range(len(A))]


def dag(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def madd(A, B, sgn=1):
    return [[A[i][j] + B[i][j] if sgn > 0 else A[i][j] - B[i][j] for j in range(len(A[0]))]
            for i in range(len(A))]


def minv(A):
    n = len(A)
    M = [row[:] + eye(n)[i] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if not M[r][c].iszero())
        M[c], M[p] = M[p], M[c]
        iv = M[c][c].inv()
        M[c] = [x * iv for x in M[c]]
        for r in range(n):
            if r != c and not M[r][c].iszero():
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


def rand_g(rng, k=3):
    return G(Fr(rng.randint(-k, k), rng.randint(1, k)), Fr(rng.randint(-k, k), rng.randint(1, k)))


def cayley_unitary(n, rng):
    """U = (I - K)(I + K)^{-1} with K anti-Hermitian Gaussian-rational: exactly unitary."""
    K = mat(n, n)
    for i in range(n):
        K[i][i] = G(0, Fr(rng.randint(-3, 3), rng.randint(1, 3)))
        for j in range(i + 1, n):
            z = rand_g(rng)
            K[i][j] = z
            K[j][i] = -z.conj()
    I = eye(n)
    U = mmul(madd(I, K, -1), minv(madd(I, K)))
    assert mmul(dag(U), U) == I
    return U


def outer(a, b):
    """a b^dag for 3-vectors (lists of G)."""
    return [[a[i] * b[j].conj() for j in range(3)] for i in range(3)]


def vdot(a, b):
    """a^dag b."""
    return sum((x.conj() * y for x, y in zip(a, b)), Z0)


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


# ------------------------------------------------------------------ POVM generators (exact)
def parseval_povm(N, rng, groups):
    """N-vector Parseval frame (columns of first 3 rows of an N x N unitary), grouped into
    effects.  groups: list of lists of column indices (empty list -> zero effect).
    Returns list of effects, each given as a list of rank-one vectors (the decomposition)."""
    W = cayley_unitary(N, rng)
    cols = [[W[r][k] for r in range(3)] for k in range(N)]
    S = mat(3, 3)
    for c in cols:
        S = madd(S, outer(c, c))
    assert S == eye(3)
    used = sorted(k for g in groups for k in g)
    assert used == list(range(N))
    return [[cols[k] for k in g] for g in groups]


def basis_with_zero(w, rng):
    """Orthogonal basis {b1,b2,b3} with b1^dag w = 0 (exact); effects b b^dag/|b|^2."""
    while True:
        z = [rand_g(rng) for _ in range(3)]
        ww = vdot(w, w)
        b1 = [zi - (vdot(w, z) / ww) * wi for zi, wi in zip(z, w)]
        if any(not x.iszero() for x in b1):
            break
    while True:
        z = [rand_g(rng) for _ in range(3)]
        bb = vdot(b1, b1)
        b2 = [zi - (vdot(b1, z) / bb) * bi for zi, bi in zip(z, b1)]
        if any(not x.iszero() for x in b2):
            break
    b3 = [x.conj() for x in cross(b1, b2)]
    assert vdot(b1, b2).iszero() and vdot(b1, b3).iszero() and vdot(b2, b3).iszero()
    eff = []
    for b in (b1, b2, b3):
        n = vdot(b, b).a  # real positive rational
        # rank-one vector with b b^dag / n = v v^dag requires sqrt(n); instead keep weight
        eff.append([(b, Fr(1) / n)])
    S = mat(3, 3)
    for e in eff:
        for v, wgt in e:
            S = madd(S, [[x * wgt for x in row] for row in outer(v, v)])
    assert S == eye(3)
    return eff


# ------------------------------------------------------------------ Born rule vs frame
def born_full(psi, EA, EB):
    """psi^dag (EA (x) EB) psi with explicit 9x9 Kronecker product (index 3j+k)."""
    K = [[EA[j][jp] * EB[k][kp] for jp in range(3) for kp in range(3)]
         for j in range(3) for k in range(3)]
    Kpsi = [sum((K[r][c] * psi[c] for c in range(9)), Z0) for r in range(9)]
    val = sum((psi[r].conj() * Kpsi[r] for r in range(9)), Z0)
    assert val.b == 0
    return val.a


def effect_matrix(pieces):
    """pieces: list of (vector, weight) -> sum weight v v^dag."""
    E = mat(3, 3)
    for v, w in pieces:
        E = madd(E, [[x * w for x in row] for row in outer(v, v)])
    return E


def run_general(tag, t, UA, UB, A_povms, B_povms, results):
    """t: rational sqrt amplitudes (s_i = t_i^2). POVMs: list of effects; effect = list of
    (vector, weight).  Compares full Born rule with frame formula and its variants."""
    s = [ti * ti for ti in t]
    psi = [sum((G(s[i]) * UA[j][i] * UB[k][i] for i in range(3)), Z0)
           for j in range(3) for k in range(3)]
    UAd, UBd = dag(UA), dag(UB)

    def to_schmidt(Ud, v):
        return [sum((Ud[i][j] * v[j] for j in range(3)), Z0) for i in range(3)]

    def frame(povm, party, variant):
        out = []
        for lab, eff in enumerate(povm):
            for v, w in eff:
                Ud = UAd if party == 'A' else UBd
                vs = to_schmidt(Ud, v)
                if variant == 'claimed':
                    cj = (party == 'A')
                    dd = t
                elif variant == 'conj_bob_only':
                    cj = (party == 'B')
                    dd = t
                elif variant == 'no_conj':
                    cj = False
                    dd = t
                elif variant == 'conj_both':
                    cj = True
                    dd = t
                elif variant == 'D_is_s_squared':
                    cj = (party == 'A')
                    dd = s  # D^1/2 = diag(s) i.e. D = diag(s^2): WRONG
                u = [G(dd[i]) * (vs[i].conj() if cj else vs[i]) for i in range(3)]
                out.append((lab, u, w))
        return out

    variants = ['claimed', 'conj_bob_only', 'no_conj', 'conj_both', 'D_is_s_squared']
    rec = dict(tag=tag, t=[str(x) for x in t], s=[str(x) for x in s],
               normalized=(sum(x * x for x in s) == 1))
    # frame resolution (exact): claimed and no_conj must give D = diag(s) for both parties
    for variant in ('claimed', 'no_conj'):
        ok = True
        for party, povms in (('A', A_povms), ('B', B_povms)):
            for P in povms:
                S = mat(3, 3)
                for lab, u, w in frame(P, party, variant):
                    S = madd(S, [[x * w for x in row] for row in outer(u, u)])
                ok &= (S == [[G(s[i]) if i == j else Z0 for j in range(3)] for i in range(3)])
        rec['frame_resolves_D_' + variant] = ok
    n_pairs = n_zero = 0
    mism = {v: 0 for v in variants}
    zero_mism = {v: 0 for v in variants}
    frames = {(v, p, x): frame(P, p, v) for v in variants
              for p, povms in (('A', A_povms), ('B', B_povms)) for x, P in enumerate(povms)}
    for x, P in enumerate(A_povms):
        for y, Q in enumerate(B_povms):
            for a, ea in enumerate(P):
                EA = effect_matrix(ea)
                for b, eb in enumerate(Q):
                    EB = effect_matrix(eb)
                    p = born_full(psi, EA, EB)
                    n_pairs += 1
                    n_zero += (p == 0)
                    for v in variants:
                        fa = [(u, w) for lab, u, w in frames[(v, 'A', x)] if lab == a]
                        fb = [(u, w) for lab, u, w in frames[(v, 'B', y)] if lab == b]
                        pf = sum((wa * wb * vdot(ub, ua).abs2() for ua, wa in fa for ub, wb in fb), Fr(0))
                        mism[v] += (pf != p)
                        zero_mism[v] += ((pf == 0) != (p == 0))
    rec.update(outcome_pairs=n_pairs, exact_zero_pairs=n_zero,
               value_mismatches=mism, zero_pattern_mismatches=zero_mism)
    results.append(rec)
    print(json.dumps(rec), flush=True)
    return rec


def as_pieces(povm):
    return [[(v, Fr(1)) for v in eff] for eff in povm]


# ------------------------------------------------------------------ Part 1: sympy
def symbolic_part():
    import sympy as sp
    ar = sp.symbols('ar0:3', real=True)
    ai = sp.symbols('ai0:3', real=True)
    br = sp.symbols('br0:3', real=True)
    bi = sp.symbols('bi0:3', real=True)
    t = sp.symbols('t0:3', nonnegative=True)
    al = [ar[i] + sp.I * ai[i] for i in range(3)]
    be = [br[i] + sp.I * bi[i] for i in range(3)]
    s = [ti ** 2 for ti in t]
    psi = sp.zeros(9, 1)
    for i in range(3):
        psi[3 * i + i] = s[i]
    alv = sp.Matrix(al)
    bev = sp.Matrix(be)
    EA = alv * alv.H
    EB = bev * bev.H
    from sympy.physics.quantum import TensorProduct
    K = TensorProduct(EA, EB)
    lhs = sp.expand((psi.H * K * psi)[0, 0])
    out = {}

    def p_variant(cjA, cjB, dd):
        uA = [dd[i] * (sp.conjugate(al[i]) if cjA else al[i]) for i in range(3)]
        uB = [dd[i] * (sp.conjugate(be[i]) if cjB else be[i]) for i in range(3)]
        ip = sum(sp.conjugate(uB[i]) * uA[i] for i in range(3))
        return sp.expand(ip * sp.conjugate(ip))

    for name, cjA, cjB, dd in [('claimed', True, False, t), ('conj_bob_only', False, True, t),
                               ('no_conj', False, False, t), ('conj_both', True, True, t),
                               ('D_is_s_squared', True, False, s)]:
        diff = sp.simplify(sp.expand(lhs - p_variant(cjA, cjB, dd)))
        out[name] = 'identically zero' if diff == 0 else 'NOT identically zero'
    # frame identity, entrywise: D^1/2 conj(alpha) conj(alpha)^dag D^1/2 = D^1/2 conj(alpha alpha^dag) D^1/2
    Dh = sp.diag(*t)
    lhsF = Dh * alv.conjugate() * alv.conjugate().H * Dh
    rhsF = Dh * (alv * alv.H).conjugate() * Dh
    out['frame_term_identity_conj'] = 'identically zero' if sp.simplify(lhsF - rhsF) == sp.zeros(3, 3) else 'FAIL'
    # hence sum_a u_a u_a^dag = Dh conj(sum alpha alpha^dag) Dh = Dh conj(I) Dh = D (and same without conj)
    out['frame_sum_with_I'] = 'D' if sp.simplify(Dh * sp.eye(3).conjugate() * Dh - sp.diag(*s)) == sp.zeros(3, 3) else 'FAIL'
    return out


def main():
    results = {}
    print('Part 1: symbolic', flush=True)
    results['symbolic'] = symbolic_part()
    print(json.dumps(results['symbolic'], indent=1), flush=True)

    print('Part 2: exact Gaussian-rational general states', flush=True)
    rng = random.Random(1816)
    frye = [Fr(95800, 422481), Fr(217519, 422481), Fr(414560, 422481)]
    assert sum(x ** 4 for x in frye) == 1
    spectra = [('frye_normalized', frye),
               ('degenerate_111', [Fr(1), Fr(1), Fr(1)]),
               ('rank2_degenerate_110', [Fr(1), Fr(1), Fr(0)]),
               ('rank2_skew', [Fr(3), Fr(1), Fr(0)]),
               ('product_100', [Fr(1), Fr(0), Fr(0)]),
               ('tie_case_like', [Fr(2), Fr(1), Fr(1)]),
               ('near_rank2', [Fr(1), Fr(1), Fr(1, 1000)]),
               ('generic', [Fr(5, 7), Fr(3, 7), Fr(1, 3)])]
    gen = []
    for tag, t in spectra:
        UA = cayley_unitary(3, rng)
        UB = cayley_unitary(3, rng)
        A_povms = [as_pieces(parseval_povm(5, rng, [[0], [1, 2], [], [3], [4]])),
                   as_pieces(parseval_povm(4, rng, [[0, 1, 2], [3]])),      # rank-3 effect
                   as_pieces(parseval_povm(3, rng, [[0], [1], [2]]))]       # projective
        B_povms = [as_pieces(parseval_povm(6, rng, [[0], [1], [2, 3], [4], [5], []])),
                   as_pieces(parseval_povm(3, rng, [[0], [1], [2]]))]
        # Bob bases containing exact zeros against selected Alice rank-one pieces
        s = [x * x for x in t]
        for (x, a) in [(0, 0), (2, 1)]:
            alpha = A_povms[x][a][0][0]
            # Schmidt coords of alpha, then w = D conj(alpha_S); Bob zero needs beta_S ^dag w = 0
            aS = [sum((dag(UA)[i][j] * alpha[j] for j in range(3)), Z0) for i in range(3)]
            w = [G(s[i]) * aS[i].conj() for i in range(3)]
            if all(c.iszero() for c in w):
                continue
            eff = basis_with_zero(w, rng)    # in Schmidt coordinates
            # back to computational coordinates: beta = UB beta_S
            effc = [[([sum((UB[i][j] * v[j] for j in range(3)), Z0) for i in range(3)], wt)
                     for v, wt in e] for e in eff]
            B_povms.append(effc)
        gen.append(run_general(tag, t, UA, UB, A_povms, B_povms, []))
    results['general_states'] = gen

    print('Part 3: explicit zero-pattern counterexamples (exact)', flush=True)
    i = G(0, 1)
    ex = {}
    # D = I (maximally entangled up to normalisation); alpha = beta = (1, i, 0)
    a1 = [Z1, i, Z0]
    b1 = [Z1, i, Z0]
    b2 = [Z1, -i, Z0]

    def amp_true(a, b, s):
        return sum((G(s[k]) * a[k].conj() * b[k].conj() for k in range(3)), Z0)

    def amp_noconj(a, b, s):
        return sum((G(s[k]) * a[k] * b[k].conj() for k in range(3)), Z0)

    s1 = [Fr(1), Fr(1), Fr(1)]
    ex['alpha=(1,i,0), beta=(1,i,0), D=I'] = dict(true_p=str(amp_true(a1, b1, s1).abs2()),
                                                  no_conj_p=str(amp_noconj(a1, b1, s1).abs2()))
    ex['alpha=(1,i,0), beta=(1,-i,0), D=I'] = dict(true_p=str(amp_true(a1, b2, s1).abs2()),
                                                   no_conj_p=str(amp_noconj(a1, b2, s1).abs2()))
    # full Born rule cross-check of the same two pairs (9x9, psi = sum |ii>)
    psi = [Z0] * 9
    for k in range(3):
        psi[3 * k + k] = Z1
    ex['born_full_(1,i,0)x(1,i,0)'] = str(born_full(psi, outer(a1, a1), outer(b1, b1)))
    ex['born_full_(1,i,0)x(1,-i,0)'] = str(born_full(psi, outer(a1, a1), outer(b2, b2)))
    results['zero_pattern_examples'] = ex
    print(json.dumps(ex, indent=1), flush=True)

    # verdict
    ok = all(v == 'identically zero' for k, v in results['symbolic'].items()
             if k in ('claimed', 'conj_bob_only', 'frame_term_identity_conj'))
    ok &= results['symbolic']['frame_sum_with_I'] == 'D'
    ok &= all(v == 'NOT identically zero' for k, v in results['symbolic'].items()
              if k in ('no_conj', 'conj_both', 'D_is_s_squared'))
    for r in gen:
        ok &= r['frame_resolves_D_claimed'] and r['frame_resolves_D_no_conj']
        ok &= r['value_mismatches']['claimed'] == 0 and r['zero_pattern_mismatches']['claimed'] == 0
        ok &= r['value_mismatches']['conj_bob_only'] == 0
    results['all_claimed_checks_pass'] = bool(ok)
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(results, open(os.path.join(HERE, 'results', 'exact_checks.json'), 'w'), indent=1)
    print('ALL CLAIMED CHECKS PASS:', ok)
    assert ok


if __name__ == '__main__':
    main()
