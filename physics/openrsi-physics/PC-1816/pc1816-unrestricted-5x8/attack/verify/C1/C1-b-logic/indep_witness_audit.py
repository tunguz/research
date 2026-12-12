#!/usr/bin/env python3
"""Adversarial, independent exact audit of followup/real-analogue-game.json (claim C1-b).

Shares no code with followup/ or attack/povm/verify/.  Reads only the JSON
(and, for the README comparison, a description re-typed here from the README
text).  Exact arithmetic everywhere except the optional MILP corroboration,
which is labelled numerical.

Checks
  J. JSON shape / encoding: integer coordinates only, weights read as p/q.
  A. Alice settings: rank-one effects w v v^T, w>0, E^2=E, E_a E_b=0, sum=I.
  B. Bob settings: effects PSD (exact principal minors), sum exactly I.
  S. State: psi[3i+j] = M[i][j] (coefficient matrix, normalised exactly);
     P(a,b|x,y) = tr(rho (A_a (x) B_b)) via an explicit 9x9 Kronecker product.
     Cross-checks P = w_a w_b (a.v)^2 / 3 and [P>0] == [integer dot != 0].
  Q. Quantum value with V=[P>0], uniform over all 55 pairs: exactly 1.
  C. Classical value, three exact methods:
     C1 per-word separable maximisation;
     C2 brute force over ALL deterministic strategy pairs (alpha,beta)
        (243 * 3^9 * 8^2 = 306,110,016 pairs) with numpy integer arithmetic;
     C3 SAT (CaDiCaL) for existence of a perfect deterministic strategy
        (expected UNSAT) + explicit 54-pair strategy re-verified by hand loop.
     C4 (numerical corroboration) MILP optimum over joint strategies.
  R. Survivor counts, irredundancy, constant-word claim.
  D. JSON vs README verbal description (effect matrices compared exactly).
  N. Negative controls (the checks can fail): drop each Bob setting -> SAT
     finds a perfect strategy which is re-verified; perturbed weight -> POVM
     check fails; accept-all predicate -> classical value 1.
"""
import itertools
import json
import sys
import time
from fractions import Fraction as F

import numpy as np

GAME = sys.argv[1] if len(sys.argv) > 1 else (
    '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/'
    'pc1816-unrestricted-5x8/followup/real-analogue-game.json')
OUT = sys.argv[2] if len(sys.argv) > 2 else None

LOG = {}


def note(k, v):
    LOG[k] = v
    print(k, '=', v if not isinstance(v, (list, dict)) or len(str(v)) < 300 else str(v)[:300] + '...', flush=True)


# ---------------------------------------------------------------- matrices
def zeros(n):
    return [[F(0)] * n for _ in range(n)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][k] * B[k][j] for k in range(m)), F(0)) for j in range(p)] for i in range(n)]


def add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def kron(A, B):
    n, m = len(A), len(B)
    K = zeros(n * m)
    for i in range(n):
        for k in range(n):
            if A[i][k] == 0:
                continue
            for j in range(m):
                for l in range(m):
                    K[m * i + j][m * k + l] = A[i][k] * B[j][l]
    return K


def det(A):
    # exact Bareiss-free Laplace (small sizes only)
    n = len(A)
    if n == 1:
        return A[0][0]
    if n == 2:
        return A[0][0] * A[1][1] - A[0][1] * A[1][0]
    return sum(((-1) ** j) * A[0][j] * det([row[:j] + row[j + 1:] for row in A[1:]]) for j in range(n))


def is_psd_exact(A):
    """Symmetric rational matrix PSD iff all principal minors >= 0."""
    n = len(A)
    assert all(A[i][j] == A[j][i] for i in range(n) for j in range(n)), 'not symmetric'
    for r in range(1, n + 1):
        for S in itertools.combinations(range(n), r):
            if det([[A[i][j] for j in S] for i in S]) < 0:
                return False
    return True


# ---------------------------------------------------------------- parse
def parse(game):
    note('J.top_level_keys', sorted(game.keys()))
    for side in ('alice', 'bob'):
        for s in game[side]:
            for o in s:
                assert set(o.keys()) == {'weight', 'vector'}, o.keys()
                assert all(type(c) is int for c in o['vector']), ('non-integer coordinate', o)
                assert len(o['vector']) == 3
                assert len(o['weight']) == 2 and all(type(c) is int for c in o['weight'])
                assert o['weight'][1] > 0
    assert all(type(c) is int for row in game['state'] for c in row) and len(game['state']) == 3
    note('J.all_coordinates_plain_integers', True)

    def eff(o):
        w = F(o['weight'][0], o['weight'][1])
        v = [F(c) for c in o['vector']]
        # general Hermitian outer product w v v^dagger (real here)
        return w, v, [[w * v[i] * v[j] for j in range(3)] for i in range(3)]

    alice = [[eff(o) for o in s] for s in game['alice']]
    bob = [[eff(o) for o in s] for s in game['bob']]
    return alice, bob


def check_alice(alice):
    for x, s in enumerate(alice):
        assert len(s) == 3
        tot = zeros(3)
        for a, (w, v, E) in enumerate(s):
            assert w > 0 and any(v)
            assert matmul(E, E) == E, ('not idempotent', x, a)
            assert is_psd_exact(E)
            tot = add(tot, E)
        assert tot == eye(3), ('Alice sum != I', x)
        for a, b in itertools.permutations(range(3), 2):
            assert matmul(s[a][2], s[b][2]) == zeros(3)
    note('A.alice_projective_rank_one_exact', True)


def check_bob(bob, label='B'):
    ok = True
    for y, s in enumerate(bob):
        tot = zeros(3)
        for (w, v, E) in s:
            if not (w > 0 and any(v) and is_psd_exact(E)):
                ok = False
            tot = add(tot, E)
        if tot != eye(3):
            ok = False
    return ok


# ---------------------------------------------------------------- probabilities
def probabilities(game, alice, bob):
    M = [[F(c) for c in row] for row in game['state']]
    psi = [M[i][j] for i in range(3) for j in range(3)]      # |i>_A |j>_B
    nrm = sum(c * c for c in psi)
    rho = [[psi[p] * psi[q] / nrm for q in range(9)] for p in range(9)]
    assert sum(rho[p][p] for p in range(9)) == 1
    P = {}
    for x, As in enumerate(alice):
        for y, Bs in enumerate(bob):
            tot = F(0)
            for a, (wa, va, A) in enumerate(As):
                for b, (wb, vb, B) in enumerate(Bs):
                    K = kron(A, B)
                    p = sum((rho[r][c] * K[c][r] for r in range(9) for c in range(9)), F(0))
                    assert p >= 0
                    # independent closed form for Phi_3 and real vectors
                    d = sum(va[i] * vb[i] for i in range(3))
                    assert p == wa * wb * d * d / 3, (x, y, a, b)
                    assert (p > 0) == (d != 0)
                    P[x, y, a, b] = p
                    tot += p
            assert tot == 1, ('normalisation', x, y, tot)
    note('S.probabilities_nonneg_normalised_kron_exact', True)
    note('S.P_equals_wa_wb_dot2_over_3_and_support_equals_nonzero_integer_dot', True)
    return P


# ---------------------------------------------------------------- classical
def classical_separable(V, nA, nb):
    nB = len(nb)
    words = list(itertools.product(range(3), repeat=nA))
    # bitmask over Bob outputs compatible with (x,a) at y
    comp = {(x, a, y): sum(1 << b for b in range(nb[y]) if V[x, y, a, b])
            for x in range(nA) for a in range(3) for y in range(nB)}
    scores = {}
    for w in words:
        sc = 0
        for y in range(nB):
            sc += max(sum((comp[x, w[x], y] >> b) & 1 for x in range(nA)) for b in range(nb[y]))
        scores[w] = sc
    return scores


def classical_bruteforce(V, nA, nb):
    """Score of EVERY deterministic pair (alpha, beta); returns per-word max and #optimal pairs."""
    nB = len(nb)
    words = list(itertools.product(range(3), repeat=nA))
    per_word = {}
    n_pairs = 0
    total_opt = {}
    for w in words:
        tot = np.zeros((1,), dtype=np.int16)
        for y in range(nB):
            col = np.array([sum(int(V[x, y, w[x], b]) for x in range(nA)) for b in range(nb[y])],
                           dtype=np.int16)
            tot = np.add.outer(tot, col).reshape(-1)
        n_pairs += tot.size
        m = int(tot.max())
        per_word[w] = m
        total_opt[w] = int((tot == m).sum())
    return per_word, n_pairs, total_opt


def sat_perfect(V, nA, nb, ys=None):
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    ys = list(range(len(nb))) if ys is None else list(ys)
    pool = IDPool()
    al = {(x, a): pool.id(('a', x, a)) for x in range(nA) for a in range(3)}
    be = {(y, b): pool.id(('b', y, b)) for y in ys for b in range(nb[y])}
    cls = []
    for x in range(nA):
        enc = CardEnc.equals(lits=[al[x, a] for a in range(3)], bound=1, vpool=pool,
                             encoding=EncType.pairwise)
        cls += enc.clauses
    for y in ys:
        enc = CardEnc.equals(lits=[be[y, b] for b in range(nb[y])], bound=1, vpool=pool,
                             encoding=EncType.pairwise)
        cls += enc.clauses
    for x in range(nA):
        for y in ys:
            for a in range(3):
                for b in range(nb[y]):
                    if not V[x, y, a, b]:
                        cls.append([-al[x, a], -be[y, b]])
    with Solver(name='cadical195', bootstrap_with=cls) as s:
        sat = s.solve()
        model = s.get_model() if sat else None
    if not sat:
        return False, None
    ms = set(l for l in model if l > 0)
    alpha = [next(a for a in range(3) if al[x, a] in ms) for x in range(nA)]
    beta = {y: next(b for b in range(nb[y]) if be[y, b] in ms) for y in ys}
    return True, (alpha, beta)


def milp_value(V, nA, nb):
    from scipy.optimize import milp, LinearConstraint, Bounds
    nB = len(nb)
    idx = {}
    for x in range(nA):
        for a in range(3):
            idx['a', x, a] = len(idx)
    for y in range(nB):
        for b in range(nb[y]):
            idx['b', y, b] = len(idx)
    for x in range(nA):
        for y in range(nB):
            idx['z', x, y] = len(idx)
    n = len(idx)
    rows, lo, hi = [], [], []

    def row(d, l, h):
        r = np.zeros(n)
        for k, c in d.items():
            r[idx[k]] = c
        rows.append(r); lo.append(l); hi.append(h)
    for x in range(nA):
        row({('a', x, a): 1 for a in range(3)}, 1, 1)
    for y in range(nB):
        row({('b', y, b): 1 for b in range(nb[y])}, 1, 1)
    for x in range(nA):
        for y in range(nB):
            for a in range(3):
                for b in range(nb[y]):
                    if not V[x, y, a, b]:
                        row({('z', x, y): 1, ('a', x, a): 1, ('b', y, b): 1}, -np.inf, 2)
    c = np.zeros(n)
    for x in range(nA):
        for y in range(nB):
            c[idx['z', x, y]] = -1
    res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi),
               integrality=np.ones(n), bounds=Bounds(0, 1))
    return -res.fun, res.status, res.message


def main():
    t0 = time.time()
    game = json.load(open(GAME))
    alice, bob = parse(game)
    nA, nB = len(alice), len(bob)
    nb = [len(s) for s in bob]
    note('shape', [nA, nB, nA * nB])
    note('bob_outcome_counts', nb)
    check_alice(alice)
    assert check_bob(bob)
    note('B.bob_povms_psd_and_sum_to_identity_exact', True)

    P = probabilities(game, alice, bob)
    V = {k: p > 0 for k, p in P.items()}
    note('S.accepted_cells', f'{sum(V.values())}/{len(V)}')
    # quantum winning probability, uniform over all nA*nB pairs
    per_pair = {(x, y): sum(P[x, y, a, b] for a in range(3) for b in range(nb[y]) if V[x, y, a, b])
                for x in range(nA) for y in range(nB)}
    qwin = sum(per_pair.values(), F(0)) / (nA * nB)
    assert all(v == 1 for v in per_pair.values()) and qwin == 1
    note('Q.quantum_win_every_pair_exactly_1', True)
    note('Q.quantum_value_uniform', str(qwin))
    # every question pair has at least one rejected cell? (game is not trivially accept-all)
    note('Q.pairs_with_some_rejected_cell', sum(1 for x in range(nA) for y in range(nB)
                                                if not all(V[x, y, a, b] for a in range(3) for b in range(nb[y]))))

    # ---------------- classical
    sep = classical_separable(V, nA, nb)
    best = max(sep.values())
    note('C1.separable_max_pairs_won', best)
    note('C1.words_attaining_max', [list(w) for w, s in sep.items() if s == best])
    note('C1.words_with_perfect_completion', sum(1 for s in sep.values() if s == nA * nB))
    t1 = time.time()
    bf, n_pairs, nopt = classical_bruteforce(V, nA, nb)
    note('C2.deterministic_pairs_enumerated', n_pairs)
    assert n_pairs == 3 ** nA * int(np.prod(nb))
    assert bf == sep, 'brute force disagrees with separable maximisation'
    note('C2.bruteforce_global_max', max(bf.values()))
    note('C2.bruteforce_equals_separable_for_every_word', True)
    note('C2.number_of_optimal_strategy_pairs', sum(nopt[w] for w in bf if bf[w] == best))
    note('C2.seconds', round(time.time() - t1, 2))
    sat, mdl = sat_perfect(V, nA, nb)
    note('C3.sat_perfect_classical_strategy_exists', sat)
    assert not sat
    # explicit strategy with `best` wins, re-evaluated by a plain loop
    w = next(w for w, s in sep.items() if s == best)
    beta = [max(range(nb[y]), key=lambda b: sum(V[x, y, w[x], b] for x in range(nA))) for y in range(nB)]
    wins = sum(V[x, y, w[x], beta[y]] for x in range(nA) for y in range(nB))
    assert wins == best
    lost = [(x, y) for x in range(nA) for y in range(nB) if not V[x, y, w[x], beta[y]]]
    note('C3.explicit_strategy', {'alice': list(w), 'bob': beta, 'wins': wins, 'lost_pairs': lost})
    note('C.classical_value_exact', str(F(best, nA * nB)))
    try:
        val, st, msg = milp_value(V, nA, nb)
        note('C4.milp_numerical_optimum', [val, st, msg])
    except Exception as e:  # pragma: no cover
        note('C4.milp_error', repr(e))

    # ---------------- survivors
    words = list(itertools.product(range(3), repeat=nA))

    def survives(w, y):
        return any(all(V[x, y, w[x], b] for x in range(nA)) for b in range(nb[y]))
    alive, counts, snap = set(words), [], {}
    for y in range(nB):
        alive = {w for w in alive if survives(w, y)}
        counts.append(len(alive))
        snap[y] = sorted(alive)
    note('R.cumulative_survivors', counts)
    note('R.survivors_after_nine', [list(w) for w in snap[8]])
    note('R.survivor_after_ten', [list(w) for w in snap[9]])
    assert snap[8] == [(k,) * nA for k in range(3)]
    drop = [sum(1 for w in words if all(survives(w, y) for y in range(nB) if y != d)) for d in range(nB)]
    note('R.survivors_dropping_each_setting', drop)
    # the separable score equals 55 - #settings excluding the word only if each exclusion costs 1
    excl = {w: [y for y in range(nB) if not survives(w, y)] for w in words}
    note('R.min_settings_excluding_a_word', min(len(v) for v in excl.values()))

    # ---------------- README description (re-typed from README text, lines 7 and 19)
    E3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    R = [(1, 2, 2), (2, 1, -2), (2, -2, 1)]           # rows (= columns: symmetric) of the matrix
    assert all(R[i][j] == R[j][i] for i in range(3) for j in range(3))
    desc_alice = [[(v, F(1)) for v in E3]]
    for s2, s3 in itertools.product((1, -1), repeat=2):  # independent sign changes on coords 2, 3
        desc_alice.append([((c[0], s2 * c[1], s3 * c[2]), F(1, 9)) for c in R])
    desc_bob = []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        k = 3 - i - j
        for a, b in ((1, 1), (1, 2), (2, 1)):
            u = [0, 0, 0]; u[i] = a; u[j] = b
            v = [0, 0, 0]; v[i] = b; v[j] = -a
            desc_bob.append([(E3[k], F(1)), (tuple(u), F(1, a * a + b * b)), (tuple(v), F(1, a * a + b * b))])
    tenth = []
    for r, wt in ((1, F(5, 128)), (3, F(3, 128))):
        for s2, s3 in itertools.product((2, -2), repeat=2):
            tenth.append(((r, s2, s3), wt))
    eleventh = [((v[1], v[0], v[2]), wt) for v, wt in tenth]     # swap first two coordinates
    desc_bob += [tenth, eleventh]

    def effset(setting):
        return sorted(tuple(tuple(wt * c1 * c2 for c2 in v) for c1 in v) for v, wt in setting)

    def effset_json(setting):
        return sorted(tuple(tuple(E[i][j] for j in range(3)) for i in range(3)) for (_, _, E) in setting)
    ja = sorted(effset_json(s) for s in alice)
    da = sorted(effset([(tuple(F(c) for c in v), wt) for v, wt in s]) for s in desc_alice)
    assert ja == da
    assert [effset_json(s) for s in bob] == [effset([(tuple(F(c) for c in v), wt) for v, wt in s]) for s in desc_bob]
    # weights in the description must themselves give POVMs
    for s in desc_bob:
        tot = zeros(3)
        for v, wt in s:
            tot = add(tot, [[wt * v[i2] * v[j2] for j2 in range(3)] for i2 in range(3)])
        assert tot == eye(3)
    note('D.json_effects_equal_README_description_exactly (alice setwise, bob in order)', True)

    # ---------------- negative controls
    neg = {}
    for d in range(nB):
        ys = [y for y in range(nB) if y != d]
        sat_d, (alpha, beta_d) = sat_perfect(V, nA, nb, ys)
        assert sat_d
        assert all(V[x, y, alpha[x], beta_d[y]] for x in range(nA) for y in ys)
        neg[d] = {'alice': alpha, 'bob': [beta_d[y] for y in ys]}
    note('N.drop_each_setting_gives_verified_perfect_strategy', True)
    LOG['N.perfect_strategies_when_dropping'] = neg
    bad = [[(w, v, [[x * (F(6, 5) if (w == F(5, 128) and i == 0) else 1) for x in row] for row in E])
            for i, (w, v, E) in enumerate(s)] for s in bob]
    note('N.perturbed_weight_fails_povm_check', not check_bob(bad))
    Vall = {k: True for k in V}
    note('N.accept_all_predicate_classical_value', str(F(max(classical_separable(Vall, nA, nb).values()), nA * nB)))
    note('total_seconds', round(time.time() - t0, 2))
    if OUT:
        with open(OUT, 'w') as fh:
            json.dump(LOG, fh, indent=1, default=str)


if __name__ == '__main__':
    main()
