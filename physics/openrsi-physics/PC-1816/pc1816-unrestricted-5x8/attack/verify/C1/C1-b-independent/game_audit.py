#!/usr/bin/env python3
"""Independent exact audit of followup/real-analogue-game.json (claim C1-b).

Written from scratch for the adversarial verification of claim C1-b. It
does not import or copy any code from followup/ or attack/povm/verify/;
it only reads the game JSON (the object under test) and, for the format
cross-check, the pinned Cabello control game of the agent kit.

Everything that decides the claim uses exact rational arithmetic
(fractions.Fraction) or exact integer arithmetic (numpy int arrays of 0/1
counts).  Floating point appears only in one labelled sanity check.

Checks performed
  F  format: weight = [num, den] rational, vectors = integer triples; the
     pinned Cabello control uses the same convention (weight = 1/|v|^2).
  M  measurements: Alice effects are rank-one orthogonal projectors summing
     to I; Bob effects are PSD (w>0, v!=0) and sum exactly to I.
  P  joint probabilities from the explicit 9x9 Kronecker product
     <psi|A (x) B|psi>/<psi|psi>, psi = vec(state); sum to 1 on every pair.
  Q  quantum value of the support predicate V=[P>0], uniform on 55 pairs.
  C  classical value, three independent ways:
       C1 Alice-word-first (243 words, Bob best response per setting),
       C2 Bob-strategy-first (all 3^9*8^2 = 1,259,712 Bob strategies,
          Alice best response per setting), numpy integer arithmetic,
       C3 SAT (CaDiCaL): no perfect classical strategy; for which single
          question pairs a strategy can win all the other 54.
  S  cumulative surviving words per Bob setting, the 3 survivors after
     nine settings, and leave-one-out survivors.
  R  README description rebuilt from its prose and compared operator-wise.
"""
from fractions import Fraction
from itertools import product, combinations
import json
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]          # .../pc1816-unrestricted-5x8
GAME = ROOT / "followup" / "real-analogue-game.json"
CONTROL = ROOT.parent / "pc1816-agent-kit" / "projective" / "control-game.json"

LOG = []


def log(msg):
    LOG.append(msg)
    print(msg, flush=True)


# ---------------------------------------------------------------- parsing
def parse_rational(w):
    assert isinstance(w, list) and len(w) == 2, f"weight not [num,den]: {w!r}"
    num, den = w
    assert type(num) is int and type(den) is int and den != 0, w
    return Fraction(num, den)


def parse_int_vector(v):
    assert isinstance(v, list) and len(v) == 3, v
    for z in v:
        assert type(z) is int, f"non-integer coordinate {z!r} (this audit only handles rationals)"
    return tuple(v)


def outer(v, w):
    """w * v v^T as a 3x3 tuple of Fractions (real vectors, so v v^dagger = v v^T)."""
    return tuple(tuple(w * v[i] * v[j] for j in range(3)) for i in range(3))


def mat_add(X, Y):
    return tuple(tuple(X[i][j] + Y[i][j] for j in range(3)) for i in range(3))


def mat_mul(X, Y):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)) for i in range(3))


ZERO3 = tuple(tuple(Fraction(0) for _ in range(3)) for _ in range(3))
ID3 = tuple(tuple(Fraction(int(i == j)) for j in range(3)) for i in range(3))


def load_game(path):
    g = json.loads(Path(path).read_text())
    assert set(g) == {"number_system", "state", "alice", "bob"}, set(g)
    ns = g["number_system"]
    # x^2 - 3 with isolating bracket [1/1, 2/1]  ->  the field Q(sqrt 3).
    assert ns["polynomial"] == [-3, 0, 1], ns
    lo, hi = (parse_rational(b) for b in ns["bracket"])
    poly = lambda t: t * t - 3
    assert lo < hi and poly(lo) < 0 < poly(hi)
    state = [[Fraction(z) for z in row] for row in g["state"]]
    for row in g["state"]:
        for z in row:
            assert type(z) is int
    sides = {}
    for side in ("alice", "bob"):
        settings = []
        for setting in g[side]:
            effs = []
            for eff in setting:
                assert set(eff) == {"weight", "vector"}, set(eff)
                v = parse_int_vector(eff["vector"])
                w = parse_rational(eff["weight"])
                effs.append((v, w))
            settings.append(effs)
        sides[side] = settings
    return state, sides["alice"], sides["bob"]


# ------------------------------------------------- format cross-check (F)
def control_convention():
    """In the pinned Cabello control, check weight == [1, |v|^2] (|v|^2 in Q(i sqrt3)).

    Coordinates there are ints or [[re_rat, re_surd],[im_rat, im_surd]] with
    re = re_rat + re_surd*sqrt3 and im = im_rat + im_surd*sqrt3.  The squared
    norm is computed exactly as an element a + b sqrt3 of Q(sqrt3).
    """
    g = json.loads(CONTROL.read_text())
    n_checked = 0
    for side in ("alice", "bob"):
        for setting in g[side]:
            for eff in setting:
                a_tot = Fraction(0)
                b_tot = Fraction(0)   # coefficient of sqrt3
                for z in eff["vector"]:
                    if type(z) is int:
                        re = (Fraction(z), Fraction(0))
                        im = (Fraction(0), Fraction(0))
                    else:
                        (r0, r1), (i0, i1) = z
                        re = (Fraction(r0), Fraction(r1))
                        im = (Fraction(i0), Fraction(i1))
                    for (c0, c1) in (re, im):
                        # (c0 + c1 s)^2 = c0^2 + 3 c1^2 + 2 c0 c1 s
                        a_tot += c0 * c0 + 3 * c1 * c1
                        b_tot += 2 * c0 * c1
                assert b_tot == 0
                w = eff["weight"]
                assert w == [1, int(a_tot)] and a_tot.denominator == 1, (w, a_tot)
                n_checked += 1
    return n_checked


# ------------------------------------------------- measurements (M)
def check_measurements(alice, bob):
    out = {}
    # Alice: rank-one projectors, pairwise orthogonal, summing to I.
    for x, setting in enumerate(alice):
        ops = [outer(v, w) for v, w in setting]
        tot = ZERO3
        for E in ops:
            tot = mat_add(tot, E)
            assert mat_mul(E, E) == E, f"Alice {x}: effect not idempotent"
            assert sum(E[i][i] for i in range(3)) == 1, f"Alice {x}: trace != 1"
        for E, F in combinations(ops, 2):
            assert mat_mul(E, F) == ZERO3
        assert tot == ID3, f"Alice {x}: does not sum to I"
        assert len(ops) == 3
    out["alice_settings"] = len(alice)
    out["alice_outcomes"] = [len(s) for s in alice]
    # Bob: w>0, v != 0 gives a PSD rank-one effect; completeness exactly.
    for y, setting in enumerate(bob):
        tot = ZERO3
        for v, w in setting:
            assert w > 0 and any(v), f"Bob {y}: non-PSD or zero effect"
            tot = mat_add(tot, outer(v, w))
        assert tot == ID3, f"Bob {y}: effects sum to {tot}, not I"
        # distinct effects (no duplicated outcome)
        ops = [outer(v, w) for v, w in setting]
        assert len(set(ops)) == len(ops), f"Bob {y}: duplicated effect"
    out["bob_settings"] = len(bob)
    out["bob_outcomes"] = [len(s) for s in bob]
    return out


# ------------------------------------------------- probabilities (P)
def kron_expectation(psi, A, B):
    """<psi|A (x) B|psi> with psi indexed 3*i + j (i: Alice, j: Bob). Real data."""
    tot = Fraction(0)
    for i, j, k, l in product(range(3), repeat=4):
        c = psi[3 * i + j] * psi[3 * k + l]
        if c:
            tot += c * A[i][k] * B[j][l]
    return tot


def joint_table(state, alice, bob):
    psi = [state[i][j] for i in range(3) for j in range(3)]
    norm = sum(z * z for z in psi)
    assert norm > 0
    Aops = [[outer(v, w) for v, w in s] for s in alice]
    Bops = [[outer(v, w) for v, w in s] for s in bob]
    P = {}
    for x, y in product(range(len(alice)), range(len(bob))):
        tab = [[kron_expectation(psi, A, B) / norm for B in Bops[y]] for A in Aops[x]]
        for row in tab:
            for p in row:
                assert p >= 0, (x, y, p)
        assert sum(sum(r) for r in tab) == 1, (x, y)
        P[(x, y)] = tab
    return P


def float_sanity(state, alice, bob, P):
    """Labelled floating-point sanity check with numpy.kron and normalized vectors."""
    psi = np.array([[float(z) for z in row] for row in state]).reshape(9)
    psi = psi / np.linalg.norm(psi)
    worst = 0.0
    for x, y in P:
        for a, (va, wa) in enumerate(alice[x]):
            A = float(wa) * np.outer(va, va)
            for b, (vb, wb) in enumerate(bob[y]):
                B = float(wb) * np.outer(vb, vb)
                p = psi @ np.kron(A, B) @ psi
                worst = max(worst, abs(p - float(P[(x, y)][a][b])))
    return worst


# ------------------------------------------------- classical value (C)
def classical_word_first(V, nA, nB, nb):
    best = -1
    best_words = []
    hist = {}
    for word in product(range(3), repeat=nA):
        score = 0
        for y in range(nB):
            score += max(sum(V[(x, y)][word[x]][b] for x in range(nA)) for b in range(nb[y]))
        hist[score] = hist.get(score, 0) + 1
        if score > best:
            best, best_words = score, [word]
        elif score == best:
            best_words.append(word)
    return best, best_words, hist


def classical_bob_first(V, nA, nB, nb):
    """All Bob deterministic strategies at once; integer numpy arrays only."""
    shape = tuple(nb)
    total = np.zeros(shape, dtype=np.int16)
    for x in range(nA):
        best_x = None
        for a in range(3):
            acc = np.zeros(shape, dtype=np.int16)
            for y in range(nB):
                vec = np.array([V[(x, y)][a][b] for b in range(nb[y])], dtype=np.int16)
                sh = [1] * nB
                sh[y] = nb[y]
                acc = acc + vec.reshape(sh)
            best_x = acc if best_x is None else np.maximum(best_x, acc)
        total = total + best_x
    m = int(total.max())
    n_at_max = int((total == m).sum())
    n_perfect = int((total == nA * nB).sum())
    return m, n_at_max, n_perfect, int(total.size)


def classical_sat(V, nA, nB, nb):
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool

    def build(skip=None):
        pool = IDPool()
        A = {(x, a): pool.id(("A", x, a)) for x in range(nA) for a in range(3)}
        B = {(y, b): pool.id(("B", y, b)) for y in range(nB) for b in range(nb[y])}
        cls = []
        for x in range(nA):
            lits = [A[(x, a)] for a in range(3)]
            cls += CardEnc.equals(lits=lits, bound=1, vpool=pool, encoding=EncType.pairwise).clauses
        for y in range(nB):
            lits = [B[(y, b)] for b in range(nb[y])]
            cls += CardEnc.equals(lits=lits, bound=1, vpool=pool, encoding=EncType.pairwise).clauses
        for x, y in product(range(nA), range(nB)):
            if (x, y) == skip:
                continue
            for a in range(3):
                for b in range(nb[y]):
                    if not V[(x, y)][a][b]:
                        cls.append([-A[(x, a)], -B[(y, b)]])
        return cls, A, B

    cls, A, B = build()
    with Solver(name="cadical195", bootstrap_with=cls) as s:
        perfect_exists = s.solve()
    one_off = []
    for x, y in product(range(nA), range(nB)):
        cls, A, B = build(skip=(x, y))
        with Solver(name="cadical195", bootstrap_with=cls) as s:
            if s.solve():
                model = set(l for l in s.get_model() if l > 0)
                word = tuple(next(a for a in range(3) if A[(xx, a)] in model) for xx in range(nA))
                resp = tuple(next(b for b in range(nb[yy]) if B[(yy, b)] in model) for yy in range(nB))
                # exact re-verification of the model
                fails = [(xx, yy) for xx in range(nA) for yy in range(nB)
                         if not V[(xx, yy)][word[xx]][resp[yy]]]
                assert fails == [(x, y)], fails
                one_off.append({"pair": [x, y], "word": list(word), "bob": list(resp)})
    return perfect_exists, one_off


# ------------------------------------------------- survivors (S)
def survives(V, word, y, nb_y):
    return any(all(V[(x, y)][word[x]][b] for x in range(len(word))) for b in range(nb_y))


def survivor_stats(V, nA, nB, nb):
    words = list(product(range(3), repeat=nA))
    surv = {y: {w for w in words if survives(V, w, y, nb[y])} for y in range(nB)}
    cum = []
    cur = set(words)
    after9 = None
    for y in range(nB):
        cur &= surv[y]
        cum.append(len(cur))
        if y == 8:
            after9 = sorted(cur)
    loo = []
    for y in range(nB):
        rest = set(words)
        for z in range(nB):
            if z != y:
                rest &= surv[z]
        loo.append(len(rest))
    per_setting_excluded = [len(words) - len(surv[y]) for y in range(nB)]
    return cum, after9, loo, per_setting_excluded


# ------------------------------------------------- README rebuild (R)
def readme_construction():
    """Rebuilt from the prose of followup/README.md, section 'Matching construction'."""
    e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    rows = [(1, 2, 2), (2, 1, -2), (2, -2, 1)]
    cols = [tuple(rows[r][c] for r in range(3)) for c in range(3)]   # columns of the matrix
    alice = [[(v, Fraction(1)) for v in e]]
    for s2, s3 in product((1, -1), repeat=2):          # independent signs on coords 2,3
        alice.append([((c[0], s2 * c[1], s3 * c[2]), Fraction(1, 9)) for c in cols])
    bob = []
    for i, j in combinations(range(3), 2):
        k = 3 - i - j
        for a, b in ((1, 1), (1, 2), (2, 1)):
            u = [0, 0, 0]; u[i] = a; u[j] = b
            t = [0, 0, 0]; t[i] = b; t[j] = -a
            basis = [e[k], tuple(u), tuple(t)]
            bob.append([(v, Fraction(1, sum(z * z for z in v))) for v in basis])
    tenth = []
    for r, w in ((1, Fraction(5, 128)), (3, Fraction(3, 128))):
        for s, t in product((2, -2), repeat=2):
            tenth.append(((r, s, t), w))
    eleventh = [((v[1], v[0], v[2]), w) for v, w in tenth]
    bob += [tenth, eleventh]
    return alice, bob


def as_operator_multiset(setting):
    return sorted(outer(v, w) for v, w in setting)


def compare_to_readme(alice, bob):
    ra, rb = readme_construction()
    res = {}
    for name, got, ref in (("alice", alice, ra), ("bob", bob, rb)):
        got_ms = [as_operator_multiset(s) for s in got]
        ref_ms = [as_operator_multiset(s) for s in ref]
        res[name + "_same_order"] = got_ms == ref_ms
        res[name + "_same_as_sets_of_settings"] = sorted(got_ms) == sorted(ref_ms)
    weights_10_11 = sorted({w for s in bob[9:] for _, w in s})
    res["weights_in_POVM_settings_10_11"] = [str(w) for w in weights_10_11]
    # The README does not fix the order of Alice's four signed copies.  Record
    # the (s2, s3) sign pattern of each JSON setting relative to the columns.
    cols = [(1, 2, 2), (2, 1, -2), (2, -2, 1)]
    signs = []
    for setting in alice[1:]:
        found = [(s2, s3) for s2, s3 in product((1, -1), repeat=2)
                 if as_operator_multiset(setting) ==
                 as_operator_multiset([((c[0], s2 * c[1], s3 * c[2]), Fraction(1, 9)) for c in cols])]
        assert len(found) == 1
        signs.append(list(found[0]))
    res["alice_signed_copy_order_in_json_(s2,s3)"] = signs
    # Outcome k of every Alice setting is e_k or a ray with |coordinate k| = 1 (k = 0,1,2).
    res["alice_outcome_k_has_unit_coordinate_k"] = all(
        abs(v[k]) == 1 and (x == 0 or all(abs(v[j]) == 2 for j in range(3) if j != k))
        for x, setting in enumerate(alice) for k, (v, _) in enumerate(setting))
    return res


# ------------------------------------------------- main
def main(outpath):
    t0 = time.time()
    res = {"game_file": str(GAME)}
    state, alice, bob = load_game(GAME)
    nA, nB = len(alice), len(bob)
    nb = [len(s) for s in bob]
    log(f"loaded: {nA} Alice settings, {nB} Bob settings, Bob outcomes {nb}")

    res["format_control_effects_checked"] = control_convention()
    log(f"F: pinned control uses weight=[1,|v|^2] on all {res['format_control_effects_checked']} effects")

    res["measurements"] = check_measurements(alice, bob)
    log("M: Alice projective, Bob complete PSD POVMs (exact)")

    P = joint_table(state, alice, bob)
    res["state_norm_squared"] = str(sum(z * z for row in state for z in row))
    res["pairs"] = len(P)
    res["float_sanity_max_abs_err"] = float_sanity(state, alice, bob, P)
    log(f"P: {len(P)} pairs, every table sums to 1 exactly; float sanity {res['float_sanity_max_abs_err']:.2e}")

    # Convention check: put Alice on the second tensor factor (psi indexed 3*j + i).
    psi_t = [state[i][j] for j in range(3) for i in range(3)]
    normt = sum(z * z for z in psi_t)
    for (x, y), tab in P.items():
        for a, (va, wa) in enumerate(alice[x]):
            for b, (vb, wb) in enumerate(bob[y]):
                assert kron_expectation(psi_t, outer(vb, wb), outer(va, wa)) / normt == tab[a][b]
    res["probabilities_independent_of_tensor_order"] = True
    V = {k: [[1 if p > 0 else 0 for p in row] for row in tab] for k, tab in P.items()}
    cells = sum(3 * nb[y] for x, y in P)
    accepted = sum(sum(map(sum, V[k])) for k in V)
    res["answer_cells"] = cells
    res["accepted_cells"] = accepted
    qv = sum(Fraction(1, len(P)) * sum(P[k][a][b] for a in range(3) for b in range(nb[k[1]]) if V[k][a][b])
             for k in P)
    res["quantum_value_uniform"] = str(qv)
    assert qv == 1
    # cross-check V against the 'nonzero dot product' description
    for (x, y), tab in V.items():
        for a, (va, _) in enumerate(alice[x]):
            for b, (vb, _) in enumerate(bob[y]):
                assert tab[a][b] == (1 if sum(p * q for p, q in zip(va, vb)) != 0 else 0)
    log(f"Q: quantum value {qv}; accepted {accepted}/{cells} cells; V == [dot != 0]")

    best1, best_words, hist = classical_word_first(V, nA, nB, nb)
    res["classical_word_first"] = {"best_correct_pairs": best1, "value": str(Fraction(best1, nA * nB)),
                                   "words_attaining": [list(w) for w in best_words],
                                   "score_histogram": {str(k): hist[k] for k in sorted(hist)}}
    log(f"C1: word-first max {best1}/{nA*nB}, attained by {len(best_words)} words")
    w0 = best_words[0]
    resp = [max(range(nb[y]), key=lambda b: sum(V[(x, y)][w0[x]][b] for x in range(nA))) for y in range(nB)]
    wins = sum(V[(x, y)][w0[x]][resp[y]] for x in range(nA) for y in range(nB))
    assert wins == best1
    res["explicit_best_classical_strategy"] = {"alice_word": list(w0), "bob_answers": resp,
                                               "pairs_won": wins,
                                               "pairs_lost": [[x, y] for x in range(nA) for y in range(nB)
                                                              if not V[(x, y)][w0[x]][resp[y]]]}

    t1 = time.time()
    best2, n_at_max, n_perfect, n_strat = classical_bob_first(V, nA, nB, nb)
    res["classical_bob_first"] = {"best_correct_pairs": best2, "bob_strategies": n_strat,
                                  "bob_strategies_attaining_max": n_at_max,
                                  "bob_strategies_with_perfect_alice_reply": n_perfect,
                                  "seconds": round(time.time() - t1, 2)}
    log(f"C2: Bob-first max {best2}/{nA*nB} over {n_strat} Bob strategies ({n_at_max} attain it, {n_perfect} perfect)")
    assert best1 == best2

    perfect_exists, one_off = classical_sat(V, nA, nB, nb)
    res["classical_sat"] = {"perfect_strategy_exists": perfect_exists,
                            "pairs_that_can_be_the_only_failure": [o["pair"] for o in one_off],
                            "example_one_failure_strategies": one_off[:3]}
    log(f"C3: SAT perfect strategy exists = {perfect_exists}; {len(one_off)} pairs can be the unique failure")

    cum, after9, loo, excl = survivor_stats(V, nA, nB, nb)
    res["cumulative_survivors"] = cum
    res["survivors_after_nine"] = [list(w) for w in after9]
    res["leave_one_out_survivors"] = loo
    res["words_excluded_by_each_setting"] = excl
    log(f"S: cumulative {cum}; after nine {after9}; leave-one-out {loo}")

    res["readme_comparison"] = compare_to_readme(alice, bob)
    log(f"R: {res['readme_comparison']}")

    # ------------- verdicts against the claim
    claim = {
        "quantum_value_exactly_1": qv == 1,
        "classical_value_exactly_54_over_55": Fraction(best1, nA * nB) == Fraction(54, 55),
        "no_perfect_classical_strategy": (not perfect_exists) and best1 < nA * nB and n_perfect == 0,
        "cumulative_matches_[193,151,117,85,58,37,23,11,3,1,0]": cum == [193, 151, 117, 85, 58, 37, 23, 11, 3, 1, 0],
        "after_nine_are_constant_words": after9 == [(k,) * 5 for k in range(3)],
        "leave_one_out_matches_(12,8,8,12,8,8,12,8,8,1,1)": loo == [12, 8, 8, 12, 8, 8, 12, 8, 8, 1, 1],
        "accepted_541_of_645": (accepted, cells) == (541, 645),
        # Bob: same settings in the same order; Alice: same settings, order of the
        # four signed copies unspecified by the README (so compared as a set).
        "json_matches_readme": (res["readme_comparison"]["bob_same_order"]
                                and res["readme_comparison"]["alice_same_as_sets_of_settings"]
                                and res["readme_comparison"]["alice_outcome_k_has_unit_coordinate_k"]),
        "weights_5/128_and_3/128": res["readme_comparison"]["weights_in_POVM_settings_10_11"] == ["3/128", "5/128"],
        "outcome_counts_9x3_2x8": nb == [3] * 9 + [8] * 2,
    }
    res["claim_checks"] = claim
    res["seconds_total"] = round(time.time() - t0, 2)
    res["log"] = LOG
    Path(outpath).write_text(json.dumps(res, indent=1))
    log(json.dumps(claim, indent=1))
    return all(claim.values())


if __name__ == "__main__":
    out = sys.argv[1] if len(sys.argv) > 1 else str(HERE / "logs" / "game_audit.json")
    ok = main(out)
    print("ALL CLAIM CHECKS PASS" if ok else "SOME CLAIM CHECK FAILED")
    sys.exit(0 if ok else 1)
