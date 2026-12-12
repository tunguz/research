#!/usr/bin/env python3
"""Negative controls for game_audit.py and a MILP (HiGHS) cross-check of the classical value.

Uses only this folder's game_audit.py (own code) and the game JSON.
  * MILP: maximize the number of question pairs won by a deterministic
    classical strategy; the returned integer solution is re-verified exactly
    and the optimum is compared with the exhaustive exact value (54).
    (HiGHS is floating point internally; the exact value is established by
    the exhaustive enumerations in game_audit.py, this is a cross-check.)
  * Negative controls: each perturbation must be detected.
"""
import copy
import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import game_audit as ga  # noqa: E402


def support(state, alice, bob):
    P = ga.joint_table(state, alice, bob)
    return {k: [[1 if p > 0 else 0 for p in row] for row in tab] for k, tab in P.items()}


def milp_value(V, nA, nB, nb):
    idx = {}
    for x in range(nA):
        for a in range(3):
            idx[("A", x, a)] = len(idx)
    for y in range(nB):
        for b in range(nb[y]):
            idx[("B", y, b)] = len(idx)
    for x in range(nA):
        for y in range(nB):
            idx[("z", x, y)] = len(idx)
    n = len(idx)
    rows, lo, hi = [], [], []
    for x in range(nA):
        r = np.zeros(n); r[[idx[("A", x, a)] for a in range(3)]] = 1
        rows.append(r); lo.append(1); hi.append(1)
    for y in range(nB):
        r = np.zeros(n); r[[idx[("B", y, b)] for b in range(nb[y])]] = 1
        rows.append(r); lo.append(1); hi.append(1)
    for x in range(nA):
        for y in range(nB):
            for a in range(3):
                for b in range(nb[y]):
                    if not V[(x, y)][a][b]:
                        r = np.zeros(n)
                        r[idx[("z", x, y)]] = 1; r[idx[("A", x, a)]] = 1; r[idx[("B", y, b)]] = 1
                        rows.append(r); lo.append(-np.inf); hi.append(2)
    c = np.zeros(n)
    for x in range(nA):
        for y in range(nB):
            c[idx[("z", x, y)]] = -1
    res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi),
               integrality=np.ones(n), bounds=Bounds(0, 1))
    assert res.status == 0, res.message
    sol = np.round(res.x).astype(int)
    word = [next(a for a in range(3) if sol[idx[("A", x, a)]]) for x in range(nA)]
    resp = [next(b for b in range(nb[y]) if sol[idx[("B", y, b)]]) for y in range(nB)]
    wins = sum(V[(x, y)][word[x]][resp[y]] for x in range(nA) for y in range(nB))
    return int(round(-res.fun)), wins, word, resp


def perfect_classical_exists(V, nA, nB, nb):
    for word in product(range(3), repeat=nA):
        if all(any(all(V[(x, y)][word[x]][b] for x in range(nA)) for b in range(nb[y])) for y in range(nB)):
            return list(word)
    return None


def expect_failure(label, fn):
    try:
        fn()
    except AssertionError as e:
        return {"control": label, "detected": True, "how": f"AssertionError: {str(e)[:80]}"}
    return {"control": label, "detected": False}


def main(out):
    state, alice, bob = ga.load_game(ga.GAME)
    nA, nB, nb = len(alice), len(bob), [len(s) for s in bob]
    V = support(state, alice, bob)
    report = {}
    opt, wins, word, resp = milp_value(V, nA, nB, nb)
    report["milp"] = {"optimum_pairs_won": opt, "solution_reverified_pairs_won": wins,
                      "alice_word": word, "bob_answers": resp}
    print("MILP optimum", opt, "re-verified", wins, flush=True)

    controls = []
    # 1. Drop Bob setting 11: a perfect classical strategy must appear (leave-one-out = 1 survivor).
    V10 = support(state, alice, bob[:10])
    w = perfect_classical_exists(V10, nA, 10, nb[:10])
    controls.append({"control": "drop Bob setting 11", "detected": w is not None,
                     "how": f"perfect classical Alice word {w}"})
    # 2. Drop Bob setting 10.
    Vd = support(state, alice, bob[:9] + bob[10:])
    w = perfect_classical_exists(Vd, nA, 10, nb[:9] + nb[10:])
    controls.append({"control": "drop Bob setting 10", "detected": w is not None,
                     "how": f"perfect classical Alice word {w}"})
    # 3. Weight 5/128 -> 5/127 in setting 10: completeness must fail.
    bad = copy.deepcopy(bob)
    v0, _ = bad[9][0]
    bad[9][0] = (v0, Fraction(5, 127))
    controls.append(expect_failure("weight 5/128 -> 5/127", lambda: ga.check_measurements(alice, bad)))
    # 4. Swap the two weights (5/128 <-> 3/128) in setting 11.
    bad = copy.deepcopy(bob)
    bad[10] = [(v, Fraction(3, 128) if w_ == Fraction(5, 128) else Fraction(5, 128)) for v, w_ in bad[10]]
    controls.append(expect_failure("swap 5/128 and 3/128 in setting 11", lambda: ga.check_measurements(alice, bad)))
    # 5. Flip one sign in an Alice vector: projector / orthogonality check must fail.
    bada = copy.deepcopy(alice)
    v, w_ = bada[2][1]
    bada[2][1] = ((v[0], v[1], -v[2]), w_)
    controls.append(expect_failure("flip a sign in Alice setting 2 outcome 1",
                                   lambda: ga.check_measurements(bada, bob)))
    report["negative_controls"] = controls
    for c_ in controls:
        print(c_, flush=True)
    Path(out).write_text(json.dumps(report, indent=1))
    ok = (opt == 54 and wins == 54 and all(c_["detected"] for c_ in controls if c_["detected"] is not None))
    print("CONTROLS+MILP OK" if ok else "CONTROLS+MILP PROBLEM")
    return ok


if __name__ == "__main__":
    out = sys.argv[1] if len(sys.argv) > 1 else str(HERE / "logs" / "controls_and_milp.json")
    sys.exit(0 if main(out) else 1)
