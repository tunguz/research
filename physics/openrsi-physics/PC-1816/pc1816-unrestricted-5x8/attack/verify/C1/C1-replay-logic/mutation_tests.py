#!/usr/bin/env python3
"""Non-vacuity (mutation) tests for Astra's three replay scripts.

Goal: show that the assertions behind the receipt fields would actually fire on
wrong inputs, i.e. that reproducing the receipt is evidence and not an echo of
constants.  Nothing in followup/ is modified: mutated copies live in ./mut/.

  W1-W4  witness checker (copied + mutated script/JSON pairs, run as subprocess)
  L1-L3  lower-bound checker: SEEDS[:6] negative control, leave-one-seed-out,
         and a mutated H-certificate entry
  E1-E3  library checker: cover() vs brute-force minimum hitting set on random
         instances; Cabello subset needs exactly 9; blocked-subset counts.
Usage: python3 -B mutation_tests.py   (writes logs/mutation_tests.json)
"""
import itertools
import json
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
FOLLOW = HERE.parents[3] / "followup"
MUT = HERE / "mut"
PY = sys.executable


def run_witness_variant(name, script_edit, json_edit):
    d = MUT / name
    if d.exists():
        shutil.rmtree(d)
    d.mkdir(parents=True)
    src = (FOLLOW / "verify_real_analogue_witness.py").read_text()
    new_src = script_edit(src)
    (d / "verify_real_analogue_witness.py").write_text(new_src)
    game = json.loads((FOLLOW / "real-analogue-game.json").read_text())
    game = json_edit(game)
    (d / "real-analogue-game.json").write_text(json.dumps(game))
    p = subprocess.run([PY, "-B", str(d / "verify_real_analogue_witness.py")],
                       capture_output=True, text=True)
    last = (p.stderr.strip().splitlines() or [""])[-1]
    return {"variant": name, "script_changed": new_src != src, "exit": p.returncode,
            "assertion_fired": "AssertionError" in p.stderr, "stderr_last": last,
            "stdout_head": p.stdout[:120]}


def witness_tests():
    out = []
    ident = lambda x: x
    # W0: unmodified copy must pass (control for the harness itself).
    out.append(run_witness_variant("W0_unmodified_copy", ident, ident))

    # W1: drop the eleventh Bob setting in both construction and JSON.
    def s1(src):
        return src.replace("for k in (0,1):", "for k in (0,):")

    def j1(g):
        g["bob"] = g["bob"][:10]
        return g
    out.append(run_witness_variant("W1_drop_last_bob_setting", s1, j1))

    # W2: change the 5/128 weight to 6/128 consistently (POVM completeness must fail).
    def s2(src):
        return src.replace("((1,5),(3,3))", "((1,6),(3,3))")

    def j2(g):
        for setting in g["bob"][9:]:
            for o in setting:
                if o["weight"] == [5, 128]:
                    o["weight"] = [6, 128]
        return g
    out.append(run_witness_variant("W2_weight_5_to_6_over_128", s2, j2))

    # W3: JSON-only mutation (one vector sign) must be caught by the JSON==construction check.
    def j3(g):
        x, y, z = g["bob"][0][1]["vector"]
        g["bob"][0][1]["vector"] = [x, -y, z]   # flip one coordinate sign
        return g
    out.append(run_witness_variant("W3_json_only_vector_change", ident, j3))

    # W4: replace the projective pair (a,b)=(1,2) by (1,3) consistently in script and JSON;
    # the bases stay orthonormal but the survivor pattern must change.
    def s4(src):
        return src.replace("for a,b in ((1,1),(1,2),(2,1)):", "for a,b in ((1,1),(1,3),(2,1)):")

    def j4(g):
        # regenerate Bob's nine projective settings exactly as the mutated script does
        from fractions import Fraction
        from itertools import combinations
        axes = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        bob = []
        for i, j in combinations(range(3), 2):
            for a, b in ((1, 1), (1, 3), (2, 1)):
                u = [0, 0, 0]
                v = [0, 0, 0]
                u[i], u[j] = a, b
                v[i], v[j] = b, -a
                sett = []
                for vec in (axes[3 - i - j], tuple(u), tuple(v)):
                    w = Fraction(1, sum(c * c for c in vec))
                    sett.append({"weight": [w.numerator, w.denominator], "vector": list(vec)})
                bob.append(sett)
        g["bob"] = bob + g["bob"][9:]
        return g
    out.append(run_witness_variant("W4_projective_pair_1_2_to_1_3", s4, j4))
    return out


def lower_bound_tests():
    sys.path.insert(0, str(FOLLOW))
    import verify_real_analogue as vra
    res = {}
    full = vra.verify()
    res["L0_full_seeds"] = full
    try:
        vra.verify(vra.SEEDS[:6])
        res["L1_first_six_seeds"] = "PASSED (negative control did not fire)"
    except AssertionError as e:
        res["L1_first_six_seeds"] = f"AssertionError: {e}"
    loo = {}
    for i in range(len(vra.SEEDS)):
        seeds = vra.SEEDS[:i] + vra.SEEDS[i + 1:]
        try:
            r = vra.verify(seeds)
            loo[i] = f"passes, cap {r['max_unseparated_weight']}"
        except AssertionError as e:
            loo[i] = f"AssertionError: {e}"
    res["L2_leave_one_seed_out"] = loo
    # L3: mutate the H certificate (off-diagonal 120 -> 140): the planar PSD assertion must fail.
    src = (FOLLOW / "verify_real_analogue.py").read_text()
    mutated = src.replace("h = (-224, 0, 225, 120, 0, 0)", "h = (-224, 0, 225, 140, 0, 0)")
    assert mutated != src
    d = MUT / "L3_h_offdiag_140"
    d.mkdir(parents=True, exist_ok=True)
    (d / "verify_real_analogue.py").write_text(mutated)
    p = subprocess.run([PY, "-B", str(d / "verify_real_analogue.py")], capture_output=True, text=True)
    res["L3_h_offdiag_140"] = {"exit": p.returncode, "assertion_fired": "AssertionError" in p.stderr,
                               "stderr_last": (p.stderr.strip().splitlines() or [""])[-1]}
    # L4: mutate the box bound so the uniform tr(KG) bound is weakened (1/350 -> 1/300 i.e. 144->168);
    # tells whether the certificates have slack in the off-diagonal bound.
    mutated2 = src.replace("+144*sum(map(abs,k[3:]))", "+168*sum(map(abs,k[3:]))")
    assert mutated2 != src
    d2 = MUT / "L4_offdiag_bound_1_over_300"
    d2.mkdir(parents=True, exist_ok=True)
    (d2 / "verify_real_analogue.py").write_text(mutated2)
    p = subprocess.run([PY, "-B", str(d2 / "verify_real_analogue.py")], capture_output=True, text=True)
    res["L4_offdiag_bound_1_over_300"] = {"exit": p.returncode,
                                          "assertion_fired": "AssertionError" in p.stderr,
                                          "stderr_last": (p.stderr.strip().splitlines() or [""])[-1]}
    return res


def brute_min_hitting(clauses, nbits):
    for k in range(0, nbits + 1):
        for comb in itertools.combinations(range(nbits), k):
            m = sum(1 << b for b in comb)
            if all(c & m for c in clauses):
                return k
    return None


def library_tests():
    sys.path.insert(0, str(FOLLOW))
    import check_eisenstein_products as cep
    from e57_search import bases_of, e57
    res = {}
    # E1: cover() vs brute force on random instances.
    rng = random.Random(20261206)
    mism = 0
    trials = 0
    for _ in range(600):
        nbits = rng.randint(4, 11)
        ncl = rng.randint(1, 25)
        clauses = set()
        for _ in range(ncl):
            c = 0
            while not c:
                c = sum(1 << b for b in range(nbits) if rng.random() < rng.choice((0.15, 0.3, 0.5)))
            clauses.add(c)
        opt = brute_min_hitting(clauses, nbits)
        for budget in range(0, nbits + 1):
            sol = cep.cover(list(clauses), budget)
            ok = sol is not None
            if ok != (budget >= opt):
                mism += 1
            if ok:
                m = sum(1 << b for b in sol)
                if not all(c & m for c in clauses) or len(sol) > budget:
                    mism += 1
            trials += 1
    res["E1_cover_vs_bruteforce"] = {"instances": 600, "budget_queries": trials, "mismatches": mism}
    # E2: Cabello subset {0,10,13,18,21}: budget 8 -> None, budget 9 -> cover.
    rays = e57()
    orthogonal, bases = bases_of(rays)
    count = len(bases)
    allowed = [sum(1 << (b * count + y) for y, basis in enumerate(bases)
                   for b, other in enumerate(basis) if not orthogonal[ray][other])
               for ray in range(len(rays))]
    idx = (0, 10, 13, 18, 21)
    cl = cep.word_clauses([bases[x] for x in idx], allowed, count)
    res["E2_cabello_subset"] = {"budget8": cep.cover(cl, 8), "budget9": cep.cover(cl, 9),
                                "n_clauses": len(cl)}
    # E3: blocked counts for 5- and 6-subsets (cross-check of the C1 numbers 26331 / 74469).
    for size in (5, 6):
        blocked = 0
        total = 0
        for comb in itertools.combinations(range(count), size):
            total += 1
            if cep.word_clauses([bases[x] for x in comb], allowed, count) is None:
                blocked += 1
        res[f"E3_blocked_{size}"] = {"total": total, "blocked": blocked, "unblocked": total - blocked}
    # E4: library closed under complex conjugation (needed to read Hermitian orthogonality as
    # the physical bilinear Phi_3 predicate with Alice relabelled by conjugation).
    from zw import canon, conj
    rayset = set(rays)
    conj_closed = all(canon(tuple(conj(c) for c in r)) in rayset for r in rays)
    basis_set = {frozenset(b) for b in bases}
    idx_of = {r: i for i, r in enumerate(rays)}
    conj_idx = [idx_of[canon(tuple(conj(c) for c in r))] for r in rays]
    bases_conj_closed = all(frozenset(conj_idx[i] for i in b) in basis_set for b in bases)
    res["E4_conjugation_closure"] = {"rays_closed": conj_closed, "bases_closed": bases_conj_closed}
    return res


def main():
    MUT.mkdir(exist_ok=True)
    report = {"python": sys.version.split()[0]}
    report["witness"] = witness_tests()
    report["lower_bound"] = lower_bound_tests()
    report["library"] = library_tests()
    text = json.dumps(report, indent=2, default=str)
    (HERE / "logs" / "mutation_tests.json").write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
