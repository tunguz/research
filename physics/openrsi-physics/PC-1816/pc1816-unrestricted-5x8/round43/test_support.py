"""Solver regression tests. Only the Master tests need python-sat and Z3."""
from itertools import combinations, permutations, product
import json
from pathlib import Path
import unittest

import seven
from solve import grouped, run, rules
from support import (Master, blocks, classical, gram_conflicts, local_conflicts,
                     rank_conflicts, responses, template, transpose)


HERE = Path(__file__).parent


def load(path):
    return json.loads((HERE / (path + ".json")).read_text())


def zeros(mask):
    return dict(mask, rows=[r.replace("1", "?") for r in mask["rows"]])


def matrices(mask):
    R = [[s == "1" for s in row] for row in mask["rows"]]
    E = blocks([len(R[0])]*len(R))
    return R, [[j+1 for j in t] for t in E]


class TestExact(unittest.TestCase):
    def test_positive(self):
        control = load("controls/cabello")
        self.assertFalse(classical(control))
        self.assertEqual(run(zeros(control))["candidate"], control)
        # Exactly eight surviving words on each one-input deletion.
        R, _ = matrices(control)
        A, B = blocks(control["alice"]), blocks(control["bob"])
        for k in range(9):
            pairs = list(responses(R, A, B[:k]+B[k+1:]))
            self.assertEqual(len(pairs), 8)
            for u, v in pairs:
                self.assertTrue(all(R[i][j] for i, j in product(u, v)))
        povm = load("controls/povm")
        self.assertEqual(run(povm)["status"], "forced-classical")
        self.assertFalse(classical(zeros(povm)))
        for m in (control, povm):
            R, E = matrices(m)
            self.assertFalse(list(rank_conflicts(R, E)))
            self.assertFalse(list(gram_conflicts(R, E, blocks(m["bob"]))))
            self.assertFalse(list(gram_conflicts(transpose(R), transpose(E), blocks(m["alice"]))))

    def test_negative(self):
        for name in ["core", "f25", "f9_unit", "f9_null"]:
            m = load("bench/" + name)
            self.assertFalse(classical(m))
            self.assertEqual(run(zeros(m))["status"], "certified-veto")
            R, E = matrices(m)
            self.assertEqual(bool(list(rank_conflicts(R, E))), name == "core")
            self.assertEqual(bool(list(gram_conflicts(R, E, blocks(m["bob"])))
                                  + list(gram_conflicts(transpose(R), transpose(E),
                                                        blocks(m["alice"])))), name == "core")

    def test_rules(self):
        for n in [6, 7]:
            for chosen in combinations(seven.LABELS, n):
                if n == 6 and len({p[0] for p in chosen}) != 2:
                    continue
                m = seven.sparse(chosen, 5)
                self.assertEqual(run(m)["status"], "certified-veto")
                self.assertIn("active triples", rules(zeros(m))["rule"])
        self.assertIsNone(rules(load("controls/cabello")))

    def test_rank_lemmas(self):
        # Exhaust all binary 4x4 supports, compare the 2+2 implementation
        # with direct determinants with a unique nonzero product.
        E = [[4*i+j+1 for j in range(4)] for i in range(4)]
        pm = [sum(1 << (4*i+p[i]) for i in range(4)) for p in permutations(range(4))]
        for mask in range(1 << 16):
            R = [[bool(mask >> (k-1) & 1) for k in row] for row in E]
            cuts = list(rank_conflicts(R, E))
            self.assertEqual(bool(cuts), sum((mask & m) == m for m in pm) == 1)
            for cut in cuts:
                self.assertEqual(len(set(map(abs, cut))), 10)
                self.assertFalse(any(bool(mask >> (abs(k)-1) & 1) == (k > 0) for k in cut))

    def test_gram_lemmas(self):
        for mask in range(1 << 12):
            E = [[6*i+j+1 for j in range(6)] for i in range(2)]
            R = [[bool(mask >> (k-1) & 1) for k in row] for row in E]
            cuts = list(gram_conflicts(R, E, blocks([3,3])))
            counts = [sum(R[0][j] and R[1][j] for j in t) for t in blocks([3,3])]
            self.assertEqual(bool(cuts), sorted(counts) == [0,1])
            for cut in cuts:
                self.assertFalse(any(bool(mask >> (abs(k)-1) & 1) == (k > 0) for k in cut))

    def test_plane_guard(self):
        R, E = matrices(dict(rows=["000001"]))
        tag, clause = next(local_conflicts(R, E, [[0]], [range(6)], [7], range(8,14)))
        self.assertEqual(tag, "plane")
        self.assertEqual(set(clause), {-7, -8, -9, -10, -11, -12, 1, 2, 3, 4, 5})


class TestMaster(unittest.TestCase):
    def test_solve(self):
        c = load("controls/cabello")
        directions = load("controls/cabello_rays")
        for m in (c, zeros(c)):
            result = run(m, use_rules=False, directions=directions, steps=500)
            self.assertEqual(result["status"], "solver-sat")
            self.assertEqual(result["candidate"], c)
            self.assertEqual(result["iterations"], 1)
        for name in ["f25", "f9_unit", "f9_null"]:
            m = load("bench/"+name)
            self.assertEqual(run(m, use_rules=False, screen=True)["status"], "screen-survivor")
        self.assertEqual(run(load("bench/core"), use_rules=False, screen=True)["status"],
                         "solver-unsat")

    def test_padding(self):
        for pairs in [False, True]:
            self.check_padding(pairs)

    def check_padding(self, pairs):
        # Insert the positive control in a 9-slot variable-profile master.
        # Learned clauses from unrelated proposals must not eliminate it.
        T = Master(template(5,9), True, pairs=pairs)
        try:
            for _ in range(20):
                self.assertTrue(T.solve(5))
                T.decode()
                if not T.separate(32):
                    break
            c = load("controls/cabello")
            for i, row in enumerate(T.E):
                for j, v in enumerate(row):
                    pos = i%9 < 3 and j%9 < 3 and c["rows"][3*(i//9)+i%9][3*(j//9)+j%9]=="1"
                    T.add("pin", [v if pos else -v])
            self.assertTrue(T.solve(5))
            self.assertEqual(T.decode(), c)
            self.assertFalse(T.separate(64))
        finally:
            T.cnf.delete()

    def test_grouped(self):
        for name in ["f25", "f9_unit", "f9_null", "core"]:
            m = zeros(load("bench/"+name))
            self.assertEqual(grouped(m)["status"], "certified-veto")
        self.assertEqual(grouped(zeros(load("controls/cabello")))["status"], "certified-witness")
        m = seven.sparse(seven.LABELS[1:-1], 4)
        self.assertEqual(grouped(m)["status"], "certified-veto")
        self.assertIsNone(rules(zeros(m), refined=False))
        self.assertEqual(grouped(dict(alice=[1], bob=[2], rows=["??"]))["status"], "solver-unsat")

    def test_incomplete(self):
        result = run(template(5,8), variable=True, steps=1)
        self.assertEqual(result["status"], "unknown")
        self.assertEqual(result["reason"], "iteration limit")


if __name__ == "__main__":
    unittest.main()
