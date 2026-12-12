"""Exact fixtures for the alternating products and their proof checker."""
from copy import deepcopy
from itertools import combinations
import json
from pathlib import Path
import sys
import unittest

if __package__:
    from . import moments as M
    from . import replay
else:
    import moments as M
    import replay
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "round45"))
from controls import fixtures
from local import filter as previous


def transpose(m):
    return dict(alice=m["bob"], bob=m["alice"], rows=list(map("".join, zip(*m["rows"]))))


def combine(m):
    """Merge the first two outputs at every row input into one effect."""
    rows = []
    old = iter(m["rows"])
    for size in m["alice"]:
        rows.append("".join(map(max, zip(next(old), next(old)))))
        rows.extend(next(old) for _ in range(size-2))
    return dict(alice=[x-1 for x in m["alice"]], bob=m["bob"], rows=rows)


def example():
    return dict(alice=[4, 4, 4], bob=[3, 3],
                rows="101110 100111 110111 110111 111110 011111 111110 011111 "
                     "111101 111101 110100 011111".split())


class MomentTests(unittest.TestCase):
    def test_known_controls(self):
        for name, m in fixtures():
            for q in (m, combine(m), transpose(combine(transpose(m))),
                      combine(transpose(combine(m)))):
                with self.subTest(name=name, settings=(q["alice"], q["bob"])):
                    self.assertIsNone(M.discover(q, depth=5, rounds=4, strengthen=True))

    def test_lower_rank(self):
        # Qubit Z, X, and split Z measurements on a Bell pair.
        q = dict(alice=[2, 2, 3], bob=[2, 2, 3], rows=
                 "1011110 0111001 1110111 1101111 1011110 1011110 0111001".split())
        for m in (q, transpose(q), dict(alice=[1], bob=[1], rows=["1"])):
            self.assertIsNone(M.discover(m, depth=5, rounds=4, strengthen=True))

    def test_induced_example(self):
        m = next(m for key, m in replay.masks() if key == "sweep.55.0")
        self.assertEqual(example()["rows"], [m["rows"][i][:3]+m["rows"][i][18:21]
                         for i in (*range(4), *range(12, 16), *range(20, 24))])
        for q in (example(), transpose(example())):
            self.assertIsNone(previous.discover(q))
            proof = json.loads(json.dumps(M.discover(q)))
            self.assertTrue(M.verify(q, proof))
            # Check the ordinary input-pair and same-side overlap screens.
            for R in (q, transpose(q)):
                rows = R["rows"]
                for r, t in combinations(rows, 2):
                    offset = 0
                    counts = set()
                    for n in R["bob"]:
                        counts.add(sum(r[j] == t[j] == "1" for j in range(offset, offset+n)))
                        offset += n
                    self.assertFalse({0, 1} <= counts)
                for g in M.Layout(R).groups[:len(R["alice"])]:
                    for i, j in combinations(g, 2):
                        offset = 0
                        for n in R["bob"]:
                            self.assertLessEqual(sum(rows[i][k] == rows[j][k] == "0"
                                                     for k in range(offset, offset+n)), 1)
                            offset += n

    def test_pins_and_rules(self):
        m = example()
        proof = M.discover(m)
        pins = M.verify(m, proof)
        self.assertEqual(len(pins), 20)
        m2 = deepcopy(m)
        m2["rows"] = ["".join(v if 6*i+j in pins else "1" for j, v in enumerate(row))
                      for i, row in enumerate(m["rows"])]
        self.assertEqual(pins, M.verify(m2, proof))
        for i in range(len(proof["steps"])):
            changed = deepcopy(proof)
            changed["steps"].pop(i)
            self.assertRaises(ValueError, M.verify, m, changed)
        changed = deepcopy(proof)
        changed["steps"][0][3] = 1.0
        self.assertRaises(ValueError, M.verify, m, changed)
        # Rewrite a rank-one argument using its equivalent lifted rays.
        t = M.Layout(m)
        def layer(i):
            return t.n*t.side[i] + i
        s = proof["steps"][0]
        _, i, _, _, _, v, w, u = s
        s[4:] = ["ray", layer(v), layer(w), layer(u), layer(i)]
        self.assertEqual(pins, M.verify(m, proof))
        s[-1] += t.n
        self.assertRaises(ValueError, M.verify, m, proof)


if __name__ == "__main__":
    unittest.main()
