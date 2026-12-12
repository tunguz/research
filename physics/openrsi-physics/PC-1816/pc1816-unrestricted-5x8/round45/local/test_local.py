"""Regression tests for active, reduced support checks. No SAT or SDP package."""
from itertools import combinations, product
import json
from pathlib import Path
import unittest

if __package__:
    from . import filter as f, census
else:
    import filter as f
    import census
import phases


def transpose(m):
    return dict(alice=m["bob"], bob=m["alice"], rows=list(map("".join, zip(*m["rows"]))))


def alternate_families(n):
    """Build complement matroids by rank, independently of the class formulas."""
    slots = set(range(n))
    out = set()
    for labels in product(range((1, 2, 6)[n-3]), repeat=n):
        def rank(T):
            return min(n-3, len({labels[i] for i in T} - {0}))
        if any(rank(slots - {i, j}) != n-3 for i, j in combinations(slots, 2)):
            continue
        family = []
        for bits in range(1, 1 << n):
            S = {i for i in slots if bits >> i & 1}
            if all(rank(S - {i}) == rank(S) for i in S):
                family.append(bits)
        out.add(frozenset(family))
    return out


class LocalTests(unittest.TestCase):
    def test_complement(self):
        for n, count in enumerate((1, 5, 31), 3):
            self.assertEqual(len(f.families(n)), count)
            self.assertEqual(set(f.families(n)), alternate_families(n))

    def test_controls(self):
        root = Path(__file__).resolve().parents[2] / "round43" / "controls"
        for name in ("povm", "cabello"):
            m = json.loads((root / (name + ".json")).read_text())
            self.assertIsNone(f.discover(m))
            self.assertIsNone(f.discover(transpose(m)))

    def check_example(self, m, kind):
        for mask in (m, transpose(m)):
            self.assertIsNone(phases.discover(mask))
            cert = json.loads(json.dumps(f.discover(mask)))
            self.assertEqual(cert["test"][0], kind)
            pins = f.verify(mask, cert)
            self.assertTrue(pins)
            self.assertTrue(all(0 <= i < sum(mask["alice"])*sum(mask["bob"]) for i in pins))
            if cert["proofs"]:
                cert["proofs"][0][0][0] *= 2
                self.assertRaises(ValueError, f.verify, mask, cert)

    def test_frame(self):
        m = dict(alice=[4], bob=[3], rows="100 010 001 001".split())
        self.check_example(m, "frame")

    def test_axis(self):
        m = dict(alice=[3, 3], bob=[3], rows="001 010 111 001 110 111".split())
        self.check_example(m, "axis")
        # An extra unrestricted ray removes the first orthogonality premise.
        m2 = dict(alice=[4, 3], bob=[3], rows="001 010 111 111 001 110 111".split())
        self.assertIsNone(f.discover(m2))
        self.assertRaises(ValueError, f.verify, m2, f.discover(m))

    def test_planar(self):
        m = dict(alice=[5, 3], bob=[3], rows="010 100 110 110 001 100 010 001".split())
        self.check_example(m, "real")
        # The rotated basis in README.md is a genuine complex positive control.
        m["rows"][-3:-1] = ["110", "110"]
        self.assertIsNone(f.discover(m))

    def test_aligned(self):
        m = dict(alice=[3, 3], bob=[3, 4],
                 rows="1001110 0101110 0010001 1111111 1111111 1110001".split())
        self.check_example(m, "aligned")

    def test_square(self):
        m = dict(alice=[4], bob=[4], rows="1001 1100 0110 0011".split())
        t = f.tables_for(m)[0]
        rule, = t.squares()
        pins = set()
        eq, b = t.equation(rule, pins)
        self.assertEqual(pins, set(range(16)))
        self.assertEqual(b, 0)
        self.assertEqual(set(eq.values()), {-1, 1})
        zeros = tuple(sum(1 << j for j, a in enumerate(r) if a == "0") for r in m["rows"])
        A, B = census.witness(zeros, 4)
        terms = {-1: census.U, 1: census.U}
        for p, sign in eq.items():
            i, j = divmod(p, 4)
            terms[sign] = census.mul(terms[sign], census.dot(A[i], B[j]))
        self.assertNotEqual(terms[1], census.O)
        self.assertEqual(terms[1], terms[-1])

    def test_census_filter(self):
        for m, n in census.COUNTS:
            for rows, _ in census.patterns(m, n):
                mask = dict(alice=[m], bob=[n], rows=[
                    "".join("0" if r >> j & 1 else "1" for j in range(n)) for r in rows])
                self.assertIsNone(f.discover(mask))


if __name__ == "__main__":
    unittest.main()
