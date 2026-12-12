"""Optional regression tests with python-sat on the actual encodings."""
from itertools import product
import unittest
from exceptional import Exceptional,HERE
from controls import fixtures
import json,gzip


def pin(sat,m):
    for row,values in zip(sat.E,m["rows"]):
        for e,x in zip(row,values):
            sat.add("test",[e if x=="1" else -e])


class SolverChecks(unittest.TestCase):
    def test_physical(self):
        for name,m in fixtures():
            with self.subTest(name=name):
                sat=Exceptional(m["alice"],m["bob"],useful=False,obstruction=name=="cabello")
                try:
                    pin(sat,m)
                    if name=="cabello":
                        sat.all_words()
                    self.assertIs(sat.solve(10.),True)
                    self.assertEqual(sat.decode(),m)
                finally:
                    sat.cnf.delete()

    def test_sparse_branch(self):
        for active in (False,True):
            s=Exceptional([3]*5,[3]*5,kind="sparse",useful=False,obstruction=active)
            try:
                self.assertIs(s.solve(10.),not active)
            finally:
                s.cnf.delete()

    def test_threshold(self):
        s=Exceptional([3],[3],obstruction=False,useful=False)
        try:
            L=[s.new() for _ in range(5)]
            T=s.counts_to(L,3)
            for bits in product((0,1),repeat=5):
                lits=[v if b else -v for v,b in zip(L,bits)]
                for k,v in enumerate(T,1):
                    exact=v if sum(bits)>=k else -v
                    self.assertTrue(s.cnf.solve(assumptions=lits+[exact]))
                    self.assertFalse(s.cnf.solve(assumptions=lits+[-exact]))
        finally:
            s.cnf.delete()

    def test_strata(self):
        runs=json.loads(gzip.decompress((HERE/"runs/hunt.json.gz").read_bytes()))["runs"]
        for kind in ("planes","mixed","copies"):
            d=next(r for r in runs if r["kind"]==kind and r["records"])
            r=d["records"][0]
            s=Exceptional(*d["profile"],kind=kind)
            try:
                pin(s,r["mask"])
                for side,indices in zip(s.maps,r["representatives"]):
                    for row,index in zip(side,indices):
                        s.add("test",[row[index]])
                self.assertIs(s.solve(10.),True)
            finally:
                s.cnf.delete()


if __name__=="__main__":
    unittest.main()
