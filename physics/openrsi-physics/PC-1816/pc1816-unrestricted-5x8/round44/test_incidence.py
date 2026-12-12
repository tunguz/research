"""Optional SAT regressions. The main replay has no external dependencies."""
from itertools import combinations
import json
from pathlib import Path
import unittest

from incidence import base, Incidence, PREVIOUS
from hunt import hunt
from phases import discover, verify
from fixed.generate import construct, cabello_alice, bar
from signed.verify import LABELS, PINS
from realize import check


def fixture(name):
    return json.loads((PREVIOUS/(name+".json")).read_text())


def rows(model, mask):
    return [v if value=="1" else -v for row,s in zip(model.E,mask["rows"]) for v,value in zip(row,s)]


class GeneratorTests(unittest.TestCase):
    def test_tile(self):
        # Exhaust every labelled ternary tile by assumptions, independently
        # checking what the incidence filter should allow.
        s=Incidence(base.template(1,1,3))
        try:
            for n in range(512):
                r=[f"{n:09b}"[i:i+3] for i in (0,3,6)]
                span=all("1" in row for row in r+list(zip(*r)))
                C4=any(sum(x==y=="0" for x,y in zip(a,b))>=2 for a,b in combinations(r,2))
                self.assertEqual(s.cnf.solve(assumptions=rows(s,dict(rows=r))),span and not C4)
        finally:
            s.cnf.delete()

    def test_positive(self):
        for name in ("controls/cabello","controls/povm"):
            m=fixture(name)
            s=Incidence(m)
            try:
                self.assertTrue(s.solve(3))
                self.assertEqual(s.decode(),m)
                self.assertIsNone(discover(m))
                self.assertEqual(bool(s.conflicts(4)),name.endswith("povm"))
            finally:
                s.cnf.delete()

    def test_fixed_dependent(self):
        # Prescribed active slots can be proportional in a non-triple.
        m=dict(alice=[4],bob=[4],rows=["1100","1100","0010","0001"])
        s=Incidence(m)
        try:
            self.assertTrue(s.solve(3))
            self.assertEqual(s.decode(),m)
            self.assertEqual(check(m,timeout_ms=2500,
                directions={k:[[[[int(i==j),0] for i in range(3)] for j in (0,0,1,2)]]
                            for k in ("alice","bob")}),"sat")
        finally:
            s.cnf.delete()

    def test_variable(self):
        # Embed the known repeated-ray game with six inactive slots per input.
        mask=fixture("controls/cabello")
        m=Incidence(base.template(5,9),True,lex=False)
        try:
            for i,row in enumerate(m.E):
                for j,v in enumerate(row):
                    x,y = 3*(i//9)+i%9,3*(j//9)+j%9
                    pos=i%9<3 and j%9<3 and mask["rows"][x][y]=="1"
                    m.add("test",[v if pos else -v])
            self.assertTrue(m.solve(5))
            self.assertEqual(m.decode(),mask)
            self.assertFalse(m.conflicts(8))
            self.assertEqual([len(set(t)) for t in m.representatives()],[15,21])
        finally:
            m.cnf.delete()

    def test_crosscheck(self):
        # No supplied Bob coordinates. Export the newly constructed witness
        # through the old linear-weight realization interface.
        A=cabello_alice()
        frames,_,_,chosen=construct(A)
        B=[frames[j] for j in chosen]
        def side(F):
            return [[[list(bar(z)) for z in u] for u in g] for g in F]
        from realize import pinned_support
        m=base.template(5,9,3)
        directions=dict(alice=side(A),bob=side(B))
        m["rows"]=["".join("1" if e else "0" for e in row) for row in pinned_support(m,directions)]
        self.assertEqual(check(m,directions=directions),"sat")
        self.assertIsNone(base.classical(m))
        self.assertIsNone(discover(m))

    def test_negative(self):
        for key in ["f25","f9_unit","f9_null"]:
            m=fixture("bench/"+key)
            s=Incidence(m)
            try:
                self.assertTrue(s.solve(3))
                self.assertEqual(s.decode(),m)
                self.assertFalse(s.conflicts(32))
                self.assertTrue(verify(m,discover(m)))
            finally:
                s.cnf.delete()
        s=Incidence(fixture("bench/core"))
        try:
            self.assertFalse(s.solve(3))
        finally:
            s.cnf.delete()

    def test_trigger(self):
        # Six anchors with one missing phase per pair group.
        chosen=[p for p in LABELS if p[0]!=p[1]]
        mask=dict(alice=[3]*5,bob=[3]*6+[4,9],rows=[
            "".join("0" if i in z else "?" for p in chosen for z in PINS[p])+"?"*13
            for i in range(15)])
        self.assertEqual(hunt(mask)["status"],"registered input veto")

    def test_feedback(self):
        trial=hunt(base.template(5,8,3),True,steps=20,seconds=5,screening=True)
        self.assertTrue(trial["turns"]>0)
        for item in trial["items"]:
            if item["decision"]=="phase":
                self.assertTrue(verify(item["mask"],item["certificate"]))


if __name__=="__main__":
    unittest.main()
