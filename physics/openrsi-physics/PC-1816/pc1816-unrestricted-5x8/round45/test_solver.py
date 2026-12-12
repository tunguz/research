"""Optional python-sat checks of the actual encodings and transported clauses."""
import unittest
from controls import fixtures,guards
from profile_sat import Profile
from refine import Refined
from transport import impose


def bind(sat,mask):
    for row,bits in zip(sat.E,mask["rows"]):
        for x,v in zip(row,bits):
            sat.add("test",[x if v=="1" else -x])


class TestProfiles(unittest.TestCase):
    def test_exact_controls(self):
        for name,mask in fixtures():
            for cls in (Profile,Refined):
                with self.subTest(name=name,model=cls.__name__):
                    sat=cls(mask["alice"],mask["bob"],order=False)
                    try:
                        bind(sat,mask)
                        if name=="cabello":
                            sat.all_words()
                        self.assertIs(sat.solve(10.),True)
                        self.assertEqual(sat.decode(),mask)
                    finally:
                        sat.cnf.delete()

    def test_guard_needed(self):
        for full,(fixed,extra) in guards():
            sat=Refined(full["alice"],full["bob"],order=False)
            try:
                bind(sat,full)
                impose(sat,(fixed,extra))
                self.assertIs(sat.solve(10.),True)
                impose(sat,(fixed,[]))
                self.assertIs(sat.solve(10.),False)
            finally:
                sat.cnf.delete()


if __name__=="__main__":
    unittest.main()
