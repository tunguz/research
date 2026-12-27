"""Sensitivity and exact polynomial controls for the positive-branch supplement."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from math import comb
import unittest

import check_leaves as leaf
import check_mass as mass


class Controls(unittest.TestCase):
    def parameters(self):
        return leaf.inputs()

    def test_stopping_sign(self):
        data = self.parameters()
        data['trapping/leaves'][5][0][14] = Q(0)
        with self.assertRaises(ValueError):
            leaf.leaf_checks(data)

    def test_hole_in_cover(self):
        data = self.parameters()
        del data['trapping/leaves'][0][1]
        with self.assertRaises(ValueError):
            leaf.leaf_checks(data)

    def test_terminal_error_at_equality(self):
        data = self.parameters()
        row = next(r for r in data['flow/paths'] if r['tag']=='p')
        row['final'][0] = Q('.000277')
        with self.assertRaises(ValueError):
            leaf.paths(data)

    def test_mass_floor(self):
        data = self.parameters()
        tight = next(r for r in data['trapping/leaves'][5] if r[:2]==[15,64])
        # E changes in this control. s_I and the stopping sign stay fixed.
        tight[5] *= Q(99,100)
        with self.assertRaises(ValueError) as exc:
            leaf.leaf_checks(data)
        self.assertIn('mass',str(exc.exception))

    def test_moments(self):
        # T0, T1 and T2 on the normalized radius, evaluated at the right time face.
        self.assertEqual(leaf.density_integral([[1<<104,7,3<<104],[1<<103]]), Q(1,2))

    def test_all_monomials_on_closed_subinterval(self):
        for j in range(9):
            h = leaf.bernstein([Q(i,8)**j for i in range(9)])
            for a,b in [(Q(0),Q(1,16)),(Q(1,5),Q(2,3)),(Q(7,8),Q(1))]:
                prefix,_ = leaf.split(h,b)
                _,part = leaf.split(prefix,a/b)
                for t in (Q(0),Q(3,13),Q(1)):
                    value = sum(u*comb(8,i)*t**i*(1-t)**(8-i) for i,u in enumerate(part))
                    self.assertEqual(value,(a+t*(b-a))**j)

    def test_printed_intermediate_values(self):
        # The old three short upward displays cannot close the original target.
        _,t,_ = mass.read_inputs()
        I,E,late = map(Q,('.010563','.053929','.001553'))
        direct = (Q('.00018')+2*(mass.K*mass.M**2+mass.K**2/8)+Q('.722')*I**2)
        energy = (mass.sqrt_hi(direct)+E)**2+late
        base = (1+Q('2.32e-15'))/Q('.0003322')
        price = 1500*(1-1/mass.ex(2*energy))*mass.ex(4*t)*mass.power(base,Q('.37396071601257412325'))
        self.assertGreater(price,542130)
        self.assertLess(price,542158)

    def test_below_actual_upper_estimate(self):
        lo,hi,_ = mass.read_inputs()
        with redirect_stdout(StringIO()), self.assertRaisesRegex(ValueError,'mass comparison'):
            mass.mass_check(lo,hi,Q('.0034'),Q('.722'),533813)


if __name__ == '__main__':
    unittest.main()
