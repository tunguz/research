"""Exact controls for the rational winding certificate."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parent))
from wind import (circle, cosine_boxes, crossing, evaluate, exterior, lower_bound, sign,
                  model, read_intervals, schur, winding, P7, Q, UNITS)


def boxes(a):
    return [[v*UNITS]*2 for v in a]


class Tests(unittest.TestCase):
    def test_circle(self):
        z=list(circle(13))
        self.assertEqual(len(z),52)
        for (a,b,d),(x,y,t) in zip(z,z[1:]+z[:1]):
            self.assertEqual(a*a+b*b,d*d)
            self.assertGreater(a*y-b*x,0)
            self.assertLessEqual(13**2*((a*t-d*x)**2+(b*t-d*y)**2),4*d*d*t*t)

    def test_gaussian_horner(self):
        a,b,d=evaluate([-4,2,6],(3,4,5))
        self.assertEqual((a,b,d),(208,-56,25))

    def test_axis(self):
        self.assertEqual(crossing((0,-3),(1,4)),1)
        self.assertEqual(crossing((1,4),(0,-3)),-1)
        self.assertEqual(crossing((-1,-4),(0,3)),0)
        with self.assertRaises(ValueError):
            crossing((1,-1),(-1,1))
        with self.assertRaises(ValueError):
            crossing((2,0),(1,1))

    def test_degree_loss_and_repetitions(self):
        # p=z^6 (z-3)^2 (z+2) has three exterior zeros.
        p = boxes([0]*6+[18,-3,-4,1])
        result=winding(p)
        self.assertEqual((result['inside'],result['outside']),(6,3))
        self.assertEqual(winding(boxes([0]*8+[1]))['inside'],8)
        self.assertEqual(winding(boxes([3,1]))['inside'],0)

    def test_uncertainty(self):
        p = [[2*UNITS,4*UNITS],[UNITS]*2]
        self.assertEqual(winding(p)['outside'],1)
        p[0][0]=UNITS
        with self.assertRaisesRegex(ValueError,'separation'):
            winding(p)
        with self.assertRaisesRegex(ValueError,'separation'):
            winding(boxes([-1,1]))
        with self.assertRaisesRegex(ValueError,'separation'):
            winding(boxes([1,0,1]))

    def test_cosine_product(self):
        p=boxes([3,-2,1])
        self.assertEqual(cosine_boxes(p),[[z*UNITS**2]*2 for z in (14,-16,6)])
        with self.assertRaisesRegex(ValueError,'minimum'):
            lower_bound(p)
        d=lower_bound(boxes([-50,1]))
        self.assertEqual(d['growth_floor'],100)
        self.assertEqual(d['minimum_lower'],49**2)
        self.assertEqual(d['derivative2'],100)

    def test_finite_brackets(self):
        # Exact real roots 4/3, 3 and 110 in u.
        p=boxes([-1320,1442,-343,3])
        vals = exterior(p)
        for row,x in zip(vals,[Q(6,5),Q(27,10),Q(99)],strict=True):
            self.assertLess(row['lower'],x)
            self.assertGreater(row['upper'],x)
            self.assertLess(row['upper']-row['lower'],Q(1,10**24))
        self.assertEqual(sign(p,Q(3)),0)
        with self.assertRaisesRegex(ValueError,'finite root signs'):
            exterior(boxes([1,1]))

    def test_schur(self):
        self.assertEqual(schur([1,0,2])['inside'],2)
        self.assertEqual(schur([3,1,0,1])['inside'],0)
        with self.assertRaisesRegex(ValueError,'degenerate'):
            schur([1,1])

    def test_model(self):
        p=[[u*(UNITS//1024)]*2 for u in [0]*74+P7]
        r=model(p)
        self.assertEqual(r['perturbation'],0)
        self.assertGreater(r['schur']['min_gap'],Q('.01264'))
        self.assertEqual(winding(p)['outside'],3)
        self.assertGreater(lower_bound(p)['deflated_lower'],1300)
        p[0]=[UNITS//2048]*2
        with self.assertRaisesRegex(ValueError,'rounding'):
            model(p)
        p[:4]=[[UNITS//2500]*2]*4
        with self.assertRaisesRegex(ValueError,'perturbation'):
            model(p)

    def test_schema(self):
        p=boxes([0]*81+[1])
        self.assertEqual(read_intervals(json.dumps(dict(p=p))),p)
        with self.assertRaisesRegex(ValueError,'scale'):
            read_intervals(json.dumps(dict(p=p,bits=127)))
        for bad in (p[:-1],p[:-1]+[[0,0]],[[True,1]]+p[1:],[[2,1]]+p[1:]):
            with self.assertRaises(ValueError):
                read_intervals(json.dumps(dict(p=bad)))


if __name__=='__main__':
    unittest.main()
