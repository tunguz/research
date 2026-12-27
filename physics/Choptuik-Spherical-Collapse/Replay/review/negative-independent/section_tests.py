"""Checks of the moving-section interpolation and response data interface."""
from fractions import Fraction as F
import tempfile
from pathlib import Path
import unittest
import struct
from flint import arb, ctx
from section import (angular, ball, cell_weight, columns, decimal, derivative, directed,
                     integrate, matrix, pred_target, AMPLITUDE, MULTIPLIER, ROOT)
from section_clock import cardinal, log_E, residual
import pred_clock
import target_weights


def exact(values, y):
    x = 2*y-1
    u, v = F(1), x
    ans = F(0)
    for c in values:
        ans += c*u
        u, v = v, 2*x*v-u
    return ans


class SectionTests(unittest.TestCase):
    def setUp(self):
        ctx.prec = 160

    def test_primitive(self):
        a = [arb(x) for x in (3,0,-7,2,8,9,11,13)]
        p = integrate(a)
        self.assertTrue(sum((-1)**i*c for i,c in enumerate(p)).contains(0))
        self.assertTrue(all(u.contains(v) for u,v in zip(derivative(p),a+[0],strict=True)))

    def test_profile_by_independent_power_series(self):
        import json
        def slope(file, degree):
            rows = json.loads((ROOT/"plan/centre_cone/results"/
                               ("bondi_stage4_"+file+".json")).read_text())
            c = rows.get("rt_w", rows.get("n_chebyshev"))
            den = rows.get("denominator",2**rows.get("bits",0))
            # T'_j(-1) = (-1)^(j-1) j^2. The derivative of 2N+yN'
            # is 3N' at zero.
            s = F(sum(2*(-1)**(j+1)*j*j*v for j,v in enumerate(c)),den)
            return s*(3 if degree else 1)*(AMPLITUDE*MULTIPLIER)**degree
        profiles = pred_target()
        for i,name in enumerate(("ray_initial","refined_mode","quadratic_profile")):
            self.assertTrue(sum((-1)**j*c for j,c in enumerate(profiles[i,0])).overlaps(
                ball(slope(name,i))))

    def test_extrapolated_phase(self):
        x=[F(i,2**27)/AMPLITUDE for i in range(-2,3)]
        a=matrix(x)
        for k in range(5):
            for i in range(5):
                self.assertTrue(sum(a[i,j]*ball(t**k) for j,t in enumerate(x)).contains(int(i==k)))

    def test_chord(self):
        a={(0,0):[1,3,-7,11,1,-4],(0,1):[-3,1,1],
           (0,2):[3,5],(4,0):[2,-1],(3,2):[-1,0,-1]}
        n=16
        vals=angular({p:list(map(arb,cs)) for p,cs in a.items()},n)
        for j in range(n):
            theta=(arb(j)+ball("1/2"))/n
            y=F(str(float((1-theta.cos_pi())/2)))
            # The use of float merely chooses a rational interior point.
            self.assertGreater(ball(y),(1-(arb(j)/n).cos_pi())/2)
            self.assertLess(ball(y),(1-(arb(j+1)/n).cos_pi())/2)
            for u,v in ((F(-1),F(-1)),(F(1),F(1)),(F(1,4),F(-6,7))):
                value=sum(u**k*v**l*exact(cs,y) for (k,l),cs in a.items())
                self.assertTrue(vals[j].contains(ball(value)))

    def test_interior_weight_knot(self):
        w=[2700]*129
        w[97]=313
        s=1<<41
        p=cell_weight(w,96*s+1,98*s-1)
        self.assertTrue(p.overlaps(ball("313/10000")))
        self.assertTrue(cell_weight(w,128*s,128*s).overlaps(ball("27/100")))

    def test_bad_peak_and_size(self):
        with tempfile.TemporaryDirectory() as temp:
            folder=Path(temp)
            file=folder/"pred.end"
            file.write_bytes(bytes(31))
            with self.assertRaisesRegex(ArithmeticError,"response size"):
                columns(folder,"pred")
            data=bytearray(2*1025*16)
            struct.pack_into("<d",data,16,1.0)
            file.write_bytes(data)
            with self.assertRaisesRegex(ArithmeticError,"peak"):
                columns(folder,"pred")
            struct.pack_into("<d",data,0,1.0)
            file.write_bytes(data)
            with self.assertRaisesRegex(ArithmeticError,"terminal tube"):
                columns(folder,"pred")

    def test_final_rounding(self):
        for q in (F(1,3),F(1,17**24),F(1,2**40)):
            self.assertLessEqual(F(decimal(ball(q),False)),q)
            self.assertGreaterEqual(F(decimal(ball(q))),q)

    def test_clock_cardinals(self):
        for i in range(9):
            for j in range(9):
                x = F(j-4,4)
                self.assertEqual(sum(v*x**k for k,v in enumerate(cardinal(i))), int(i==j))

    def test_rational_log(self):
        ctx.prec = 320
        for x in (F(1,4), F(3,10), F(7,16)):
            low,high = log_E(x)
            oracle = ball(x).log()
            self.assertTrue(low <= directed(oracle,False) <= directed(oracle) <= high)

    def test_cubic_clock_variation_and_guard(self):
        A,E = [F(".5132")],[F(".3"),F(0),F(0),F("1e-4")]
        _,delta = residual(A,E,[F(1),F(2)])
        self.assertEqual(delta,F(1,2999))
        with self.assertRaisesRegex(ArithmeticError,"integrated density"):
            residual(A,E+[F(".01")],[F(1),F(2)])

    def test_fresh_time(self):
        import json
        raw=ROOT/"tmp"
        cap=ctx.cap
        result=pred_clock.verify(raw,generate_witness="fresh")
        self.assertEqual(result,pred_clock.verify(raw))
        self.assertEqual((ctx.prec,ctx.cap),(160,cap))
        coeffs=pred_clock.radial(raw)
        T=pred_clock.period()
        nums=json.loads(pred_clock.PATH.read_bytes())
        ctx.prec=640
        for i in (0,1,9):
            altered=nums.copy()
            altered[i]+=1<<(pred_clock.BITS-160)
            with self.assertRaisesRegex(ArithmeticError,"clock coefficient"):
                pred_clock.certify(coeffs,T,altered)

    def test_target_polynomials(self):
        # (2+y d/dy) T_3(2y-1) = -2+54y-192y^2+160y^3.
        self.assertEqual(target_weights.powers([0,0,0,1]),[-2,54,-192,160])
        ctrl,unit=target_weights.bernstein([1,3,7],2)
        halves=target_weights.split(ctrl)
        for i,(a,b,c) in enumerate(halves):
            for t in (F(0),F(1,7),F(1,2),F(1)):
                y=(i+t)/2
                self.assertEqual((a*(1-t)**2+2*b*(1-t)*t+c*t*t)/(unit*4),
                                 (1+3*y+7*y*y)/2)

    def test_weighted_profile(self):
        # Degree-elevated linear target, with piecewise linear weight.
        w=[10000]*129
        w[83]=2345
        gain=target_weights.weighted([0,1,2],2,w)
        exact=F(83*10000,128*2345)*target_weights.SCALE
        self.assertTrue(exact<=gain<exact+1)


if __name__ == "__main__":
    unittest.main()
