"""Exact alternatives and falsification tests for the high-mode proof."""
from math import comb, factorial
from pathlib import Path
import sys
import unittest

from flint import acb, acb_series, arb, ctx, fmpq as Q, fmpq_series as Series

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build
import optics
import radial


class OpticsTest(unittest.TestCase):
    def setUp(self):
        self.arith = ctx.prec, ctx.cap
        ctx.prec, ctx.cap = 192, 8

    def tearDown(self):
        ctx.prec, ctx.cap = self.arith

    def test_projected_square_exact_hilbert_solve(self):
        n = 80
        num,den = radial.deficit(n)
        inv = [[(-1)**(i+j)*(i+j+1)*comb(n+i,n-j-1)*comb(n+j,n-i-1)
                *comb(i+j,i)**2 for j in range(n)] for i in range(n)]
        for t in (Q(1,17),Q(9,16),Q(43,44)):
            moments = [Q(1,2*(i+1))-t**(i+1)/((i+1)*(i+3)) for i in range(n)]
            poly = [sum(x*y for x,y in zip(row,moments)) for row in inv]
            for j in range(n):
                self.assertEqual(moments[j],sum(c/(i+j+1) for i,c in enumerate(poly)))
            exact = Q(1,4)-t/5-sum(c*b for c,b in zip(poly,moments))
            got = sum(c*t**i for i,c in enumerate(num.coeffs()))/den
            self.assertEqual(got,exact)

    def test_bernstein_range(self):
        with ctx.workprec(640):
            h = radial.Bernstein()
            for i in (0,12,77,511):
                a,b = arb(i)/512,arb(i+1)/512
                cap = h.upper(a,b)
                for j in range(17):
                    exact = h.q(a+(b-a)*j/16)
                    self.assertFalse(exact > cap*cap)

    def test_ray_direction_polynomial(self):
        ell = arb(2).log()
        m = 21
        l = ell/arb('0.168')
        p = [acb(3,-2),acb(0),acb(-7,2),acb(2),acb(0),acb(1,5)]
        x0 = arb(-2)/3
        s = acb_series([0,1])
        x = 1+(x0-1)*(s*ell).exp()
        impulse = acb(0,l*m/2)
        various = [acb_series([1]),x]
        for _ in range(len(p)-2):
            various.append(2*x*various[-1]-various[-2])
        y = sum(ci*Ti for ci,Ti in zip(p,various))*(s*impulse).exp()
        for k in range(7):
            if k:
                p = radial.ray_step(p,impulse,ell,k)
            actual = sum(c*T[0] for c,T in zip(p,various))
            self.assertTrue(actual.overlaps(y[k]))

    def test_signed_harmonic_cells(self):
        nt,nr = 147,43
        ell = arb(2).log()
        nu = arb('0.168')
        l = ell/nu
        m = 7
        poly = [acb(3,-8),acb(-2,1)]+[acb(0)]*(radial.N-1)
        b = radial.Bundle(({m:poly},[arb(0)]*5),nu,ell,
                          radial.radial_matrix(nr,ell),nt,nr)
        phases = [0,29,113,nt-1]
        table = b.project(phases)
        a = acb(0,m*l/2)
        for r,i in enumerate(phases):
            boxes = list(b.jets(table,r))
            for k in (i,i+1):
                tau = 2*arb.pi()*k/nt
                z = acb(0,m*tau/2).exp()
                self.assertTrue(b.clock(table,r).contains((z*sum(poly)).real))
                for j in (0,9,32,nr-1):
                    for t in (j,j+1):
                        s = arb(t)/nr
                        e = z*(a*(s-1)).exp()
                        for d,box in enumerate(boxes[j]):
                            want = e*((poly[0]+poly[1])*a**d
                                   -poly[1]*(s*ell).exp()*(a+ell)**d)
                            self.assertTrue(box.contains(want.real/factorial(d)))

    def test_composed_chart(self):
        mesh = optics.Mesh(arb('0.168'),4,[arb(0)]*4)
        # Narrow cell permits point checks. Supply the derivatives t_s,... separately.
        ell = mesh.log2
        c = optics.Cell(arb('0.25'),arb('0.25')+arb('1e-38'),ell)
        q = [arb(i) for i in ("0.125",2,-3,5,-1)]
        E = arb(1)
        u = [arb(i) for i in (1,2,3,-7,4)]
        J,Jx,Jxx,h,ht,*v = optics.ray(mesh,c,q,u,E)
        from flint import arb_series
        x = arb_series([0,1])
        t = 2-arb('1.75')*(-ell*x).exp()
        e = (mesh.shift*arb_series(q).integral()).exp()
        y = t*e
        j = y.derivative()/t.derivative()
        jx = -j.derivative()/t.derivative()
        jxx = -jx.derivative()/t.derivative()
        for ref,tested in zip((j,jx,jxx,e/j,(e/j).derivative()/t.derivative()),(J,Jx,Jxx,h,ht)):
            self.assertTrue(tested.contains(ref[0]))
        n = mesh.qscale*arb_series(u)/y.derivative()
        for f in v:
            self.assertTrue(f.contains(n[0]))
            n = n.derivative()/y.derivative()

    def test_source_exact_derivatives(self):
        # Rational Taylor solutions of the untransformed constraints, with free initial variations.
        y = Series([Q(2,3),1])
        J = Series([Q(5,4),Q(-2,7),Q(13,31)])
        n = Series([Q(-5,9),-2,3,-1,4])
        w = 2*n+y*n.derivative()
        G = Series([Q(3,4)])
        S = Series([Q(9,7)])
        for _ in range(4):
            G = G[0]+(2*y*n*n*G).integral()
            S = S[0]+((2*n*n*G-3*S)/y).integral()

        def dx(p):
            return -J*p.derivative()

        def source(i):
            B,F,d,D,f = [Series([int(i==j)]) for j in range(5)]
            for _ in range(4):
                B = B[0]+(y*F).integral()
                F = F[0]+((4*n*G*d+2*n*n*D-3*F)/y).integral()
                d = d[0]+((f/(J*J)-2*d)/y).integral()
                D = D[0]+(2*y*n*n*D+4*y*n*G*d).integral()
            L = (B*w.derivative()+2*B.derivative()*w
                 +2*y*(3*n*n*G*d+n**3*D)-3*B.derivative()*n-3*y*S*d)
            k = J*J*L
            return k[0],dx(k)[0],dx(dx(k))[0],F[1],L[1]

        args = [y[0],J[0],dx(J)[0],dx(dx(J))[0],*[n[i]*factorial(i) for i in range(5)],G[0],S[0],S[1]]
        _,local,eng,one,two,rf = optics.coefficients(*map(arb,args))
        R = source(1)[4]
        M = -J*(6*n*n*G-3*S)
        self.assertTrue(eng.contains(dx(M)[0]/2-source(4)[2]))
        pairs = [(local,source(4)[1]),(rf,J[0]**4*R)]
        for i in range(4):
            _,kx,kxx,fy,_ = source(i)
            pairs.extend([(one[i],kx),(two[i],kxx-J[0]**4*R*fy)])
        for got, val in pairs:
            self.assertFalse(got < arb(abs(val)))
            self.assertLess(got,arb(abs(val))+arb('1e-32'))

    def test_flat_background(self):
        mesh = optics.Mesh(arb('0.168'),13,[arb(1)]*13)
        q = [[arb(0)]*5]*13
        got = optics.norm(mesh,mesh.nu,q,q)
        self.assertTrue(all(x==0 for x in got[:4]))
        self.assertGreater(got[5],arb('0.999'))

    def test_reversed_orientation(self):
        mesh = optics.Mesh(arb('0.168'),4,[arb(0)]*4)
        with self.assertRaisesRegex(ValueError,'orientation'):
            optics.ray(mesh,mesh.rows[-1],[arb(-3)]*5,[arb(1)]*5,arb(1))

    def test_negative_profile_controls(self):
        row = [0]+[1]*4+[build.UNITS]*2
        build.check([row],1)
        with self.assertRaisesRegex(ValueError,'slab'):
            build.check([row,row],2)
        for i in range(1,len(row)):
            bad = row.copy()
            bad[i] = 1000*build.UNITS if i<=4 else 0
            with self.assertRaisesRegex(ValueError,'bound'):
                build.check([bad],1)

    def test_signed_partial_means(self):
        for exp in (arb(1),arb(5)/2,arb(3),arb(4)):
            left, right = arb(1)/9,arb(3)/8
            before, incoming = arb(-2,1),arb(5,2)
            end, hull = optics.mean((left/right)**exp,before,incoming)
            for j in range(11):
                z = left+(right-left)*j/10
                r = (left/z)**exp
                for a in (-1,-3):
                    for b in (3,7):
                        exact = r*a+(1-r)*b
                        self.assertTrue(hull.contains(exact))
                        if j == 10:
                            self.assertTrue(end.contains(exact))

    def test_weighted_input_normalization(self):
        # On a flat chart with n=0 the exact norm of sqrt(t) d is 1/sqrt(3).
        mesh = optics.Mesh(arb('0.168'),17,[arb(1)]*17)
        q = [[arb(0)]*5]*17
        chart,g,weights = optics.background(mesh,q,q)
        full,high = optics.inputs(mesh,chart,g,weights)
        for row in full:
            self.assertFalse(row[3] < 1/arb(3).sqrt())
            self.assertLess(row[3],arb('0.577351'))
            self.assertTrue(all(row[i]==0 for i in (0,1,2,4)))
        for i,(p,q,w) in enumerate(weights):
            self.assertFalse(p < mesh.rows[i].b)
            self.assertFalse(q < 1-mesh.rows[i].a)
            self.assertEqual(w,max(p,q))

    def test_outward_rounding(self):
        val = arb(1)/7
        self.assertGreater(arb(build.units(val))/build.UNITS,val)
        self.assertLess(arb(build.units(val,True))/build.UNITS,val)
        with self.assertRaisesRegex(ValueError,'nonfinite'):
            build.units(arb('nan'))

    def test_reference_hash(self):
        with self.assertRaisesRegex(ValueError,'hash'):
            radial.fields('0'*64)


if __name__ == '__main__':
    unittest.main()
