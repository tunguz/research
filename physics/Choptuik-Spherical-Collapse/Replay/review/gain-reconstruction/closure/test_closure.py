from fractions import Fraction as F
from decimal import Decimal, localcontext
from unittest import TestCase
from unittest.mock import patch

import certify as c
from enclose import decimal, turn, exp, log, sqrt_hi, S


def synthetic():
    t=sum(c.T_RANGE)/2
    n=F('.16831')
    l,h=turn()
    data=dict(T=[str(t)]*2,nu=[str(n)]*2,L=[str(l),str(h)],
              twisted=[['1','2']]*3,causal=[['2','1']]*3,
              observation=['.01']*3,endpoint=[['1','2','3'],['.01','.02','.03']])
    for key,d in [('q0',0),('q_inner',c.INNER),('q_forward',c.FORWARD)]:
        data[key]=[str(x) for x in exp(t+(d-2*n)*l)]
    return data


class ArithmeticTests(TestCase):
    def test_signed_decimals(self):
        self.assertEqual(decimal(-F(2,7),3),'-0.285')
        self.assertEqual(decimal(-F(2,7),3,False),'-0.286')
        self.assertEqual(decimal(F(4),2),'4.00')

    def test_radical_rounding(self):
        for v in (F(0),F(2),F(1,10**137),F(1,4),F(2011,13)):
            h=sqrt_hi(v)
            self.assertTrue(c.sqrt_lo(v)**2 <= v <= h*h)
            self.assertTrue(h==0 or (h-F(1,S))**2<v)
        with self.assertRaises(ValueError):
            sqrt_hi(-1)

    def test_pi_and_elementary(self):
        a,b=turn()
        L=F('6.28318530717958647692528676655900576839433879875021164194988918461563281257241799725606965068')
        self.assertTrue(a<L<b)
        with localcontext() as ctx:
            ctx.prec=120
            for v in ('-5.74','-0.221','0','0.5','1.134','7.32'):
                t=Decimal(v)
                lo,hi=exp(F(t))
                self.assertTrue(lo<=F(t.exp())<=hi)
            for v in ('1','1.75','2','64','100.1534655640521','255'):
                t=Decimal(v)
                lo,hi=log(F(t))
                self.assertTrue(lo<=F(t.ln())<=hi)

    def test_invalid_inputs(self):
        for k,x in [('L',['6.28','6.281']),('q_inner',['.89','.91']),
                    ('q_forward',['19','20']),('T',['0','1']),('observation',[1,2,3]),
                    ('nu',['1','0']),('twisted',[['1','2']]),('endpoint',[['1']]*2)]:
            with self.subTest(k=k),self.assertRaises(ValueError):
                c.read_gains(dict(synthetic(),**{k:x}))


class ClosureTests(TestCase):
    def test_energy_ratios(self):
        v=F('.16831')
        for bound in (F('.005'),F('.02'),F('.05')):
            Z=F('.08')
            for damping in (c.FORWARD,c.INNER):
                r=c.Response(damping,(v,v),Z,bound)
                for i in range(-80,int(1000*bound)+1):
                    n=F(i,1000)
                    a=damping+v/2-n
                    self.assertLessEqual(Z**2-n**2,2*r.t*a)
                    self.assertLessEqual(Z**2-n**2,(r.r*a)**2)

    def test_matrix_inverse(self):
        m=[[F(60),F(20)],[F(10),F(20)]]
        K,J=c.norm_bounds(m,[F(100),F(4)])
        self.assertEqual(K,c.ceil(sqrt_hi(F(8500))/3000))
        self.assertEqual(J,c.ceil(sqrt_hi(F(8040**2+2160**2))/3000))
        with self.assertRaises(ValueError):
            c.norm_bounds([[100,10],[20,10]],[2,1])

    def test_projection_transient(self):
        # Rank one M=x y^t with x=(2,1), y=(1,3).
        rate,cost=c.transient([[F(2),F(6)],[F(1),F(3)]])
        self.assertEqual(rate,5)
        self.assertEqual(cost,c.sqrt_hi(F(2)))
        with self.assertRaises(ValueError):
            c.transient([[F(1),F(2)],[F(3),F(1)]])

    def test_reject_noncontracting(self):
        g=c.read_gains(synthetic())
        g['twisted'][1]=[F(100000),F(1)]
        with self.assertRaisesRegex(ValueError,'contour'):
            c.close(g,c.OLD_Z,c.OLD_N,None,c.OLD_E)
        with self.assertRaisesRegex(ValueError,'damping'):
            c.Response(c.INNER,g['nu'],F(10),None)

    def test_reject_nonpositive_causal(self):
        data=synthetic()
        data['causal'][2]=['-3','8']
        with self.assertRaises(ValueError):
            c.read_gains(data)

    def test_end_to_end(self):
        g=c.read_gains(synthetic())
        for z in (None,F('.008')):
            r=c.close(g,c.OLD_Z,c.OLD_N,z,c.OLD_E)
            self.assertLess(r['contour']['feedback'],F(1))
            self.assertLess(r['forward']['feedback'],F(1))
            self.assertLess(r['growing']['gamma_lower'],r['growing']['gamma_upper'])
        with patch.object(c,'TRIAL',F(1)):
            with self.assertRaises(ValueError):
                c.close(g,c.OLD_Z,c.OLD_N,None,c.OLD_E)
