"""Small exact controls and deliberate corruptions of the joining conditions."""
from fractions import Fraction as Q
from unittest import TestCase, main

from check import HEADER, aggregate, columns, contraction, coordinates, corrected, upward
from gaps import MU, TABLES, parse
from high import bilinear, derivative, masses, tail, tile
from transport import ROOT2, U, estimates, k2, unit_line


class Controls(TestCase):
    @staticmethod
    def stream():
        yield HEADER
        for i,(f,m,n,part,h) in enumerate(coordinates('sharp')):
            yield [i,f,m,n,part,20,1<<20,h,h<<70,1,2,3]

    def test_complete_keys(self):
        rows = list(columns('sharp',self.stream()))
        self.assertEqual(len(rows),2925)
        self.assertEqual(rows[0],('low:0',1,Q(1),Q(6,1<<70)))
        self.assertEqual(len(list(coordinates('primary'))),34887)

    def test_bad_low_terms(self):
        for k,value in [(0,1),(1,2),(2,777),(3,78),(4,1),(5,45),(6,0),(6,1<<31),
                        (7,6),(8,1),(9,-1),(10,-1),(11,-1),(9,1<<70)]:
            rows = self.stream()
            next(rows)
            bad = next(rows)
            bad[k]=value
            with self.assertRaisesRegex(ValueError,'column|charges|dyadic'):
                next(columns('sharp',iter([HEADER,bad])))

    def test_low_length(self):
        complete=list(self.stream())
        with self.assertRaises(ValueError):
            list(columns('sharp',iter(complete[:-1])))
        with self.assertRaises(ValueError):
            list(columns('sharp',iter(complete+[complete[-1]])))

    def test_affine(self):
        low=[('i',1,Q(10),Q(1,3)),('j',2,Q(2),Q(1,2))]
        high=[('x',1,Q(1),Q(2,3)),('y',2,Q(1),Q(1,2))]
        s,c,V,eta=aggregate(low,high,(1,4))
        self.assertEqual((c,V,eta),([Q(15),Q(32)],Q(10),Q(2,3)))
        self.assertEqual(Q(s['one_pass']),60)
        self.assertEqual(Q(s['two_pass']),32)
        with self.assertRaises(ValueError):
            aggregate(low,[('x',1,Q(1),Q(1))],(1,4))

    def test_transport(self):
        j,info=estimates()
        self.assertEqual(j[2],1/MU)
        self.assertEqual(sum(r['finite_columns'] for r in info.values()),160)
        # At m=0, h=1, N=2 the row at n=0 cancels exactly.
        q=Q(4,5)
        self.assertEqual(unit_line(0,2,1,q),(1+2*q)/(3*MU))
        self.assertEqual(unit_line(0,1,1,q),(1+q)/(2*MU))
        self.assertGreater(ROOT2**2,2)
        self.assertTrue(k2(Q(1)) < k2(U))

    def test_polarization(self):
        bilinear()
        self.assertEqual(derivative([1,3,-5,7,-9,4,-8],2),(0,36,4,64))
        self.assertEqual(derivative([1,3,-5,7,-9,4,-8],8),(34,42))
        t=masses((TABLES/'RefA.dat').read_bytes())
        # The primary a-input division multipliers only hit two stride-1 rows.
        omitted=tail('a',t['a'],(20,60,6,25))[1]
        x=Q(66,20)*ROOT2*9*2*Q(4,5)**123/(1-Q(4,5)**2)
        self.assertGreater(omitted,x)
        self.assertEqual(tail('b',t['b'],(20,60,6,25))[1],0)

    def test_tile(self):
        # The first 61 radial indices are singletons in this parity class.
        rows={(58,798,n,n,4) for n in range(1,123,2)}
        rows.update({(58,798,123,2399,5),(0,56,175,2399,6)})
        record=dict(count=953841, boxes=len(rows), extremal=[0,56,175,2399],
                    inside=str(Q(6,1<<42)))
        tile('a',rows,record,58,174)
        for mutant in (rows-{(58,798,1,1,4)},
                       rows|{(58,58,1,1,4)}, rows|{(58,798,0,0,4)},
                       rows|{(0,56,1,1,4)}, rows|{(58,798,1,3,5)}):
            with self.assertRaises(ValueError):
                tile('a',mutant,record,58,174)
        for key,x in [('inside','0'),('extremal',[1,1,1,1]),('count',0)]:
            with self.assertRaises(ValueError):
                tile('a',rows,{**record,key:x},58,174)

    def test_raw_table_guards(self):
        data=(TABLES/'RefA.dat').read_bytes()
        for bad in (data.replace(b'off_m 0',b'off_m 1',1),
                    data.replace(b'(0,0)',b'(1,0)',1),
                    data.replace(b'(0,0)',b'(0,-1)',1),data+b'X\n'):
            with self.assertRaises(ValueError):
                list(parse(bad,32,70,41,101))

    def test_correction(self):
        j,_=estimates()
        z,b=Q(94,1<<32),Q(43,1<<40)
        c=contraction([Q(349)]*4,j,b,z)
        self.assertLessEqual(c['total_residual']['strict_power'],-285)
        with self.assertRaises(ValueError):
            contraction([Q(10**7)]*4,j,b,z)
        with self.assertRaises(ValueError):
            corrected(Q(20),1-Q(1,1<<40),Q(15),b,z)

    def test_round(self):
        self.assertEqual(upward(Q(2,7),6),'0.285715')
        self.assertEqual(upward(Q(1,4),2),'0.25')
        with self.assertRaises(ValueError):
            upward(Q(-1,3))


if __name__=='__main__':
    main()
