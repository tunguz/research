"""Fault controls for the comparison and receipt checks."""
from fractions import Fraction as F
from unittest import TestCase

from compare_blocks import majorant, intervals, BLOCK
from compare_samples import amount
from verify import source_check, read, block_check


class Controls(TestCase):
    def test_shift(self):
        # Three boxes require movement. The fourth is permissive.
        a=[(1,2,4,6),(0,1,-2,0),(0,1,-3,0),(2,3,2,7)]
        d,method=majorant(a,2)
        self.assertEqual(d,[4,-1,-1,4])
        self.assertEqual(method,'dominant')
        for v,(l,r,x,y) in zip(d,a,strict=True):
            self.assertTrue(x<=l+v<=r+v<=y)

    def test_reject_negative_direction(self):
        a=[(0,0,v,v) for v in [1,2,2,1]]
        with self.assertRaises(ValueError):
            majorant(a,2)

    def test_reject_asymmetry(self):
        a=[(0,0,v,v) for v in [3,-1,1,3]]
        with self.assertRaises(ValueError):
            majorant(a,2)

    def test_positive_minor(self):
        a=[(0,0,v,v) for v in [1,-2,-2,5]]
        self.assertEqual(majorant(a,2)[1],'positive')

    def test_signed_decode(self):
        old=(-5).to_bytes(18,'little',signed=True)+(1).to_bytes(8,'little')
        new=b''.join(v.to_bytes(26,'little',signed=True) for v in [-3,-2])
        self.assertEqual(next(intervals(new*BLOCK,old*BLOCK)),(-3,-2,-6<<64,-4<<64))
        with self.assertRaises(ValueError):
            next(intervals(new,old))

    def test_dyadic(self):
        self.assertEqual(amount(-1.5,2),-3)
        with self.assertRaises(ValueError):
            amount(2**-90,1<<88)

    def test_cut_error(self):
        t=read('time/certificate.json')
        t['bounds']['bands'][2]['B2']='0'
        with self.assertRaisesRegex(ValueError,'second derivative'):
            source_check(read('space/certificate.json'),t)

    def test_causal_cost(self):
        b=read('block_transfer.json')
        b['records'][128]['causal'][3]=-1
        with self.assertRaisesRegex(ValueError,'costs'):
            block_check(read('time/certificate.json'),read('gram/certificate.json'),b)
