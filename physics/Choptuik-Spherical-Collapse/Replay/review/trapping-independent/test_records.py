"""Negative controls on accepted leaves and on a deliberately altered mixed equation."""
import copy
from fractions import Fraction as Q
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import derive as solver
import review_records as records
import test_range as oracle


class ReceiptControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ref,cls.rows=records.load('certificate')
        cls.groups=[{'patches':2}]*47

    def setUp(self):
        self.row=copy.deepcopy(self.rows[0])

    def test_missing_phase(self):
        solver.verify_cover(self.rows,self.groups)
        with self.assertRaises(ValueError):
            solver.verify_cover(self.rows[:2]+self.rows[3:],self.groups)

    def test_missing_cell(self):
        self.row['values'][1]-=1
        with self.assertRaises(ValueError):
            records.check_row(self.row)

    def test_lost_slack(self):
        for name in ('gap_s','gap_j','gap_v','gap_q','slack'):
            values=self.row['values'][:]
            values[solver.KEYS.index(name)]=float(0).hex()
            with self.assertRaises(ValueError):
                solver.accept(solver.parse(values),self.row['grid'])

    def test_sign_lost_at_prescribed_cut(self):
        _,rows=records.load('comparison')
        rows[0]['values'][solver.KEYS.index('j_high')]=float(0).hex()
        with self.assertRaises(ValueError):
            records.check_row(rows[0],True)

    def test_paired_scale(self):
        for i,value in [(2,'2'),(3,'1')]:
            row=copy.deepcopy(self.row)
            row['bounds'][i]=value
            with self.assertRaises(ValueError):
                records.check_row(row)

    def test_compiled_sign_mutation(self):
        # Exercise the actual compiled kernel on a box with Z=1, V=2,
        # S=1, J=0, q=0 at zero displacement. B_v must equal -15/2.
        # The wrong sign predicts +17/2 despite finite regular variables.
        with TemporaryDirectory() as temp:
            folder=Path(temp)
            for f in ('range.hpp','center.hpp','range_probe.cpp','annulus.hpp'):
                source=(solver.HERE/f).read_text()
                if f=='annulus.hpp':
                    self.assertEqual(source.count('-4*product(z,psi)'),1)
                    source=source.replace('-4*product(z,psi)','+4*product(z,psi)')
                (folder/f).write_text(source)
            program=folder/'wrong'
            subprocess.run(['clang++',*solver.FLAGS,str(folder/'range_probe.cpp'),
                            '-o',str(program)],check=True)
            point=[1.,0.,2.,0.]+[0.]*6+[1.,1.,0.]
            reply=subprocess.run([program],input=oracle.request('F',point),
                                 stdout=subprocess.PIPE,check=True).stdout
            lo,hi=oracle.rational(list(oracle.PAIR.iter_unpack(reply))[-1])
            self.assertTrue(lo<=Q(17,2)<=hi and lo>0)
            self.assertFalse(lo<=Q(-15,2)<=hi)


if __name__=='__main__':
    unittest.main()
