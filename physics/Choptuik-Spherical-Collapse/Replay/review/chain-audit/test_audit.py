"""Negative controls for the inter-stage checks. All mutations are in memory."""
import json
from pathlib import Path
import sys
from unittest import TestCase,main
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import joins as j
from replay import aux, insert_payload,unique
import leaves


class AuditControls(TestCase):
    def spectral(self,*args):
        j.spectral(*args)

    def arguments(self):
        return [j.get(x) for x in (j.A,j.T,j.S,j.R)]+[
            j.get(j.T,'phase'),j.get(j.R,'axis'),j.get(j.E,'boundary/edge')]

    def test_wrong_trial(self):
        a=self.arguments()
        a[1]['m']='100.153'
        with self.assertRaisesRegex(ValueError,'trial budget'):self.spectral(*a)

    def test_joint_budget(self):
        a=self.arguments()
        a[1]['rt_radius']='2^-278'
        with self.assertRaisesRegex(ValueError,'trial budget'):self.spectral(*a)

    def test_mode(self):
        a=self.arguments()
        a[-1]['mode']='0'*64
        with self.assertRaisesRegex(ValueError,'trial identity'):self.spectral(*a)

    def test_misaligned_phase(self):
        a=self.arguments()
        a[4]['phi'][1]='5'
        with self.assertRaisesRegex(ValueError,'turn'):self.spectral(*a)

    def test_loose_bound(self):
        a=self.arguments()
        a[1]['total_up']='6.206e-16'
        with self.assertRaisesRegex(ValueError,'trial budget'):self.spectral(*a)

    def test_gamma(self):
        a=self.arguments()
        a[2]['dominant']['gamma'][0]='.37396'
        with self.assertRaisesRegex(ValueError,'spectral gamma'):self.spectral(*a)

    def test_understated_launch(self):
        budget=j.get(j.E,'flow/launches')
        budget['negative'][0]='1e-45'
        with self.assertRaisesRegex(ValueError,'restart'):
            j.window(j.get(j.S),j.get(j.R),j.get(j.E,'window/certificate'),
                j.get(j.E,'flow/receipt'),j.get(j.E,'reset/transfer'),budget)

    def test_duplicate_tile(self):
        rows=leaves.read('flow/paths')
        rows[1]=rows[0]
        real=leaves.read
        with patch.object(leaves,'read',side_effect=lambda x:rows if x=='flow/paths' else real(x)):
            with self.assertRaisesRegex(ValueError,'uniqueness'):leaves.paths([])

    def test_leaf_gap(self):
        atlas=leaves.read('trapping/atlas')['groups']
        groups=leaves.read('trapping/leaves')
        groups[0]=groups[0][1:]
        with patch.object(leaves,'read',return_value=groups):
            with self.assertRaises(ValueError):leaves.crossings(atlas)

    def test_hash_or_alias(self):
        records={'k':'0'*64}
        with self.assertRaises(ValueError):insert_payload({},'k','1'*64,records)
        with self.assertRaises(ValueError):insert_payload(records.copy(),'k','0'*64,records)
        with self.assertRaises(ValueError):json.loads('{"x":2,"x":2}',object_pairs_hook=unique)

    def test_missing_pass_and_bad_max(self):
        line='128 zero 1 [] '+json.dumps([1]*14)
        with self.assertRaisesRegex(ValueError,'first'):aux(line)
        with self.assertRaisesRegex(ValueError,'maxima'):
            aux(line+'\n128 first 1 [] '+json.dumps([1]*8+[7]+[1]*5))


if __name__=='__main__':main()
