"""Synthetic algebra, input validation and fault injection for build.py."""
from importlib.util import module_from_spec, spec_from_file_location
import gzip
import json
from pathlib import Path
import unittest
from unittest.mock import patch


spec=spec_from_file_location('trial_packet_local',Path(__file__).with_name('build.py'))
p=module_from_spec(spec)
spec.loader.exec_module(p)


def samples():
    inputs={}
    for slab in [0,128]:
        for q in range(-2,3):
            ls=[[q**4+5*q+2],[-1,2*q],[],[6*q]] + [[] for i in range(20)]
            ms=[[5-q*q],[],[q,-7*q**3]] + [[] for i in range(21)]
            inputs[slab,q]=ls,ms
    start,end=p.faces(inputs)
    n=[4,2,-5]
    data=dict(W=p.wave(n),start=start,end=end,denominator=p.DEN)
    return data,inputs,n


class PacketTests(unittest.TestCase):
    def test_signed_chebyshev(self):
        self.assertEqual(p.powers([0,1]),[-1,2])
        self.assertEqual(p.powers([0,0,1]),[1,-8,8])
        self.assertEqual(p.powers([0,0,0,1]),[-1,18,-48,32])
        self.assertEqual(p.wave([2]),[192])
        self.assertEqual(p.wave([0,0,-1]),[-96,-192,-192])

    def test_power_moments(self):
        for degree in range(5):
            raw=[q**degree for q in range(-2,3)]
            dx=3*(1<<27)*(degree==1)
            self.assertEqual(p.newton(raw),(3*(degree==0),dx))
            self.assertEqual(p.tangent([[[r]] for r in raw]),[[dx]])

    def test_left_face_and_padding(self):
        data,inputs,n=samples()
        p.audit_faces(data,inputs,n)
        self.assertEqual(data['start']['L'],[9,0])
        self.assertEqual(data['start']['V'],[-3<<27,-6<<27])
        self.assertEqual(data['start']['U'],[3<<27,0])
        self.assertEqual(data['end']['U'][2],[3<<27,0])
        self.assertEqual(p.combine([[1],[-1,3,2],[]],[-5,6,7]),[-11,18,12])

    def test_derivative_sign(self):
        data,_,_=samples()
        data['start']['V']=[3,-3,0,1]
        # -3T_1+T_3 gives -6 T_0+6 T_0+12 T_2 after physical differentiation.
        charges=p.launch_bounds(data)
        self.assertEqual(charges['V'],7)
        self.assertEqual(charges['Vy'],12)

    def test_fault_injection(self):
        data,inputs,n=samples()
        for row in [data['W'],*data['start'].values(),data['end']['U'][2],data['end']['V'][1]]:
            row[-1]+=1
            with self.assertRaises(ValueError):
                p.audit_faces(data,inputs,n)
            row[-1]-=1
        data['denominator']*=2
        with self.assertRaises(ValueError):
            p.audit_faces(data,inputs,n)

    def test_malformed_fields(self):
        good=[[[1]]*24 for _ in range(7)]
        self.assertEqual(p.decode(json.dumps(good)),good[:2])
        for bad in (good[:6],[[]]*7,[[[1]*274]*24]*7,[[[True]]*24]*7,
                    [[[1.0]]*24]*7,[[['11']]*24]*7):
            with self.assertRaises(ValueError):
                p.decode(json.dumps(bad))

    def test_digest_mismatch(self):
        fake=gzip.compress(json.dumps([[[0]]*24 for _ in range(7)]).encode())
        with patch.object(Path,'read_bytes',return_value=fake):
            with self.assertRaisesRegex(ValueError,'packet digest'):
                p.load(Path('unused'))


if __name__=='__main__':
    unittest.main()
