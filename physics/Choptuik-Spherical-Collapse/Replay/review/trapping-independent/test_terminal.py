"""Independent tests of the terminal polynomial map.

Run without arguments for synthetic controls. Add --clock tmp/stage4-clock
to check raw terminal nodes. Add --stage4 BUILD to check the signed streams.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, inf, nextafter
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import struct
import unittest

import terminal


def save_face_test_data(clock, parts, callback):
    # Deliberately ragged time powers and two shared phase charts.
    digests = []
    for k in range(8*parts+1):
        name = str(k) if parts==1 else (str(k//2) if k%2==0 else f"{k}_2")
        path = Path(clock)/"0"/name/"0000.gz"
        path.parent.mkdir(parents=True,exist_ok=True)
        body = gzip.compress(json.dumps(callback(k)+[[]]*5).encode(),mtime=0)
        digests.append(sha256(body).hexdigest())
        path.write_bytes(body)
    return dict(group=0, N=1, patches=parts, face_sha256=digests)


def point_value(node_column,t):
    # Direct evaluation of the Lagrange formula at a single rational argument.
    y = Q(0)
    for i, value in enumerate(node_column):
        term = Q(value,2**104)
        for k in range(9):
            if k != i:
                term *= (t-k)/(i-k)
        y += term
    return y


def check_position(test,data,j,d,u):
    packet = terminal.payload(data,j,d)
    parts = len(data)
    global_phase = (2*j+1+u)/(2*d)
    patch = parts*j//d
    arg = 8*(parts*global_phase-patch)
    for f in (0,1):
        for k in (0,1,17,97,159,192):
            exact = point_value(data[patch][f][k],arg)
            lower = upper = Q(0)
            for i in range(9):
                offset = 16*((f*9+i)*193+k)
                a,b = struct.unpack_from("<dd",packet,offset)
                lhs,rhs = Q(a)*u**i,Q(b)*u**i
                lower += min(lhs,rhs)
                upper += max(lhs,rhs)
            test.assertLessEqual(lower,exact)
            test.assertLessEqual(exact,upper)
    integral = point_value(data[patch][2],arg)/terminal.MOM_DEN
    test.assertLessEqual(terminal.density(data,j,d),integral*(1-Q(277,10**6)))


class Terminal(unittest.TestCase):
    def test_restricted_monomials(self):
        # Every coefficient is a nontrivial polynomial in the global node number.
        def coefficient(f,k):
            return (-1)**(f+k)*((2**83)+(f+1)*211+k)
        def face(node):
            return [[[-9,7],[coefficient(f,k)*node**(k%9) for k in range(193)],[9,-7]]
                    for f in (0,1)]
        with TemporaryDirectory() as clock:
            record = save_face_test_data(clock,2,face)
            data = terminal.prepare(clock,record)
            # Use a non-dyadic phase denominator, including a leaf on each patch.
            for j,d in ((1,10),(5,10)):
                packet = terminal.payload(data,j,d)
                self.assertEqual(len(packet),55584)
                # lambda -> global node number = (8/d)(2j+1+lambda).
                scale = Q(8,d)
                for index,(a,b) in enumerate(struct.iter_unpack("<dd",packet)):
                    f,k = divmod(index,9*193)
                    i,k = divmod(k,193)
                    q = k%9
                    expected = Q(0) if i>q else (Q(coefficient(f,k),2**104)*
                        comb(q,i)*scale**q*(2*j+1)**(q-i))
                    self.assertLessEqual(Q(a),expected)
                    self.assertLessEqual(expected,Q(b))
                    if a != b:
                        self.assertEqual(nextafter(a,inf),b)

    def test_linear_density_and_moments(self):
        # Endpoint L = 4 + t/32 + 55*T1 + 3*T2 - 15*T4, whose integral
        # is exactly 4+t/32. The test concerns moments only, not pointwise L.
        def face(t):
            return [[[4<<104,55<<104,3<<104,0,-15<<104],[t<<99]],[[0]]]
        with TemporaryDirectory() as clock:
            data = terminal.prepare(clock,save_face_test_data(clock,1,face))
            for j in range(13):
                self.assertEqual(terminal.density(data,j,13),
                                 (4+Q(8*j,32*13))*(1-Q(277,10**6)))

    def test_dyadic_conversion(self):
        for x in (Q(0),Q(-1,9),Q(132537,2**64),Q(1,2**1075),
                  1+Q(1,2**53),Q(10**70-1,10**53+1)):
            a,b = terminal.bracket(x.numerator,x.denominator)
            self.assertLessEqual(Q(a),x)
            self.assertLessEqual(x,Q(b))
            self.assertTrue(a==b or nextafter(a,inf)==b)

    def test_seam_rejection(self):
        with self.assertRaisesRegex(ValueError,"seam"):
            terminal.restriction(2,2,5)
        for pair in ((0,0),(-1,7),(4,4)):
            with self.assertRaises(ValueError):
                terminal.restriction(1,*pair)

    def test_tamper_rejection(self):
        with TemporaryDirectory() as clock:
            record = save_face_test_data(clock,2,lambda k: [[[1<<104]],[[k<<100]]])
            path = Path(clock)/"0"/"15_2"/"0000.gz"
            path.write_bytes(path.read_bytes()+b'\0')
            with self.assertRaises(ValueError):
                terminal.prepare(clock,record)

    def test_nonpositive_density(self):
        with TemporaryDirectory() as clock:
            record = save_face_test_data(clock,1,lambda k: [[[-1]],[[0]]])
            data = terminal.prepare(clock,record)
            with self.assertRaisesRegex(ValueError,"nonpositive"):
                terminal.density(data,0,1)


def raw_check(clock,stage):
    test = unittest.TestCase()
    records = terminal.groups(clock)
    summary = terminal.bind(clock,records,stage)
    tests = 0
    for r in records:
        data = terminal.prepare(clock,r)
        for patch in range(r["patches"]):
            j = 23*patch+(13*r["group"]+7)%23
            d = 23*r["patches"]
            for u in (Q(-1),Q(0),Q(1),Q(-7,13)):
                check_position(test,data,j,d,u)
                tests += 1
    print(summary)
    print(f"{tests} rational phase samples checked on all 66 patches.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clock",type=Path)
    parser.add_argument("--stage4",type=Path)
    parser.add_argument("-v","--verbose",action="store_true")
    args = parser.parse_args()
    if args.stage4 and not args.clock:
        parser.error("--stage4 requires --clock")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Terminal)
    result = unittest.TextTestRunner(verbosity=2 if args.verbose else 1).run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    if args.clock:
        raw_check(args.clock,args.stage4)
