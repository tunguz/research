"""Small independent oracles for the slab verifier. Run with python -B -S."""
import gzip
import hashlib
import json
import math
import random
import unittest
from fractions import Fraction as F
from pathlib import Path

import defects as d


class Jet:
    """Expansion in h=y-y0 (orders 0,1,2) and amplitude (orders 0,1)."""

    def __init__(self, terms):
        self.c = terms

    def __add__(self, other):
        keys = self.c.keys() | other.c.keys()
        return Jet({k: self.c.get(k,0)+other.c.get(k,0) for k in keys})

    def __sub__(self, other):
        return self + (-1)*other

    def __rmul__(self, s):
        return Jet({k: s*v for k,v in self.c.items()})

    def __mul__(self, other):
        c = {}
        for (i,j), x in self.c.items():
            for (k,l), y in other.c.items():
                if i+k<=1 and j+l<=2:
                    key = (i+k,j+l)
                    c[key] = c.get(key,0)+x*y
        return Jet(c)

    def diff(self):
        return Jet({(i,j-1): j*x for (i,j), x in self.c.items() if j})


one = Jet({(0,0): 1})


def raw_packets(i):
    nodes = []
    hashes = []
    for j in [-2,-1,0,1,2]:
        payload = gzip.open(d.RAW/str(j)/f"{i:03d}.gz","rb").read()
        hashes.append(hashlib.sha256(payload).hexdigest())
        nodes.append(json.loads(payload))
    return nodes, hashes


def cardinal_derivative(k):
    others = [j for j in range(-2,3) if j!=k]
    numerator = sum(math.prod(-j for j in others if j!=i) for i in others)
    return F(numerator*(1<<27), math.prod(k-j for j in others))


def jet_values(nodes, x, z, clock=False, count=7):
    # Independent Chebyshev recurrence in the expansion variable h.
    c, b, a = [1, z], [0, 2], [0, 0]
    for i in range(2,273):
        c.append(2*z*c[-1]-c[-2])
        b.append(4*c[i-1]+2*z*b[-1]-b[-2])
        a.append(4*b[i-1]+2*z*a[-1]-a[-2])
    weights = [cardinal_derivative(k) for k in range(-2,3)]
    out = []
    for j in range(count):
        coeffs = {}
        vals = []
        for node in nodes:
            row = [0]*273
            for i,r in enumerate(node[j]):
                if clock and i==0:
                    continue
                t = 500*i*x**(i-1) if clock else x**i
                if t:
                    for k,p in enumerate(r):
                        row[k] += p*t
            vals.append(row)
        for order,t in enumerate([c,b,a]):
            u = [sum(v*w for v,w in zip(r,t)) for r in vals]
            coeffs[0,order] = F(u[2],1<<164)
            coeffs[1,order] = sum(v*w for v,w in zip(u,weights))/(1<<164)
        out.append(Jet(coeffs))
    return out


def spot(nodes, x, z):
    # Expanded product rules for the two differentiated constraints.
    Y = Jet({(0,0): F(z+1,2), (0,1): 1})
    l,m,w,k,n,g,d0 = jet_values(nodes,x,z)
    lt,mt = jet_values(nodes,x,z,True,2)
    l0 = jet_values(nodes,x,-1,count=1)[0]
    c = Jet({(i,0):l0.c[i,0] for i in range(2)})
    f = 2*k*(k+Y*k.diff())
    return {
        "K":k+Y*k.diff()-l,
        "W":l*w-m,
        "N":f*n+Y*k*k*n.diff()-k*w,
        "G":g.diff()-2*Y*l*k*g*n*n,
        "D":f*d0+Y*k*k*d0.diff()-2*Y*k*k*l*g*n*n,
        "L":lt+(Y-one)*l.diff()+c*l*d0,
        "M":mt+(Y-one)*m.diff()+m+3*c*l*l*n*d0-2*Y*c*l*l*n*n*n*k*g,
        **({"axis":g-one} if z==-1 else {})
    }


class Verification(unittest.TestCase):
    def test_exact_signed_convolution(self):
        rng = random.Random(314159)
        for n,m in [(0,1),(1,1),(7,50),(150,50),(9,2)]:
            for power in [0,60,200,512]:
                a,b = [[rng.randint(-(1<<power),1<<power) for _ in range(k)] for k in (n,m)]
                target = [0]*max(n+m-1,0)
                for i,v in enumerate(a):
                    for j,w in enumerate(b):
                        target[i+j] += v*w
                while target and not target[-1]:
                    target.pop()
                self.assertEqual(d.convolution(a,b), target)

    def test_support_and_differentiation(self):
        # x^23 T_272(2y-1) squared has a discarded time power and radial mode.
        high = d.Series([[] for _ in range(23)]+[[0]*272+[d.UNIT//2]])
        q = high*high
        self.assertGreaterEqual(q.mass+q.err,d.UNIT)
        self.assertGreaterEqual(q.dy().mass+q.dy().err,544**2*d.UNIT)
        self.assertEqual(high.dy().mass,2*272**2*d.UNIT)
        self.assertEqual(high.dt().mass,500*23*d.UNIT)
        low = d.Series([[0, d.UNIT//2]])
        self.assertEqual((low*low).rows,[[d.UNIT//2,0,d.UNIT//4]])
        self.assertEqual((low*low).dy().rows,[[0,2*d.UNIT]])
        self.assertEqual(low.axis().rows,[[-d.UNIT]])

    def test_manifest_and_tightness(self):
        doc = json.loads(Path(__file__).with_name("defects.json").read_bytes())
        self.assertEqual(doc["scale"],10**70)
        rows = doc["slabs"]
        self.assertEqual([r["i"] for r in rows],list(range(129)))
        for i,row in enumerate(rows):
            self.assertEqual(row["previous_hashes"],rows[i-1]["hashes"] if i else None)
            for key in row["base"]:
                self.assertLess(row["base"][key],10**41)
                self.assertLess(row["tangent"][key],10**47)
        for i in (0,1,64,128):
            nodes,hashes = raw_packets(i)
            self.assertEqual(hashes,rows[i]["hashes"])
            if i:
                prev,prevhashes = raw_packets(i-1)
                self.assertEqual(prevhashes,rows[i]["previous_hashes"])
            for z in [-1,0,1]:
                a,b = jet_values(nodes,-1,z,count=2)
                c,e = jet_values(prev,1,z,count=2) if i else (one,b)
                for x in [-1,0,1]:
                    vals = spot(nodes,x,z)
                    if x==-1:
                        vals.update(jL=a-c, jM=b-e)
                    for name,v in vals.items():
                        for t,key in enumerate(["base","tangent"]):
                            for order in range(1 if name=="axis" else 2):
                                val = abs(v.c.get((t,order),0))
                                cap = rows[i][key][name+"y"*order]
                                self.assertLessEqual(val*doc["scale"],cap,
                                                     (i,x,z,name,key,order))
            nodes[2][1][0][0] += 1 << 164
            bad = spot(nodes,0,0)
            self.assertGreater(abs(bad["W"].c[0,0]), F(1,2))


if __name__=="__main__":
    unittest.main()
