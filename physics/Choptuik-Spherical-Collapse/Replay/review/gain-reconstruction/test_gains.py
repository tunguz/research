"""Independent small-system controls and arithmetic failure cases."""
from fractions import Fraction as F
from unittest import TestCase
from pathlib import Path
from flint import arb, arb_mat, acb, acb_mat, ctx

import basis as b
import reduce_blocks as r
import polynomials as p
import circle as c


def model():
    data=[]
    for j in range(8):
        T=arb_mat([[3,j-2],[2,1-j]])/12
        G=arb_mat([[1,1-j],[4,3]])/8
        K=arb_mat([[2,1],[j-1,3]])/4
        O=[G.transpose()*G,K.transpose()*K,b.eye(2)]
        C=[G*G.transpose(),K*K.transpose()]
        data.append((T,O,C))
    return data


def between(data,i,j):
    T=b.eye(2)
    for k in range(i,j):
        T=data[k][0]*T
    return T


def cheb(row,x):
    u,v=arb(1),x
    t=row[0]
    for a in row[1:]:
        t+=a*v
        u,v=v,2*x*v-u
    return t


class FiniteSystem(TestCase):
    def setUp(self):
        self.old=ctx.prec
        ctx.prec=208

    def tearDown(self):
        ctx.prec=self.old

    def test_prefix_covariance(self):
        data=model()
        (Fend,C),steps=r.scan(data,2)
        self.assertTrue(Fend.overlaps(between(data,0,8)))
        for i,(A,U),S in steps:
            self.assertTrue(A.overlaps(between(data,0,i)))
            self.assertTrue(S.overlaps(between(data,i,8)))
            for k in (0,1):
                expected=arb_mat(2,2)
                for j in range(i):
                    P=between(data,j+1,i)
                    expected+=P*data[j][2][k]*P.transpose()
                self.assertTrue(U[k].overlaps(expected))

    def test_direct_nonsymmetric_blocks(self):
        data=model()
        Fend,C,O,H,X=r.reduction(data,True,2)
        k=arb(9)/8
        coeff,adj,_=p.certify(Fend*k)
        T=[J*k for J in adj]
        flat=arb_mat([M.entries() for M in T]).transpose()
        D=p.correlation(coeff,coeff,2)
        for a,v,m in [(3,4,5),(-5,12,13),(1,0,1)]:
            u=acb(arb(a)/m,arb(v)/m)
            Z=acb_mat(b.eye(2))*u+acb_mat(Fend*k)
            V=Z.inv()*k
            square=abs(Z.det())**2
            self.assertTrue(cheb(D,u.real).overlaps(square))
            for j in range(6):
                i0,i1=divmod(j,2)
                row=p.polynomial_pair(coeff,T,D,H[j],X[j],O[i0],C[i1],flat)
                s=acb(0)
                for i in range(8):
                    for h in range(8):
                        A=between(data,0,i)
                        B=between(data,h+1,8)
                        R=between(data,h+1,i) if i>h else arb_mat(2,2)
                        W=acb_mat(R)-acb_mat(A)*V*acb_mat(B)
                        s+=(acb_mat(data[i][1][i0])*W*acb_mat(data[h][2][i1])*
                            W.conjugate().transpose()).trace()
                self.assertTrue(s.imag.contains(0))
                self.assertTrue(cheb(row,u.real).overlaps(square*s.real))

    def test_nonzero_error(self):
        M=arb_mat([[arb(1,arb((1,-40))),1],[0,2]])/8
        coeff,adj,_=p.certify(M)
        for sign in (-1,1):
            a=(1+sign*arb((1,-40)))/8
            self.assertTrue(coeff[1].contains(a+arb(1)/4))
            self.assertTrue(coeff[0].contains(a/4))
            self.assertTrue(adj[0][1,1].contains(a))

    def test_singular_rejected(self):
        with self.assertRaisesRegex(ValueError,'central determinant'):
            p.certify(b.eye(2))

    def test_psd_near_double(self):
        t=arb((1,-82))
        L=arb_mat([[1,t],[t,1]])
        _,z=r.psd_norm(L)
        self.assertEqual(z,2**112+2**30+1)

    def test_psd_asymmetric(self):
        with self.assertRaises(ValueError):
            r.psd_norm(arb_mat([[2,3],[2,1]]))

    def test_dyadics(self):
        for j in range(-89,90):
            for y in range(2,9):
                v=b.ball(b.interval(arb(j)/y))
                self.assertTrue((v*y).contains(j))
        with self.assertRaises(ValueError):
            b.ball([1,-1])

    def test_bad_packet(self):
        with self.assertRaises(ValueError):
            list(r.decode(bytes(r.ROW-1)))
        with self.assertRaises(ValueError):
            r.scan(model()[:-1])


class RealCircle(TestCase):
    def test_quotients(self):
        for i in range(17):
            s=F(i,16)
            x=1-2*s
            a,y=F(1),x
            for j in range(1,82):
                self.assertEqual(sum(v*s**k for k,v in enumerate(c.quotient(j)))*2*s,1-y)
                a,y=y,2*x*y-a

    def test_closed_endpoints(self):
        # 1 - T_2 vanishes also at x=-1. No strict lower bound.
        with self.assertRaises(ValueError):
            c.certify_difference([[0,0],[0,0],[1,1]],0)

    def test_subdivision(self):
        # Ordinates [4,-1,4] define a polynomial with minimum 3/2.
        self.assertEqual(c.lower([4,-1,4],1),(F(3,2),2))

    def test_adverse_tail(self):
        q=[[0,0],[1,2]]+[[0,0]]*79+[[-1,0]]
        with self.assertRaises(ValueError):
            c.certify_difference(q,0)

    def test_channel_sign(self):
        folder=Path(__file__).resolve().parent
        d=b.read(folder/'polys.json')
        red=b.read(folder/'reduction.json')
        d['Y'][0]=[c.negate(x) for x in d['Y'][0]]
        with self.assertRaisesRegex(ValueError,'positive endpoint'):
            c.solve(d,red)

    def test_wrong_reduction(self):
        folder=Path(__file__).resolve().parent
        d=b.read(folder/'polys.json')
        red=b.read(folder/'reduction.json')
        d['inner']='0'*64
        with self.assertRaisesRegex(ValueError,'reduction link'):
            c.solve(d,red)
