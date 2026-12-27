"""Fault controls and explicit double-sum checks for cyclic.py."""
from importlib.util import module_from_spec,spec_from_file_location
import json
from pathlib import Path
from unittest import TestCase, main
from flint import arb,arb_mat,acb_mat,ctx

HERE=Path(__file__).resolve().parent


def load(name):
    spec=spec_from_file_location('control_'+name,HERE/(name+'.py'))
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


cy=load('cyclic')
post=load('compare')


class Controls(TestCase):
    def setUp(self):
        self.old=ctx.prec
        ctx.prec=180
        self.I=cy.identity(2)
        self.blocks=[]
        for j in range(7):
            T=arb_mat([[3,j-2],[2-j,4]])/5
            O=[arb_mat([[2+j,1],[1,1]]),arb_mat([[1,-1],[-1,4]]),self.I]
            C=[arb_mat([[1,j],[j,j*j+1]]),arb_mat([[4,-1],[-1,1]])]
            self.blocks.append((T,O,C,[1]*6))

    def tearDown(self):
        ctx.prec=self.old

    def span(self,l,r):
        state=self.I
        for j in range(l,r):
            state=self.blocks[j][0]*state
        return state

    def test_splits(self):
        blocks=self.blocks
        _,tree=cy.compile_ranges(blocks,arb(1))
        for i in range(len(blocks)):
            (A,L),(B,R)=cy.split_at(tree,len(blocks),i,self.I)
            self.assertTrue(A.overlaps(self.span(0,i)))
            self.assertTrue(B.overlaps(self.span(i,len(blocks))))
            for lo,hi,exact in [(0,i,L),(i,len(blocks),R)]:
                for k in (0,1):
                    value=self.I*0
                    for j in range(lo,hi):
                        t=self.span(j+1,hi)
                        value+=t*blocks[j][2][k]*t.transpose()
                    self.assertTrue(exact[k].overlaps(value))

    def test_explicit_pairs(self):
        blocks=self.blocks
        I=self.I
        n=len(blocks)
        _,tree=cy.compile_ranges(blocks,arb(1))
        k=arb(9)/8
        for p in cy.TESTS:
            u=cy.scalar(p)
            V=(acb_mat(self.span(0,n))*k+acb_mat(I)*u).inv()*k
            for i in range(n):
                (A,L),(B,R)=cy.split_at(tree,n,i,I)
                O=blocks[i][1]
                cov=[l+cy.push(A*k,r) for l,r in zip(L,R,strict=True)]
                actual=cy.evaluate(A*B*k,I,cov,O,p)
                expected=[arb(0)]*6
                for j in range(n):
                    C=blocks[j][2]
                    D0=self.span(j+1,i) if j<i else I*0
                    D=acb_mat(D0)-acb_mat(A)*V*acb_mat(self.span(j+1,n))
                    for w in range(6):
                        t=(acb_mat(O[w//2])*D*acb_mat(C[w%2])*D.conjugate().transpose()).trace()
                        self.assertTrue(t.imag.contains(0))
                        expected[w]+=t.real
                for a,b in zip(actual,expected,strict=True):
                    self.assertTrue(a.overlaps(b))
                    self.assertLess(a.rad(),arb((1,-125)))

    def test_interval(self):
        for t in (-7,-1,0,1,7):
            u=arb(t)/11
            self.assertTrue(cy.unpack(cy.interval(u)).contains(u))

    def test_ledger(self):
        cert=json.loads((HERE/'certificate.json').read_bytes())
        ledger=json.loads((HERE/'rows.json').read_bytes())
        post.verify_local(cert,ledger)
        ledger[83][1][0][0]-=2**100
        with self.assertRaisesRegex(ValueError,'square sum'):
            post.verify_local(cert,ledger)

    def test_unit(self):
        with self.assertRaisesRegex(ValueError,'unit'):
            cy.scalar((3,5,5))

    def test_chebyshev(self):
        x,y=post.power_basis((3,4,5),3)
        self.assertEqual(x[2]*25,-7)
        self.assertEqual(y[2]*25,24)
        a,b=post.mapped([[0,0],[0,0],[-25,50]],x)
        self.assertEqual((a*2**128,b*2**128),(-14,7))

    def test_disjoint(self):
        with self.assertRaisesRegex(ValueError,'disjoint'):
            post.check_pair((0,1),(2,3))

    def test_signed_bytes(self):
        a=(1).to_bytes(26,'little',signed=True)
        b=(-2).to_bytes(26,'little',signed=True)
        with self.assertRaisesRegex(ValueError,'inverted'):
            cy.decode(a+b+bytes(cy.LENGTH-52))


if __name__=='__main__':
    main()
