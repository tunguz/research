"""Independent probes, exact moments, seam classification and rejection tests."""
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch
from tempfile import TemporaryDirectory
import json,unittest
import verify as v
import cross

A=v.A
B=cross.B


def chebyshev(limit,offset,slope):
    """Power coefficients at offset + slope*x."""
    x,y=[1],[offset,slope]
    yield x
    for _ in range(limit):
        yield y
        z=[0]*(len(y)+1)
        for j,t in enumerate(y):
            z[j]+=2*offset*t
            z[j+1]+=2*slope*t
        for j,t in enumerate(x):
            z[j]-=t
        x,y=y,z


class Arithmetic(unittest.TestCase):
    def test_complex_moments(self):
        phase=(-B//2,B//3)
        for L in (cross.S,37*cross.S//8,278*cross.S+215):
            lam=F(L,cross.S)
            row=list(cross.moments(40,L,phase))
            primitive=[]
            for j,((x,y),p) in enumerate(zip(row,chebyshev(39,1,-1),strict=True)):
                u,w=(1<<j)-F(phase[0],B),-F(phase[1],B)
                r=j*j+lam*lam
                primitive.append(((u*j+w*lam)/r,(w*j-u*lam)/r))
                for z,t in zip((x,y),zip(*primitive)):
                    self.assertLess(abs(sum(a*b for a,b in zip(p,t))*B-z),4**(j+2))

    def test_geometric_mean(self):
        log=2*sum(F(1,(2*j+1)*3**(2*j+1)) for j in range(132))
        moments=[log]
        for j,p in enumerate(chebyshev(75,0,1)):
            if j:
                moments.append(moments[-1]-F((-1)**(j-1),j))
            x=sum(a*b for a,b in zip(p,moments))
            result=v.mean_integral([(0,0)]*j+[(v.UNIT,0)])
            self.assertTrue(result.l<=A*x<=result.u)

    def test_spatial_derivatives(self):
        for j,p in enumerate(chebyshev(60,0,1)):
            table={4:{3:[(0,0)]*j+[(1,-2)]}}
            for i,scale in enumerate((1,1,2)):
                r=(p+[0,0])[i]*scale
                self.assertEqual(v.spatial(table,4,0,i)[3],(r,-2*r))
            for x in [-1,1]:
                self.assertEqual(v.spatial(table,4,x)[3],(x**j,-2*x**j))

    def test_trig_grid(self):
        table={0:(v.Box(-2),v.Box()),1:(v.Box(3),v.Box(-7)),
               18:(v.Box(F(1,9)),v.Box(-2)),449:(v.Box(-3),v.Box(-5))}
        for j in (0,1,11,33,71,93):
            center=F(j,15)
            t=v.Box(center)
            for p in [table,v.diff(table),v.antiderivative(table)]:
                q=v.Wave(p,0)
                for shift in (F(-1,10**5),F(0),F(1,10**5)):
                    x=v.rt.harmonics(v.rt.box((center+shift)/2))
                    oracle=v.Box()
                    for m,(a,b) in p.items():
                        oracle+=a*v.from_rt(x[m][0])-b*v.from_rt(x[m][1])
                    cell=q.enclosure(v.trig(t/2,449),v.ceil(F(A,10**5))+1)
                    self.assertTrue(cell.l<=oracle.l<=oracle.u<=cell.u)

    def test_modes_invalid(self):
        with self.assertRaises(ArithmeticError):
            v.mean_integral([(0,1),(0,0)])
        with self.assertRaises(ArithmeticError):
            v.spatial({},2,-1,1)


class RealData(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.nu0,cls.fields=v.rt.read()
        params,_=v.rt.phase(cls.nu0,cls.fields)
        cls.cone,cls.ax,cls.I=v.prepare(params,cls.fields)

    def test_all_modes(self):
        count,total=cross.compare(self.fields,self.nu0)
        self.assertEqual(count,225)
        self.assertLess(total,F('1.8e-62'))

    def test_true_phase(self):
        s,c,y,dy,J=v.evaluate(v.Box())
        self.assertTrue(s.lower()==y.lower()==0 and dy.l>A*F('18.7296'))
        j0,section=v.section(self.fields,self.cone,self.ax,self.I)
        self.assertTrue(v.overlap(J,j0))
        s2,c2,y2,dy2,J2=v.evaluate(2*v.PI)
        self.assertTrue(all(v.overlap(x,z) for x,z in
                        [(s2,v.T),(c2,c),(y2,-y),(dy2,-dy),(J2,J)]))

    def test_touching_and_cover(self):
        a=v.scalar('.08')
        dummy=(v.Box(1),v.Box(3),v.Box(-4),v.Box(2))
        for t,k in [(a,'after'),(v.T-a,'before')]:
            keys=v.classify(t,*dummy)
            self.assertIn('interior',keys)
            self.assertIn('slope',keys)
            self.assertIn(k,keys)
        d=v.scalar('.0001')
        for t in [d,v.T-d]:
            self.assertIn('tight',v.classify(t,*dummy))

    def test_perturbed_trial(self):
        with TemporaryDirectory() as tmp:
            path=Path(tmp)/'test.json'
            data=json.loads(v.MODE.read_bytes())
            data['n_chebyshev'][192]+=1<<160
            path.write_text(json.dumps(data))
            with patch.object(v,'MODE',path),self.assertRaises(ArithmeticError):
                v.section(self.fields,self.cone,self.ax,self.I)

    def test_gapped_partition(self):
        with patch.object(v,'solve',lambda p:[[p[0]+1,p[1]]]):
            with self.assertRaisesRegex(ArithmeticError,'window cover'):
                v.partition(128,1)


if __name__=='__main__':
    unittest.main()
