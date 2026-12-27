"""Rational controls for the fixed-point sweep and scalar gates."""
from fractions import Fraction as F
from hashlib import sha256
import importlib.util
import json
from math import factorial
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('terminal_transfer',HERE/'build.py')
mod=importlib.util.module_from_spec(spec)
sys.path.insert(0,str(HERE))
spec.loader.exec_module(mod)
sys.path.pop(0)
S=mod.S

DRIVER=r"""
void out(B x) {std::cout<<x.l<<" "<<x.h<<" ";}
int main() {
    std::string tag;
    Prefix h[3];
    while(std::cin>>tag) {
        if(tag=="point"){
            Source f;
            auto r=f.step(0,B(1)/2,{1,1},2,1,B(1)/2,B(1)/2,-2,-1);
            out(r.L.v);out(r.M.v);out(r.L.d);out(r.M.d);out(r.Ly);out(r.My);
        }else if(tag=="box"){
            I a,b,c,d;std::cin>>a>>b>>c>>d;
            B x(a,b),y(c,d);
            out(x*y);out(x/y);out(-2*x);out(exponential(x));
        }else if(tag=="prefix"){
            I i,a,b;std::cin>>i>>a>>b;
            for(int j=0;j<3;j++)out(h[j].next(B(a,b),i,j));
        }else if(tag=="series"){
            B v[7];for(auto&x:v){I a;std::cin>>a;x=B(a,a);}
            Series a={v[0],v[1],v[2]},b={v[3],v[4],v[5]};
            for(auto c:{times(a,b,v[6]),divide(a,b,v[6])}){
                out(c.a);out(c.b);out(c.c);
            }
        }else if(tag=="weights"){
            Grid q; q.weight.fill(444);
            q.weight[7]=247;
            I u,v;std::cin>>u>>v;
            I w=q.weight_floor(B(u,v));
            out(B(w,w));
        }
        std::cout<<'\n';
    }
}
"""


class TestKernel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp=tempfile.TemporaryDirectory()
        work=Path(cls.tmp.name)
        source=(HERE/'bracket.cpp').read_text().split('int main()')[0]
        (work/'test.cpp').write_text(source+DRIVER)
        cls.exe=work/'test'
        subprocess.run(['c++','-std=c++20','-O2','-fsanitize=undefined',
                        '-fno-sanitize-recover=undefined',str(work/'test.cpp'),
                        '-o',str(cls.exe)],check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_checks(self, requests):
        text='\n'.join(' '.join(map(str,r)) for r in requests)+'\n'
        raw=subprocess.check_output([str(self.exe)],text=True,input=text)
        results=[]
        for line in raw.splitlines():
            it=iter(int(k) for k in line.split())
            results.append(list(zip(it,it,strict=True)))
        self.assertEqual(len(results),len(requests))
        return results

    def encloses(self,box,*values):
        self.assertLessEqual(box[0],S*min(values))
        self.assertLessEqual(S*max(values),box[1])

    def test_signed(self):
        gen=random.Random(1992)
        values=[('box',*sorted(gen.randint(-3*S,3*S) for _ in range(2)),
                       *sorted(gen.randint(S//8,5*S) for _ in range(2))) for _ in range(200)]
        for row,output in zip(values,self.run_checks(values),strict=True):
            a,b,c,d=[F(x,S) for x in row[1:]]
            self.encloses(output[0],*(x*y for x in (a,b) for y in (c,d)))
            self.encloses(output[1],*(x/y for x in (a,b) for y in (c,d)))
            self.encloses(output[2],-2*b,-2*a)
            for x in (a,b):
                s=sum(x**i/factorial(i) for i in range(46))
                tail=F(27*3**46,factorial(46))
                self.encloses(output[3],s-tail,s+tail)

    def test_primitive(self):
        n=128
        values=[('prefix',i,S*i*i//n**2,S*(i+1)**2//n**2) for i in range(n)]
        for i,out in enumerate(self.run_checks(values)):
            for j,v in enumerate(out):
                self.encloses(v,F(i*i,(j+3)*n*n),F((i+1)**2,(j+3)*n*n))

    def test_intermediate_formula(self):
        # At y=1/2 in this first-cell operation, K=1, N=1 and g=exp(1/4).
        # In particular F_y=g, not g^2. Vary L with c held fixed.
        out=self.run_checks([('point',)])[0]
        g=sum(F(1,4**i*factorial(i)) for i in range(32))
        refs=[F(1,2)-g/6,F(-7,4),5*g/12,0,-2-g/2,F(-3,2)+g/2]
        for v,x in zip(out,refs,strict=True):
            self.encloses(v,x)

    def test_series(self):
        gen=random.Random(783)
        cases=[]
        for sign in (-1,1):
            for _ in range(64):
                terms=[gen.randint(-S,S) for _ in range(6)]
                terms[3]+=3*S
                terms.append(sign*gen.randint(1,S//4))
                cases.append(('series',*terms))
        for row,output in zip(cases,self.run_checks(cases),strict=True):
            a,b,c,d,e,f,t=[F(x,S) for x in row[1:]]
            p,q=a+t*b+t*t*c,d+t*e+t*t*f
            refs=[]
            for zero,one,total in [(a*d,a*e+b*d,p*q),(a/d,(b*d-a*e)/d**2,p/q)]:
                refs.extend([zero,one,(total-zero-t*one)/t**2])
            for v,x in zip(output,refs,strict=True):
                self.encloses(v,x)

    def test_polygon(self):
        data=[('weights',0,S),('weights',6*S//128,8*S//128),('weights',S,S)]
        for out,k in zip(self.run_checks(data),[247,247,444],strict=True):
            self.assertEqual(out[0][0],S*k//10000)


class TestAssembly(unittest.TestCase):
    def test_pin_and_thresholds(self):
        cert=json.loads((HERE/'certificate.json').read_bytes())
        for p,h in cert['source_sha256'].items():
            self.assertEqual(sha256((HERE/p).read_bytes()).hexdigest(),h)
        raw=dict(cert['raw'])
        raw['lambda']=raw.pop('lambda_abs')
        self.assertEqual(cert['scalar'],mod.certify(raw,cert['cells'])['scalar'])
        for key,val in [('L_min',0),('E_min',0),('speed_min',S*3),('nominal',S*53),
                        ('lambda',S),('M_mixed',100*S)]:
            with self.assertRaises(ValueError):
                mod.certify(dict(raw,**{key:val}),cert['cells'])

    def test_basis(self):
        self.assertEqual(mod.wave([1,0,0]),[2,0,0])
        self.assertEqual(mod.wave([0,0,1]),[2,4,4])
        self.assertEqual(mod.derivative([1,2,-3,4]),[28,-24,48])
        with self.assertRaises(ValueError):
            mod.load('weight',HERE/'bounds.py')

    def test_lattice_horner(self):
        rows=[[1,2],[-4,2],[7,-3]]
        c=F(-5,11);width=F(1,1000)
        row,d,e=mod.time_center(rows,9,c,width)
        for t in (c-width,c,c+width):
            err=sum(abs(sum(p[i]*t**k for k,p in enumerate(rows))/9-F(row[i],d))
                    for i in range(2))
            self.assertLessEqual(err,e)


if __name__=='__main__':
    unittest.main()
