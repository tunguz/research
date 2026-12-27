"""Direct controls for the physical mesh, edge functions and rejection gates."""
import json
from pathlib import Path
from math import factorial
from random import Random
import subprocess
import tempfile
import unittest

from coefficients import radial, F, HERE, rt
from fixed import Box, PI, SQ2, A, trig
import edges
from verify import digest, OPTIONS, check_mesh


def cheby(a,x):
    u,v=F(1),x
    du,dv=F(0),F(1)
    value=slope=F(0)
    for t in a:
        value+=t*u
        slope+=t*du
        du,dv=dv,2*v+2*x*dv-du
        u,v=v,2*x*v-u
    return value,slope


def exp_bounds(x):
    if x<0:
        a,b=exp_bounds(-x)
        return 1/b,1/a
    term=total=F(1)
    for k in range(1,91):
        term*=x/k
        total+=term
    return total,total+term


class TestMesh(unittest.TestCase):
    def test_chebyshev_operator(self):
        rng=Random(27)
        for n in range(1,25):
            a=[rng.randint(-20,20) for j in range(n)]
            for x in (F(-1),F(-3,7),F(0),F(1)):
                self.assertEqual(cheby(radial(a),x)[0],2*(x-1)*cheby(a,x)[1])

    def test_integer_kernel(self):
        source=(HERE/'mesh.cpp').read_text().split('int main(')[0]+'''
int main(){
    I a,b,c,d;
    while(std::cin>>a>>b>>c>>d){
        B u(a,b),v(c,d);
        B w=u*v,z=u/v,e=expo(u),r=u.times(-2);
        for(auto x:{w,z,e,r})std::cout<<x.a<<" "<<x.b<<" ";
        std::cout<<"\\n";
    }
}
'''
        d=1<<34
        rng=Random(62)
        cases=[]
        for _ in range(96):
            a,b=sorted(rng.randrange(-2*d,2*d) for _ in range(2))
            c,h=sorted(rng.randrange(d//20,3*d) for _ in range(2))
            cases.append((a,b,c,h))
        with tempfile.TemporaryDirectory() as folder:
            p=Path(folder)
            (p/'probe.cpp').write_text(source)
            cmd=['clang++',*OPTIONS,'-I',str(HERE),str(p/'probe.cpp'),'-o',str(p/'probe')]
            subprocess.run(cmd,check=True)
            run=subprocess.run([str(p/'probe')],check=True,text=True,capture_output=True,
                   input=''.join(' '.join(map(str,entry))+'\n' for entry in cases))
        for row,(a,b,c,h) in zip(run.stdout.splitlines(),cases,strict=True):
            out=list(map(int,row.split()))
            products=[F(x*y,d) for x in (a,b) for y in (c,h)]
            ratios=[F(d*x,y) for x in (a,b) for y in (c,h)]
            for i,ref in [(0,products),(2,ratios)]:
                self.assertEqual(out[i],min(ref).__floor__())
                self.assertEqual(out[i+1],max(ref).__ceil__())
            self.assertLessEqual(out[4],exp_bounds(F(a,d))[0]*d)
            self.assertGreaterEqual(out[5],exp_bounds(F(b,d))[1]*d)
            self.assertEqual(out[6:],[-2*b,-2*a])

    def test_fixed_and_trig(self):
        refs=[Box(1),SQ2/2,Box(0),-SQ2/2,Box(-1),-SQ2/2,Box(0),SQ2/2]
        for sign in (-1,1):
            c,s,r=trig(sign*PI/4,449)
            for j in range(450):
                self.assertLessEqual((refs[(sign*j)%8]-Box(c[j],c[j])).mag(),r)
                self.assertLessEqual((refs[(2-sign*j)%8]-Box(s[j],s[j])).mag(),r)
        for z in (F(1),F(-2),F(19,7),F(10),F(-10)):
            p,q=exp_bounds(z)
            e=Box(z).exp()
            self.assertLessEqual(F(e.l,A),p)
            self.assertLessEqual(q,F(e.u,A))
        with self.assertRaises(ArithmeticError):
            Box(1)/Box(-1,3)
        with self.assertRaises(ArithmeticError):
            trig(Box(7),449)

    def test_seams(self):
        # Exact contact at k=.470. The second strip requires |q|>=.124.
        old=(edges.NODES,edges.CUT,getattr(edges,'T',None),getattr(edges,'target',None))
        try:
            edges.NODES,edges.CUT,edges.T=8,1,Box(1)
            edges.target={k:edges.Series([(F(0),F(0))],0) for k in edges.ROWS}
            def rows(q):
                face=[Box(t).pair() for t in ('0',q,'.470','1')]
                return [(Box(F(j,8)).pair(),face,[1]*4) for j in range(9)]
            cont={'tails':[1]*4}
            self.assertRaises(ArithmeticError,edges.summarize,rows('.1'),cont)
            good=edges.summarize(rows('.15'),cont)
            self.assertEqual([r[0] for r in good['contacts']],[8,8,0,0,0,0,0,0])
        finally:
            edges.NODES,edges.CUT,edges.T,edges.target=old

    def test_record(self):
        d=json.loads((HERE/'certificate.json').read_bytes())
        for path,sha in d['source_sha256'].items():
            self.assertEqual(digest(HERE/path),sha)
        m=d['mesh']
        check_mesh(m,2048,1024)
        self.assertEqual(d['inputs']['rt'],rt.PIN)
        self.assertRaises(ArithmeticError,check_mesh,dict(m,J_floor=0),2048,1024)
        self.assertRaises(ArithmeticError,check_mesh,dict(m,upper=[2*x for x in m['upper']]),2048,1024)
        self.assertRaises(ArithmeticError,check_mesh,m,1024,2048)
        self.assertTrue(max(v[1] for v in d['edge']['mismatch'])<A*F('2e-14'))


if __name__=='__main__':
    unittest.main()
