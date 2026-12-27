"""Controls for launch, binary plans, clock, variable-speed strip and exterior interfaces."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from math import factorial,inf,nextafter
from pathlib import Path
import struct,subprocess
from tempfile import TemporaryDirectory
import unittest

import collect as c
from atlas import read,dump
import entry
from march import TURN,WEIGHT,summary


def unpack(file):
    b=file.read_bytes()
    return struct.unpack('<%dd'%(len(b)//8),b)


def pack(data):
    return struct.pack('<%dd'%len(data),*data)


def exp_bounds(x):
    z=sum((-x)**i/factorial(i) for i in range(40))
    return z,z+x**40/factorial(40)


class Controls(unittest.TestCase):
    def test_entry(self):
        # The proof itself uses only two tables. Independently compare its
        # uniform majorant with the 47 separate reset calculations.
        with TemporaryDirectory() as tmp:
            d=Path(tmp)
            (d/'templates').mkdir()
            for key in ['templates/certificate.json','moving.json']:
                dump(d/key,read(turn/key))
            a,b,k=map(F,entry.entrance(d)['upper_1e12'])
            for row in read(turn/'handoff.json')['positive']['groups']:
                x=F(row['x'][1])
                value=(a+b*x+k*x**2)/10**12
                self.assertTrue(F(row['need'])<value<F('.62')*entry.allowance(x))
            bad=read(d/'moving.json')
            bad['rows']['positive']['columns'][2]*=2
            dump(d/'moving.json',bad)
            with self.assertRaisesRegex(ValueError,'entrance coefficients'):
                entry.entrance(d)

    def test_rounded_plans(self):
        handoff=read(turn/'handoff.json')['positive']['groups']
        prices={(a,b,h):list(map(F,v)) for a,b,h,v in read(w/'prices.json')['charts']}
        steps=read(w/'ranges/steps.json')
        grid=4*steps['cells']
        weight=read(WEIGHT)
        def at(i):
            j,k=divmod(128*i,grid)
            return F(weight[j]*(grid-k)+weight[min(128,j+1)]*k,10000*grid)
        shape=[max(at(i),at(i+1)) for i in range(grid)]
        def outward(v,want):
            self.assertTrue(F(nextafter(v,-inf))<want<=F(v))
        cells=charges=0
        groups=read(w/'products/groups.json')
        self.assertEqual(len(groups),47)
        for a,row in zip(groups,handoff,strict=True):
            g=a['g']
            m=a['bins']
            self.assertEqual(a['x'],row['x'])
            for bin_id in range(-1,m):
                name='p%d'%g if bin_id<0 else 'g%db%d'%(g,bin_id)
                data=iter(unpack(w/'sweep'/(name+'.plan')))
                limits=[next(data),next(data)]
                if bin_id<0:
                    self.assertEqual(limits,[1,1])
                    x=F(row['x'][1])
                    b=F('1e-12')*(1+2*x+6*x**2)
                    self.assertLess(F(row['need']),F(row['budget']))
                    self.assertLess(F(row['budget']),b)
                    for x in shape:
                        outward(next(data),b*x)
                        cells+=1
                else:
                    x,y=a['speeds']
                    self.assertEqual(limits,sorted(F(x*(m-i)+y*i,m*2**24)
                                     for i in [bin_id,bin_id+1]))
                indices=steps['offsets'][name]
                for j,(l,r) in enumerate(zip(indices,indices[1:])):
                    self.assertEqual(next(data),r-l)
                    chart=(-1-a['fit'],j,0) if bin_id<0 else (
                        g,j,int(j>=a['split'] and bin_id>=m//2))
                    for v in prices[chart]:
                        outward(next(data),v)
                        charges+=1
                self.assertEqual(list(data),[])
        self.assertEqual((cells,charges),(96256,419148))

    def test_clock(self):
        for x in [F(1,500*32),F(12,25),F(54,71),F(113,100),F(2)]:
            a,b=c.clock(x)
            l,r=exp_bounds(x)
            self.assertTrue(0<a<=l*c.D**4<=r*c.D**4<=b)
            self.assertLess(b-a,F('1e-20')*c.D**4)

    def test_shifted_clock_rejected(self):
        a=read(w/'products/groups.json')[-1]
        offsets=read(w/'ranges/steps.json')['offsets']['g46b7']
        data=list(struct.iter_unpack('<11d',(w/'sweep/g46b7.trace').read_bytes()))
        data[-1]=data[-1][:-2]+(.1,.2)
        with self.assertRaisesRegex(ValueError,'absolute label clock'):
            c.check_times(a,7,offsets,data)

    def test_guard(self):
        v=unpack(w/'sweep/g46b5.trace')
        with TemporaryDirectory() as t:
            f=Path(t)/'corrupt'
            for i,z in [(0,v[1]),(1,-1),(3,1/62),(4,979),(5,inf),(7,101),(9,1)]:
                f.write_bytes(pack([*v[:i],z,*v[i+1:]]))
                with self.assertRaises(ValueError):
                    summary(f,[0,len(v)//11])

    def test_strip(self):
        # Flat constraints. A nonzero launch, jumps, and two imposed forcing
        # caps give explicit lower tests on what the comparison must charge.
        n=512
        e=2**-21
        with TemporaryDirectory() as tmp:
            root=Path(tmp)
            raw,plan,start,tag=(root/x for x in ('flat','plan','start','state'))
            flat=[1,1,0,0,0,0,1,1,0,0,1,1,0,0]
            raw.write_bytes(pack(flat)*n*2)
            start.write_bytes(pack([.618,.619]+[e,2*e]*(4*n)))
            data=[.25,1.25,2,0,0,0,0,0,5*e,7*e,2*e,3*e]
            def run(vals,accept):
                plan.write_bytes(pack(vals))
                p=subprocess.run([w/'sweep/march',plan,raw,tag,start,str(n),'1'],capture_output=True)
                self.assertEqual(p.returncode==0,accept,p.stderr)
            run(data,True)
            after=unpack(root/'state.end')
            trace=unpack(root/'state.trace')
            self.assertEqual(len(trace),22)
            self.assertEqual(len(after),8*n+2)
            for v in [F(1,4),F(7,8),F(5,4)]:
                t=v/500
                l,r=exp_bounds(t)
                self.assertTrue(F(after[0])<=F(.618)*l<=F(.619)*r<=F(after[1]))
                z=F(e)+2*F(e)/(1-2*F(e))+5*F(e)*t
                m=F(e)*(5*l+7*(1-r))
                self.assertGreaterEqual(F(trace[12]),z)
                self.assertGreaterEqual(F(trace[13]),m)
                # All origins above .4 remain live in this synthetic strip.
                self.assertGreaterEqual(F(min(after[2+2*820::2])),z)
                self.assertGreaterEqual(F(min(after[3+2*820::2])),m)
            for i,x in [(0,0),(1,-1),(1,4),(2,1),(4,-e),(10,1),(11,inf)]:
                changed=data.copy()
                changed[i]=x
                run(changed,False)
            raw.write_bytes(raw.read_bytes()[:-1])
            run(data,False)

    def test_edge_join(self):
        edge=read(turn/'boundary/certificate.json')
        h=read(turn/'induction.json')['edge']
        contact=read(w/'end/certificate.json')['contact']
        c.check_edge(edge,h,contact)
        for key,x in [('Q','1.7e-7'),('q','8.5e-8'),('k','1.1e-6')]:
            change=deepcopy(h)
            change[0][key]=x
            with self.assertRaises(ValueError):
                c.check_edge(edge,change,contact)
        for key in ('contacts','mismatch','k'):
            bad=deepcopy(edge)
            if key=='contacts':bad['edge'][key][1][1]=0
            elif key=='mismatch':bad['edge'][key][1][1]=edge['scalar_denominator']
            else:bad['edge'][key][0]=0
            with self.assertRaises(ValueError):
                c.check_edge(bad,h,contact)

    def test_exterior_join(self):
        la=read(w/'launch/certificate.json')
        en=read(w/'end/certificate.json')
        c.check_launch(la,en)
        for k in ['energy','Q_abs','incident_defect','harmonic']:
            bad=deepcopy(la)
            bad['narrow']['launch'][k]=la['denominator']
            with self.assertRaises(ValueError):
                c.check_launch(bad,en)
        rays=read(turn/'trial/rays/rays.json')
        tr=read(w/'crossing/certificate.json')
        for key in ['T','eta','gamma','mu']:
            bad=deepcopy(en)
            bad['enhanced']['spectral'][key]=[0,0]
            with self.assertRaises(ValueError):
                c.check_scales(rays,bad,tr)

    def test_terminal_join(self):
        s=read(w/'certificate.json')['comparison']
        c.joins(w,turn,s)
        for k,v in [('log_error','.000277'),('momentum_error','.000262'),('face',None)]:
            bad=deepcopy(s)
            if v:bad['bounds'][k][0]=v
            else:bad['terminal_sha256']='0'*64
            with self.assertRaises(ValueError):
                c.joins(w,turn,bad)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--turn',type=Path,default=TURN)
    o=p.parse_args()
    w,turn=o.work,o.turn
    unittest.main(argv=['test_sweep.py','-v'])
