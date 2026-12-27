"""Perturb the new joins after parsing to ensure that hashes do not mask scalar failures."""
from fractions import Fraction as F
import math,unittest
from unittest.mock import patch
import faces,joins

read=joins.read


class Joins(unittest.TestCase):
    def reject(self,fn,file,fields,value,reason):
        def altered(name):
            obj=read(name)
            if name==file:
                q=obj
                for key in fields[:-1]:
                    q=q[key]
                q[fields[-1]]=value
            return obj
        with patch.object(joins,'read',altered),self.assertRaisesRegex(ValueError,reason):
            fn()

    def test_interfaces(self):
        c='/certificate'
        for fn,file,path,value,reason in [
            (joins.background,'rt-independent/residual',['rows',0],'1','residual'),
            (joins.scales,'turn-reconstruction/boundary',['taper','jets','beta'],[0,0],'section cb'),
            (joins.window,'turn-reconstruction/profiles',['upper','foot'],1<<179,'profile foot'),
            (joins.window,'turn-reconstruction/flow',['base','guard_min'],'1e-18','base tube'),
            (joins.window,'trial-reconstruction/chart',['nominal',1],1<<300,'trial precision'),
            (joins.induction,'turn-reconstruction/window',['raw','nominal'],5<<44,'quadratic'),
            (joins.launches,'turn-reconstruction/handoff',['positive','groups',1,'x',0],'17','cover'),
            (joins.launches,'positive-reconstruction/paths',['g0b0','launch'],'0','positive launch'),
            (joins.launches,'negative-independent',['launches',0,'budget'],'0','negative launch'),
            (joins.outcomes,'negative-independent',['physical_joint',2,1],0,'strip'),
            (joins.outcomes,'negative-independent',['paths','g13b7',3],10**12,'negative terminal'),
            (joins.outcomes,'positive-reconstruction/paths',['g0b0','terminal',0],'.000278','terminal'),
            (joins.outcomes,'positive-reconstruction/crossing',['lower','mass_coefficient',0],
             '.03010450','crossing'),
            (joins.outcomes,'positive-reconstruction/cylinder',['inputs','launch','enhanced','energy'],
             '0','incident energy')]:
            with self.subTest(file=file,path=path):
                if file.endswith(('residual','boundary','window','independent','cylinder')):
                    file+=c
                self.reject(fn,file,path,value,reason)

    def test_upper_window_uses_full_mu(self):
        with patch.object(joins,'DM',F('100.154')-joins.M),self.assertRaisesRegex(
                ValueError,'window positive'):
            joins.induction()

    def test_wrong_power_bound(self):
        self.reject(lambda:joins.spectrum(joins.scales()),'gain-reconstruction/closure/certificate',
                    ['signed','contour','resolvent'],'152000000','powers')

    def test_binary_restart(self):
        for d in (1,3,65537,10**80,1<<1000):
            for n in [-2**143+7,-3,-2,-1,0,1,2,3,2**100+11]:
                q=F(n,d)
                a,b=faces.binary(n,d)
                self.assertLessEqual(a,q)
                self.assertGreaterEqual(b,q)
                self.assertTrue(a==b or math.nextafter(a,math.inf)==b)

    def test_integral_ordinates(self):
        # t^i has nonnegative increasing Bernstein coefficients on a positive subinterval.
        for i in range(9):
            v=[k**i*faces.DEN*faces.UNIT for k in range(9)]
            self.assertEqual(faces.density(v,F(3,8),F(1,2)),F(3,8)**i)


if __name__=='__main__':
    unittest.main()
