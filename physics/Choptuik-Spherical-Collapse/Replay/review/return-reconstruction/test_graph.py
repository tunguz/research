"""Perturb one Stage 3 interface assertion at a time after file-hash checks."""
import argparse
from pathlib import Path
from unittest.mock import patch

import graph
from grid import read,check,HERE


def run(axis,trial,gain):
    def verify():
        return graph.verify(axis,trial,gain)
    check(verify()==read(HERE/'graph.json'),'unperturbed graph comparison')
    checks=[
        (axis,'collar.reserved_lower',0,'collar'),
        (axis,'section.det.0',0,'section det'),
        (axis,'inputs.trial','altered','reference'),
        (trial/'packets/certificate.json','mode_sha256','altered','trial'),
        (trial/'rays/certificate.json','scalars.phi.0',0,'trial scalar phi'),
        (trial/'certificate.json','conditional_on_transport.ordinary_upper','6.105e-16','trial hypotheses'),
        (trial/'chart.json','ell_D.0',0,'trial hypotheses'),
        (gain/'results/count/certificate.json','winding.outside',2,'rank'),
        (gain/'results/closure/certificate.json','signed.contour.feedback','1','continuum'),
        (gain/'results/closure/certificate.json','signed.growing.left','61','section transversality'),
        (gain/'results/closure/certificate.json','signed.growing.mu_lower','99','multiplier')]
    for path,locator,replacement,reason in checks:
        def altered(file):
            result=read(file)
            if file==path:
                obj=result
                for part in locator.split('.')[:-1]:
                    obj=obj[part]
                key=locator.split('.')[-1]
                obj[int(key) if key.isdecimal() else key]=replacement
            return result
        with patch.object(graph,'read',altered):
            try:
                verify()
            except ValueError as err:
                check(str(err)==reason,(locator,str(err),reason))
            else:
                raise ValueError('accepted perturbation '+locator)
    print('PASS graph baseline and',len(checks),'rejected perturbations')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['axis','trial','gain']:
        p.add_argument('--'+k,type=Path,required=True)
    run(**vars(p.parse_args()))
