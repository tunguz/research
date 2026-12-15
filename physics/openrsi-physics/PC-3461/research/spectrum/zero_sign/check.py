"""Independent spot checks of the integral solve and weak-form spectra."""
import csv
import numpy as np
from scan import HERE,point,save
import backgrounds
import transverse
from numpy.polynomial import Chebyshev


def audit(name,t,a,N,cut):
    ref = point(t,a)
    _,record = backgrounds.generate(('',0,str(t),str(a),N))
    bg = {k:Chebyshev(v) if k in ('G','Q','P','B') else v for k,v in record.items()}
    kerr = backgrounds.kerr(bg['m'],bg['z'])
    row = dict(case=name,tau=t,a=a,N=N,cut=cut,K_drift=bg['K_drift'],
               charge_diff=bg['charge_diff'],spin_change=max(
               abs(record['j_'+side]/ref[side]-1) for side in ('left','right')))
    for label,profile in [('new',bg),('kerr',kerr)]:
        out,skew,defect = transverse.solve(profile,cut,2*cut+24,3)
        e,res = out['DR']
        row[label+'2'] = e[1]
        row[label+'_change'] = max(abs(v-ref[label+str(j+1)]) for j,v in enumerate(e))
        row[label+'_residual'] = max(res)
        assert row[label+'_change']<2e-9 and max(res)<1e-7
    assert row['spin_change']<2e-9
    return row


if __name__=='__main__':
    def records(file):
        with (HERE/file).open() as fp:
            return list(csv.DictReader(fp))
    curves = records('curves.csv')
    joint = records('intersection.csv')[-1]
    pair = records('partners.csv')[3]
    tests = [('Kerr zero',1,float(curves[7]['kerr_zero']),40,36),
             ('new zero',1,float(curves[7]['new_zero']),40,36),
             ('candidate',1,.04,40,36),
             ('partner',float(pair['partner_tau']),float(pair['partner_a']),40,36),
             ('intersection',float(joint['tau']),float(joint['a']),64,52),
             ('second mode positive',2.5,.03,64,52),
             ('outer corner',3,.035,88,68)]
    rows = []
    for test in tests:
        rows.append(audit(*test))
        print(rows[-1],flush=True)
    save('checks.csv',rows)
