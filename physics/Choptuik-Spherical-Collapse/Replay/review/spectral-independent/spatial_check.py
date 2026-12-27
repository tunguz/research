"""Repeat 16 evenly spaced phases with changed polynomial and dyadic scales."""
from fractions import Fraction
import hashlib
import json
import numpy as np
import spatial as s


def run():
    doc = json.loads((s.HERE/'spatial.json').read_text())
    saved = []
    for name in ('spatial.npy','spatial_tail.npy'):
        path = s.OUT.parent/name
        s.check(hashlib.sha256(path.read_bytes()).hexdigest()==doc['files'][name], 'packet identity')
        saved.append(np.load(path,allow_pickle=False))
    mat = np.concatenate(saved,axis=1)
    s.check(mat.shape==(1024,257,81),'packet dimensions')
    # Fresh process, alternate arithmetic settings.
    s.basis.cache_clear()
    s.moments.cache_clear()
    s.mark.cache_clear()
    s.ctx.prec=416
    s.DEG,s.BITS,s.M,s.J,s.GRID = 304,224,226,420,576
    s.S,s.UNIT=1<<s.BITS,1<<136
    raw = s.phase.read()
    nu,_,phi=s.phase.run(raw)
    count=0
    for j,*args in s.table(raw,nu,phi):
        if j%64:
            continue
        data = s.factors(*args)
        block,err,_ = s.project([s.apply(v,data) for v in s.basis()])
        allowance = Fraction(err,s.S*s.UNIT)+Fraction(doc['rows'][j][0],doc['scale'])
        # Both estimates are Frobenius bounds by their derivation. Include the
        # extra rows from the higher-degree run, using zeros in the first one.
        discrepancy=0
        for col,values in enumerate(block):
            for k,x in enumerate(values):
                z = float(mat[j,k,col]) if k<257 else 0.
                if x!=z:
                    discrepancy+=(Fraction(x)-Fraction(z))**2
        s.check(discrepancy<=allowance**2 and allowance<Fraction(1,10**13),'packet discrepancy')
        count+=1
    s.check(count==16,'incomplete alternate run')
    print('All 16 phase matrices agree within combined certified errors.')


if __name__=='__main__':
    run()
