#!/usr/bin/env python3
"""Find a positive combination of pair products of valid cuts to bound purity."""
import json
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog
from verify import HERE, row


def main():
    cuts = json.loads((HERE/'cuts.json').read_text())['cuts']
    bounds = json.loads((HERE/'bounds.json').read_text())['coordinates']
    ids = {i for sides in bounds.values() for v in sides.values() for i,w in v['dual']}
    ids = np.array(sorted(ids | set(range(0,len(cuts),13))))
    h = np.array([cuts[i][1] for i in ids])
    a = 3*np.array([row(r) for r in h])/1e8
    b = h[:,:3].sum(axis=1)/1e8
    p,q = np.triu_indices(len(ids))
    linear = b[p,None]*a[q]+b[q,None]*a[p]
    monomials = list(combinations_with_replacement(range(8),2))
    quadratic = np.array([a[p,i]*a[q,j]+(a[p,j]*a[q,i] if i!=j else 0) for i,j in monomials])
    objective = -np.r_[np.zeros(8),[2*int(i==j or (i,j)==(0,1)) for i,j in monomials]]
    result = linprog(b[p]*b[q],A_eq=np.vstack([linear.T,quadratic]),b_eq=objective,bounds=(0,None))
    if not result.success:
        raise ValueError(result.message)
    records = [[int(ids[p[k]]),int(ids[q[k]]),round(v*10**12)] for k,v in enumerate(result.x) if v>1e-12]
    (HERE/'radius.json').write_text(json.dumps(records,separators=(',',':'))+'\n')
    print('squared radius',result.fun,'Frobenius',np.sqrt(result.fun),'operator',np.sqrt(result.fun*2/3))


if __name__=='__main__':
    main()
