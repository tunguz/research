#!/usr/bin/env python3
"""Extract rational sharp supporting duals and feasible vertices of the word-cut polytope."""
from fractions import Fraction as F
from math import lcm
import json
import numpy as np
from scipy.optimize import linprog
from verify import HERE, NAMES, objective, row


def solve(matrix, rhs):
    aug = [[F(int(q)) for q in r]+[F(int(v))] for r,v in zip(matrix,rhs)]
    for j in range(8):
        p = next(k for k in range(j,8) if aug[k][j])
        aug[j],aug[p] = aug[p],aug[j]
        aug[j] = [q/aug[j][j] for q in aug[j]]
        for k in range(8):
            if k != j:
                v = aug[k][j]
                aug[k] = [a-v*b for a,b in zip(aug[k],aug[j])]
    return [r[-1] for r in aug]


def main():
    hs = [h for _,h in json.loads((HERE/'cuts.json').read_text())['cuts']]
    A = np.array([row(h) for h in hs],dtype=int)
    b = np.array([h[2] for h in hs])
    data = {}
    for j,name in enumerate(NAMES):
        c,offset = objective(j)
        data[name] = {}
        for side,sign in [('lower',1),('upper',-1)]:
            rhs = sign*np.array(c)
            out = linprog(rhs,A_ub=-A/1.e8,b_ub=b/1.e8,bounds=(None,None),
                          options=dict(dual_feasibility_tolerance=1.e-10,primal_feasibility_tolerance=1.e-10))
            if not out.success:
                raise ValueError(out.message)
            active = list(map(int,np.where(out.ineqlin.marginals < -1.e-10)[0]))
            # Some diagonal objectives attain an optimum along a positive-dimensional face.
            # Add tight rows until the vertex is uniquely specified.
            rows = list(active)
            for i in np.argsort(out.ineqlin.residual):
                if len(rows)==8:
                    break
                if i not in rows and np.linalg.matrix_rank(A[rows+[i]]) > len(rows):
                    rows.append(int(i))
            for _ in range(100):
                basic = A[rows]
                dual = solve(basic.T,rhs)
                x = solve(basic,-b[rows])
                assert all(v>=0 for v in dual)
                den = lcm(*(v.denominator for v in x))
                xx = [int(q*den) for q in x]
                slack = [h[2]*den + sum(a*v for a,v in zip(row(h),xx)) for h in hs]
                if min(slack) >= 0:
                    break
                # A numerical optimum may violate a nearly parallel cut. Pivot the
                # exact dual-feasible basis until all primal slacks are nonnegative.
                i = min(range(len(slack)), key=slack.__getitem__)
                coeff = solve(basic.T,A[i])
                leave = min((j for j in range(8) if coeff[j]>0),key=lambda j:(dual[j]/coeff[j],rows[j]))
                rows[leave] = i
            else:
                raise ValueError('rational basis did not converge')
            value = offset + sum(q*v for q,v in zip(c,x))
            data[name][side] = dict(value=str(value),dual=[[i,str(q)] for i,q in zip(rows,dual) if q],
                                    vertex=list(map(str,x)))
        print(name,*[float(F(data[name][s]['value'])) for s in ('lower','upper')])
    (HERE/'bounds.json').write_text(json.dumps({'coordinates':data},indent=1)+'\n')


if __name__ == '__main__':
    main()
