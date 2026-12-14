"""Exploratory continuation toward smaller radii. Separate from the main four cuts.

Uses a secant predictor on the coarse grid. Corrected roots may change
branches. The finer results at each depth are independent Newton corrections.
"""
import numpy as np
from experiment import continuation, refine, record, write
from balanced import Balanced


def extend(tau):
    for p,data in continuation(tau):
        pass
    prior=None
    step=.125
    while p.depth<9:
        depth=p.depth+step
        q=Balanced(tau,22,6,depth)
        guess=data
        if prior is not None:
            guess=tuple(cur+step*(cur-prev)/(p.depth-d0) for cur,prev in zip(data,prior))
        try:
            corrected=q.balance(guess,maxit=9)
        except RuntimeError:
            if step<=1/128:
                raise
            step*=.5
            continue
        prior,d0=data,p.depth
        p,data=q,corrected
        if depth in (7.,8.,9.):
            yield p,data


def run():
    rows=[]
    for tau in (-6,4):
        for p,data in extend(tau):
            rows.append(record(p,data,3))
            for n,m in ((32,8),(44,10),(52,12)):
                p,data=refine(p,data,n,m,power=3)
                rows.append(record(p,data,3))
    write('deeper.csv',rows)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
