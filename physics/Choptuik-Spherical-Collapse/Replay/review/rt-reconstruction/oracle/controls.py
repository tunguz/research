"""Identities, direct substitution checks and deliberate corruptions in RAM."""
import argparse
from array import array
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from random import Random
import sys

import direct as d


totals = Counter()


def check(label, test):
    d.require(test,label)
    totals[label] += 1


def algebra():
    # Compare the unreduced Omega rows with the selected quadratic
    # equations in the paper on each diagonal and each mixed pair.
    def reduced(v):
        a,b,c,h,e,f,g = v
        u = Q(a*a,4)
        return ((b-h)*a-2*b*e+2*f*g,
                u-a*c+2*b*b-c*c,
                f*f-g*g-b*b-u+a*c,
                2*(b*f-c*g))

    for i,j in product(range(7),repeat=2):
        v,w = d.basis(i),d.basis(j)
        p = tuple(x+y for x,y in zip(v,w))
        check('quadratic values', d.omega(p)==reduced(p))
        direct = tuple(2*(x-y-z) for x,y,z in zip(reduced(p),reduced(v),reduced(w)))
        check('selected polarization', d.doubled('primary',i,j)==direct)

    # Check the transport identity by comparing integer arrays of
    # ordinary monomial coefficients, including both axes.
    L = 274
    T = [[1]+[0]*(L-1),[0,1]+[0]*(L-2)]
    for j in range(2,L):
        T.append([2*x-y for x,y in zip([0]+T[-1][:-1],T[-2])])
    lower = [0]*L
    for j,p in enumerate(T):
        derivative = [k*x for k,x in enumerate(p)][1:]+[0]
        lhs = [x+u+v for x,u,v in zip(p,derivative,[0]+derivative[:-1])]
        rhs = [(j+1)*x+j*y for x,y in zip(p,lower)]
        check('transport polynomials', lhs==rhs)
        lower = [x+d.c(j)*y for x,y in zip(lower,p)]
        if j%2:
            q = [0]*L
            for k,m in d.divide_x((j,-3)):
                q = [x+m*y for x,y in zip(q,T[k])]
            check('division polynomials', [0]+q[:-1]==[-3*x for x in p])
    try:
        list(d.divide_x((2,1)))
    except ArithmeticError:
        totals['even numerator rejected'] += 1
    else:
        raise ArithmeticError('even numerator should fail')


def substitute():
    rng = Random(7201)
    for r,s in [(1,0),(1,24),(1,96),(2,0),(2,96),(4,97)]:
        indices = range(1,274,2) if r==1 else range(274)
        rhs = {k:(rng.randint(-10**17,10**17),rng.randint(-10**17,10**17))
               for k in indices}
        a = b = Q(0)
        for j,x,y,m in d.line(r,s,rhs):
            u,v = Q(x,m),Q(y,m)
            p,q = (j+1)*d.NU,Q(s,2)
            pair = (p*u-q*v+d.c(j)*d.NU*a,p*v+q*u+d.c(j)*d.NU*b)
            check('direct substitution', pair==rhs[j])
            a,b = a+j*u,b+j*v


def corrupt(system,folder,table):
    low,rows = d.layout(system)
    slots = {v:i for i,v in enumerate(rows)}
    path = folder/system
    errors = array('q',(path/'error.i64').read_bytes())
    cases = [('axis half',(2,0,0,0)),('imaginary reversal',(2,2,0,1)),
             ('drop high rows',low[-1]),('rounding budget',(1,0,1,0))]
    if system=='primary':
        cases.append(('parameter removed',d.SCALAR))
    with (path/'operator.i64').open('rb') as stream:
        for mode, coord in cases:
            k = slots[coord]
            size = len(rows)*8
            stream.seek(k*size)
            original = array('q',stream.read(size))
            radius = d.FINE*errors[k]
            raw,_ = d.discrepancy(table,system,coord,rows,slots,original)
            check('original accepted',0<raw<=radius)
            vector = list(original)
            if mode=='axis half':
                vector = [x//2 for x in vector]
            elif mode=='imaginary reversal':
                vector = [-x for x in vector]
                vector[k] += 2*d.OUT
            elif mode=='drop high rows':
                vector[len(low):] = [0]*(len(rows)-len(low))
            elif mode=='parameter removed':
                vector = [0]*len(rows)
            elif mode=='rounding budget':
                radius = 0
            else:
                raise ArithmeticError(mode)
            result,_ = d.discrepancy(table,system,coord,rows,slots,vector)
            check(mode+' rejected',result>radius)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=d.Path,default=d.ROOT/'tmp/rt-reconstruction')
    args = parser.parse_args()
    d.require(sys.byteorder=='little' and array('q').itemsize==8,'ABI')
    table = d.ref(d.REF)
    algebra()
    substitute()
    for system in d.CONFIG:
        corrupt(system,args.work,table)
    print(json.dumps(dict(status='PASS_CONTROLS',checks=totals),indent=2,sort_keys=True))
