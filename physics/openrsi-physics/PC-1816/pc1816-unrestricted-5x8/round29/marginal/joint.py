"""Intersect the slope and Bloch-axis certificates at the same marginal."""
from collections import Counter
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

import verify as marginal

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("round29_spectral_axes", HERE.parent/"spectrum"/"verify.py")
sphere = module_from_spec(spec)
spec.loader.exec_module(sphere)
COHERENCE = F(3,40)
CONDITION = F(4)


def angular(r, R, p, P, scale):
    """One angular certificate excludes every larger block-to-anchor scale."""
    width = max(R-r,P-p)
    for k, n, max_width in ((6,12,1), (10,20,F(1,16)), (14,28,F(1,64))):
        if width <= max_width and sphere.coherent(r,R,p,P,scale,k,n):
            return True
    return False


def condition(r, R, p, P):
    if marginal.exclude(((r,R),(F(0),1/CONDITION),(p,P))):
        return 'slope tests'
    if angular(r,R,p,P,CONDITION):
        return 'angular tests'
    return None


def scale_cut(r, R, p, P, hi):
    # The condition-number proof has already eliminated s <= 1/4.
    if hi <= F(1,4):
        return 'condition number'
    if marginal.exclude(((r,R),(F(0),hi),(p,P))):
        return 'slope tests'
    if sphere.certificate(r,R,p,P,6,12,False):
        return 'all scales'
    if angular(r,R,p,P,1/hi):
        return 'angular tests'
    return None


def tilt(r, R, p, P):
    # A violation of 3p < s puts s <= 3P.
    return scale_cut(r,R,p,P,min(F(1),3*P))


def population(r, R, p, P):
    # At trace one g_v=s/(1+r+s), so g_v <= 7/50 implies s <= 7(1+R)/43.
    return scale_cut(r,R,p,P,min(F(1),7*(1+R)/43))


def coherent(r, R, p, P):
    if (1-COHERENCE)*(1-r)**2*P*(1-P) < COHERENCE*r:
        return 'below bound'
    if sphere.certificate(r,R,p,P,6,12,False):
        return 'angular and clean planes'
    for bins in (4,16,64):
        if bins>4 and max(R-r,P-p)>F(1,16):
            break
        # Sweep the possible repeated-ray eigenvalue downward. An angular
        # exclusion at the top of a slab also covers every remaining slab.
        for j in reversed(range(bins)):
            lo, hi = max(F(2,11),F(j,bins)), F(j+1,bins)
            if lo > hi or marginal.exclude(((r,R),(lo,hi),(p,P))):
                continue
            if angular(r,R,p,P,1/hi):
                return 'joint scale bounds'
            break
        else:
            return 'joint scale bounds'
    return None


def cover(rule):
    stack = [(F(1,3),F(8,9),F(0),F(1,4),0)]
    counts = Counter()
    while stack:
        r,R,p,P,depth = stack.pop()
        result = rule(r,R,p,P)
        if result:
            counts[result] += 1
        elif depth >= 22:
            raise ArithmeticError(('unclosed shape and tilt',r,R,p,P))
        elif R-r >= P-p:
            m = (r+R)/2
            stack.extend([(r,m,p,P,depth+1),(m,R,p,P,depth+1)])
        else:
            m = (p+P)/2
            stack.extend([(r,R,p,m,depth+1),(r,R,m,P,depth+1)])
    return counts


if __name__ == '__main__':
    for rule, statement in ((condition, f'condition number < {CONDITION}'),
                            (coherent, f'squared relative coherence < {COHERENCE}'),
                            (tilt, '3p < repeated eigenvalue / upper block eigenvalue'),
                            (population, 'trace-one repeated eigenvalue > 7/50')):
        counts = cover(rule)
        print(f'PASS {statement}; {sum(counts.values())} closed shape cells; {dict(counts)}',flush=True)
