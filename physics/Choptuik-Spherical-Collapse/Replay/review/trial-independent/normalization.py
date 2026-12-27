"""Supplementary enclosure for the normalization of D, independent of transport."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import json
from flint import arb, ctx

import chart as c
import phase


def polynomial_anchor(d):
    """Represent the derivative of the unit anchor as a sum of Chebyshev modes."""
    c.require(len(d)==81 and all(type(v) is int for v in d), "anchor vector")
    mag = arb(sum(v*v for v in d)).sqrt()
    c.require(mag>0,'anchor length')
    # Multiplication by t in the T_j(t) basis. Build Legendre polynomials exactly.
    previous, current = [Q(0)]*81, [Q(1)]+[Q(0)]*80
    coeff = [arb(0)]*80
    for j in range(80):
        factor = d[j+1]*arb(2*j+1).sqrt()/mag
        for i in range(j+1):
            coeff[i] += factor*current[i].numerator/current[i].denominator
        t = [Q(0)]*81
        for i in range(j+1):
            t[abs(i-1)] += current[i]/2
            t[i+1] += current[i]/2
        previous, current = current, [((2*j+1)*a-j*b)/(j+1)
                                     for a,b in zip(t,previous,strict=True)]
    return d[0]/mag, c.Band(coeff)


def check(D,Dx,d):
    a, p = polynomial_anchor(d)
    dot = a*D.val(0) + (p*Dx).integral().val(1)
    norm = c.B(D,Dx)
    defect = (dot-1).abs_upper()
    c.require(norm < 1+arb(1)/10**18 and defect < arb(1)/10**18,'trial normalization')
    return dict(norm_up=c.ub(norm,30), projection_error_up=c.ub(defect,30))


def run():
    with ctx.workprec(384):
        raw = phase.read()
        nu,_,phi = phase.run(raw)
        Y,J,Jx,*_ = c.chart(c.pullback(raw,nu,phi),nu)
        mode = c.MODE.read_bytes()
        c.require(sha256(mode).hexdigest()==c.MODE_SHA256, 'mode')
        data = json.loads(mode)
        n = [arb(i)/data['denominator'] for i in data['n_chebyshev']]
        W = [2*a+b for a,b in zip(n,c.times_x(c.diff(n)),strict=True)]
        w, wy = c.compose(Y,W,c.diff(W))
        anchor = Path(__file__).with_name('anchor.json').read_bytes()
        result = check(J*J*w,2*J*Jx*w-J*J*J*wy,json.loads(anchor))
        result['anchor_sha256'] = sha256(anchor).hexdigest()
        c.require(result['anchor_sha256']=='7814be41b10554efe953e9d32eaa068026c42f8afa437e995506c0b9f48bb4bd',
                  'anchor identity')
        return result


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
