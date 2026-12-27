"""Extract illustrative samples from the compact review packet, never proof inputs."""
from fractions import Fraction as Q
from math import sqrt
from pathlib import Path
import json
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'review/retention-independent'))
import axis
import gzip, hashlib


def field(nt=1024, nx=1536):
    """Section 2, Optical phase. Evaluate the finite RT reference in physical radius."""
    axis.ctx.prec = 384
    raw = axis.phase.read()
    nu, T, phi = axis.phase.run(raw)
    rows = axis.decompose(raw, nu, phi)
    z = np.array([float(s/T) for s in axis.clock_edges(rows['cone'], nu, nt, T)])
    # Separate axial calculation using the integrated Fourier coefficients of log(1/J).
    A = axis.samples(rows['A'], 1, nt, axis.R(0))
    I = axis.samples(rows['I'], 0, nt, axis.R(0))
    trace = [float(-a*i.exp()/(2*nu*axis.R(2).sqrt())) for a,i in zip(A,I)]
    nu = float(nu)
    coeff = np.zeros((2, 450, 1350), complex)
    for (f,m,j), (a,b) in raw.items():
        if f:
            coeff[f//2-1,m,j] = (a+1j*b)*(1+bool(m))*(1+bool(j))/axis.phase.DEN
    x = np.linspace(0, 1, nx+1)
    basis = np.polynomial.chebyshev.chebvander((x-1)/(1+x), 1349)
    im = .5j*np.arange(450)
    radial = (coeff @ basis.T)*np.exp(im[:,None]*(float(phi)-np.log1p(x)/nu))
    t = np.linspace(0, 2*np.pi, nt+1)
    h2, F = (np.exp(t[:,None]*im) @ radial).real/(nu*(1+x))
    # Trapezoids in the optical label and linear interpolation for display only.
    integ = np.cumsum((h2[:,1:]+h2[:,:-1])/(2*nx), axis=1)
    E = np.exp(-np.pad(integ, ((0,0),(1,0))))
    Y = (1-x)*E
    J = E+Y*h2
    n = -F/(np.sqrt(2)*J)
    assert J.min() > 0 and np.all(np.diff(Y, axis=1)<0)
    assert np.max(abs(n[0]+n[-1])) < 1e-11 and abs(n).max() < 4
    err = np.max(abs(n[:-1,-1]-trace))
    print('Axial cross-check, maximum sample difference', err)
    assert err < 1e-6
    y = np.linspace(1, 0, 800)
    rad = np.array([np.interp(y,r[::-1],v[::-1]) for r,v in zip(Y,n)])
    clock = (np.arange(1000)+.5)/1000
    core = np.array([np.interp(clock,z,v) for v in rad.T])
    speed = np.array([nu-float(b) for b in axis.samples(rows['cone'],0,nt,axis.R(0))])
    assert .247098 < speed.min() < speed.max() < .300881
    assert abs(2*np.pi*speed.mean()-float(T)) < 1e-12
    return dict(core=core, clock=z, trace=np.r_[trace,0.], speed=np.r_[speed,speed[0]], nu=nu)


def trial():
    coeff = json.loads(axis.MODE.read_bytes())['n_chebyshev']
    assert len(coeff)==193
    N = np.polynomial.Chebyshev([int(a)/2**160 for a in coeff], domain=[0,1])
    y = np.linspace(0,1,801)
    return dict(y=y, N=N(y), W=2*N(y)+y*N.deriv()(y))


def comparisons():
    base = ROOT/'review'
    atlas = json.loads((base/'turn-reconstruction/handoff.json').read_text())
    data = gzip.decompress((base/'trapping-independent/certificate-leaves.jsonl.gz').read_bytes())
    assert hashlib.sha256(data).hexdigest()==json.loads(
        (base/'positive-reconstruction/crossing.json').read_text())['leaves_sha256']
    positive,negative=[],[]
    for row in data.splitlines():
        r=json.loads(row)
        a,b=map(Q,atlas['positive']['groups'][r['g']]['x'])
        j,n=r['j'],r['d']
        hi=a+(b-a)*(j+1)/n
        assert hi==Q(r['phase_upper'])
        positive.append((a+(b-a)*j/n,hi,Q(r['bounds'][3])))
    paths=json.loads((base/'negative-independent/certificate.json').read_text())['paths']
    for i,g in enumerate(atlas['negative']['groups']):
        a,b=map(Q,g['x'])
        for j in range(8):
            negative.append((a+(b-a)*j/8,a+(b-a)*(j+1)/8,
                             Q(paths[f'g{i}b{j}'][2],10**12)))
    assert len(positive)==992 and len(negative)==112
    for records in (positive,negative):
        records.sort()
        assert all(i[1]==j[0] for i,j in zip(records,records[1:]))
        print('Cover, min and max', min(records,key=lambda r:r[2]),max(records,key=lambda r:r[2]))
    return dict(positive=np.array(positive,float),negative=np.array(negative,float))


if __name__ == '__main__':
    np.savez_compressed(sys.argv[1], **comparisons(), **trial(), **field())
