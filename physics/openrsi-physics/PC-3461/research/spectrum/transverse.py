"""Biaxial Li–Lucietti spectrum and the weighted gravitational problem.

See transverse.md for the operator identity and normalization.
Run python3 -B research/spectrum/transverse.py after backgrounds.py.
"""
from functools import lru_cache
from pathlib import Path
import csv
import json
import numpy as np
from scipy.linalg import eigh
from scipy.linalg.blas import dgemm
from scipy.special import eval_jacobi, poch, roots_legendre

from backgrounds import load, kerr

HERE = Path(__file__).resolve().parent


def transpose(y):
    return y.swapaxes(-1, -2)


def sym(y):
    return (y + transpose(y)) * 0.5


def comm(x, y):
    return x @ y - y @ x


def skew(a, b, c):
    """Skew endomorphism with entries (21,31,32)=(a,b,c)."""
    a, b, c = np.broadcast_arrays(a, b, c)
    z = np.zeros_like(a)
    return np.stack([z, -a, -b, a, z, -c, b, c, z], axis=-1).reshape(-1, 1, 3, 3)


def scalar(f):
    return f[:, None, None, None]


@lru_cache(maxsize=6)
def basis(cut, nq):
    """Associated Legendre tensor harmonics. Axis conditions are built in."""
    x, weights = roots_legendre(nq)
    rho2 = 1 - x*x
    components = [(0, np.diag([-.5, -.5, 1.])),
                  (1, np.array([[0,0,1], [0,0,0], [1,0,0]])),
                  (1, np.array([[0,0,0], [0,0,1], [0,1,0]])),
                  (2, np.diag([1., -1., 0.])),
                  (2, np.array([[0,1,0], [1,0,0], [0,0,0]]))]
    data = []
    for r in range(cut+1):
        def d(j):
            return (eval_jacobi(r-j, j, j, x)*poch(r+1, j)/2**j
                    if r >= j else np.zeros_like(x))
        for s, tensor in components:
            if r < s:
                continue
            # f = (1-x^2)^(s/2) P_r^(s), normalized in unweighted dx.
            log1 = -s*x/rho2
            log2 = -s*(1+x*x)/rho2**2
            a, b, c = d(s), d(s+1), d(s+2)
            norm2 = (tensor*tensor).sum() * 2*poch(r-s+1, 2*s)/(2*r+1)
            jets = np.array([a, b+log1*a, c+2*log1*b+(log1**2+log2)*a])
            data.append((jets*rho2**(s/2)/np.sqrt(norm2))[:, :, None, None]*tensor)
    return x, weights, np.stack(data, axis=2)


def evaluate(profile, cut, nq):
    """Evaluate (22) directly, using the horizon equation for Ricci."""
    x, weights, (y, yp, ypp) = basis(cut, nq)
    G, P, B = [profile[k] for k in ('G','P','B')]
    g, p = G(x), P(x)
    gp, gpp, pp = G.deriv()(x), G.deriv(2)(x), P.deriv()(x)
    a = (1-x*x)*B(x)/g
    ap = ((1-x*x)*B.deriv()(x) - 2*x*B(x) - a*gp)/g
    assert np.min(a)>0 and np.min(g)>0 and np.min(p)>0
    f = np.sqrt(a)
    v = f * pp/(2*p)
    u = ap/(2*f) - v
    w = np.sqrt(profile['K'])/(g*p)
    wp = -w*(gp/g+pp/p)
    om = [skew(0, 0, -w/2), skew(u, w/2, 0), skew(w/2, v, 0)]
    om1p = skew(0, 0, -wp/2)
    zero = np.zeros_like(x)
    h1, h3 = -f * gp/g, np.sqrt(p)/g
    h = np.stack([h1, zero, h3], axis=-1)[:, None, :, None]
    e1h = np.stack([-ap*gp/(2*g)-a*(gpp/g-(gp/g)**2), zero,
                    f*h3*(pp/(2*p)-gp/g)], axis=-1)[:, None, :, None]
    grad_h = np.concatenate([m @ h for m in om], axis=3)
    grad_h[:, :, :, 0:1] += e1h
    grad_h = transpose(grad_h)
    ric = h @ transpose(h)/2 - sym(grad_h) - np.eye(3)
    R = np.trace(ric, axis1=-2, axis2=-1)[..., None, None]
    ry = sym(ric @ y)
    riem = (ric*y).sum(axis=(-1,-2), keepdims=True)*np.eye(3) - 2*ry + R*y/2

    dy = [comm(m, y) for m in om]
    lap = (scalar(a)*ypp + scalar(ap)*yp
           + scalar(f)*(2*comm(om[0],yp)+comm(om1p,y))
           + sum(comm(m,t) for m,t in zip(om,dy))
           + scalar(u+v)*dy[0])
    dy[0] += scalar(f)*yp
    div = sum(t[:, :, :, i:i+1] for i,t in enumerate(dy))
    dkh = transpose(np.concatenate([t @ h for t in dy], axis=3))
    ly = (-lap/2 + ry - riem
          + 1.5*(scalar(h1)*dy[0]+scalar(h3)*dy[2])
          + sym(h @ transpose(div)-dkh + (grad_h-transpose(grad_h)) @ y)
          - scalar(h1**2+h3**2)*y/2)
    assert np.abs(np.trace(ly, axis1=-1, axis2=-2)).max() < 1.e-8

    # Identity used in the scalar potential reduction.
    defect = a*gpp+ap*gp - (p/g - 2 + 2*g)
    return y, ly, g, weights, np.max(np.abs(defect))


def flatten(y):
    return y.swapaxes(0,1).reshape(y.shape[1], -1)


def solve(profile, cut=20, nq=72, count=10):
    """Return both spectra, a symmetry check, and strong residuals."""
    y, ly, g, w, defect = evaluate(profile, cut, nq)
    b = flatten(y)
    b2, b3 = [flatten(y*scalar(w*g**i)) for i in (2,3)]
    H = dgemm(1, b3, flatten(ly), trans_b=True)
    asym = np.max(np.abs(H-H.T))/np.max(np.abs(H))
    M = [dgemm(1, bi, b, trans_b=True) for bi in (b2,b3)]
    # Evaluate strong equations at a separate grid.
    z, lz, g2, w2, _ = evaluate(profile, cut, nq+13)
    out = {}
    for label, mass, p in zip(('DR','LL'), M, (2,3)):
        e, V = eigh(sym(H), sym(mass), subset_by_index=(0, count-1))
        action = (dgemm(1, V.T, flatten(lz))).reshape(count, len(g2), 9)
        mode = (dgemm(1, V.T, flatten(z))).reshape(count, len(g2), 9)
        residual = action - e[:,None,None]*mode
        if label=='DR':
            residual = 2*g2[None,:,None]*action - 2*e[:,None,None]*mode
            e = 2+2*e
        norm = np.sqrt((residual**2 * (w2*g2**p)[None,:,None]).sum(axis=(1,2)))
        out[label] = e, norm
    return out, asym, defect


def homogeneous(m, cut):
    """Independent Berger harmonic blocks from ../physics_transverse.py."""
    X = m/(1-3*m)
    t = 1+2*X
    H, b = np.sqrt(2*t), np.sqrt(t+1)
    roots = []
    for r in range(cut+1):
        l = r*(r+1)
        v = l-2
        M = np.array([[(l+t+3)/2, -H*l, b*l, 0, 0],
                      [-3*H/4, (l+2)/2, 0, -H*v/4, b*v/4],
                      [3*b/4, 0, (l+2)/2, -b*v/4, -H*v/4],
                      [0, -H, -b, (l-3*t-1)/2, 0],
                      [0, b, -H, 0, (l-3*t-1)/2]])
        k = [1,3,5][min(r,2)]
        roots.extend(np.linalg.eigvals(M[:k,:k])/X)
    roots = np.sort(np.real_if_close(roots))
    assert np.isrealobj(roots)
    return {'LL':roots, 'DR':2+2*m*roots}


def run():
    """Convergence, analytic controls and spin-matched comparisons."""
    rows = []
    profiles = json.loads((HERE/'profiles.json').read_text())
    cases = [(name, 'profiles.json', (16,24,36)) for name in sorted(profiles)]
    for file,names in [('audit_profiles.json', ('n1_-5.63180_N64','n1_-5.63182_N64','n1_-6_N64')),
                       ('fourier_profiles.json', ('n0_s0.09096_N80','n0_s0.09097_N80','n0_s0.12_N80','n1_4_N80'))]:
        cases.extend((name,file,(24,36,48)) for name in names)
    for name,file,cuts in cases:
        p = load(name,HERE/file)
        for kind, bg in [('profile',p), ('spin_match',kerr(p['m'],p['z']))]:
            if p['tau']==0 and kind=='spin_match':
                continue
            tests = [solve(bg,r,2*r+16) for r in cuts]
            (lo,_,_), (mid,_,_), (hi,asym,defect) = tests
            assert asym < 2.e-11 and defect < 1.e-10
            for label in ('DR','LL'):
                eig, residual = hi[label]
                change = max(abs(eig-mid[label][0]))
                assert np.all(np.isfinite(eig)) and change < 1.e-8
                if p['tau']==0:
                    reference = homogeneous(p['m'],36)[label][:len(eig)]
                    assert max(abs(eig-reference)) < 3.e-11
                rows.append([name, kind, label, *cuts, *eig,
                             max(abs(lo[label][0]-eig)), change,
                             max(residual), asym, defect])
    keys = ['case','geometry','operator','cut_lo','cut_mid','cut_hi']+[f'eig_{j}' for j in range(1,11)]
    keys += ['max_dlo_hi','max_dmid_hi','max_residual','raw_skew','warp_defect']
    with (HERE/'transverse.csv').open('w') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(keys)
        writer.writerows(rows)
    print('Absolute maxima of convergence and diagnostic columns')
    for label in ('DR','LL'):
        print(label, np.max([r[-5:] for r in rows if r[2]==label], axis=0))


if __name__=='__main__':
    run()
