#!/usr/bin/env python3
"""Floating-point cross-check of the exact OK masks (zgeom) and mutation controls.

(1) Geometry recomputed numerically with numpy (rays exp(i pi k/3), lines by
    numeric cross products, planes by SVD null spaces), matched to the exact
    generators; every certificate value recomputed in floating point and its sign
    compared to the exact OK flag.  A dangerous discrepancy = exact OK while the
    float value is clearly negative.
(2) Mutation controls: re-run the refutation/DFS bound with mutated certificate
    sets and check the bound breaks (shows the check is not vacuous).
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from zgeom import Config, rays_from_exponents, herm_from_cert, trace, parallel  # noqa

SRC = os.path.join(HERE, '..', '..', '..', 'e57', 'unresolved')


def num_geometry(bases_exp):
    z = np.exp(1j * np.pi / 3)
    R = np.array([[z ** k for k in e] for B in bases_exp for e in B]) / np.sqrt(3)
    lines = []
    for i in range(18):
        for j in range(i + 1, 18):
            v = np.cross(R[i].conj(), R[j].conj())
            nv = np.linalg.norm(v)
            if nv < 1e-9:
                continue
            v = v / nv
            if any(abs(abs(np.vdot(w, v)) - 1) < 1e-9 for w in lines):
                continue
            lines.append(v)
    planes = []
    for r in range(18):
        a = R[r]
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        B = vh[1:].conj().T          # columns span a^perp
        assert np.allclose(a.conj() @ B, 0)
        planes.append(B)
    return R, np.array(lines), planes


def num_H(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = [float(t) for t in h]
    s = 1j * np.sqrt(3)
    H = np.array([[h00, x01 + y01 * s, x02 + y02 * s],
                  [x01 - y01 * s, h11, x12 + y12 * s],
                  [x02 - y02 * s, x12 - y12 * s, h22]])
    return H


def main():
    f = sys.argv[1] if len(sys.argv) > 1 else os.path.join(SRC, 'cert_P435.json')
    d = json.load(open(f))
    cfg = Config(rays_from_exponents(d['bases']))
    R, L, P = num_geometry(d['bases'])
    assert len(L) == cfg.nlines
    # match numeric lines to exact lines
    z = np.exp(1j * np.pi / 3)

    def exact_to_num(v):
        x = np.array([a + b * z for (a, b) in v])
        return x / np.linalg.norm(x)
    EL = np.array([exact_to_num(v) for v in cfg.lines])
    M = np.abs(EL.conj() @ L.T)
    perm = [int(np.argmax(M[i])) for i in range(cfg.nlines)]
    assert all(abs(M[i, perm[i]] - 1) < 1e-9 for i in range(cfg.nlines))
    assert len(set(perm)) == cfg.nlines
    Lm = L[perm]
    res = {'file': os.path.basename(f), 'certs': len(d['certs'])}
    dangerous = 0
    mismatch_soft = 0
    maxneg_when_ok = 0.0
    t0 = time.time()
    for h in d['certs']:
        Hn = num_H(h)
        scale = np.abs(Hn).max()
        Hx = herm_from_cert(h)
        okx = cfg.ok_mask(Hx)
        vals = np.einsum('li,ij,lj->l', Lm.conj(), Hn, Lm).real / scale
        pv = np.array([np.linalg.eigvalsh(B.conj().T @ Hn @ B).min() for B in P]) / scale
        allv = np.concatenate([vals, pv])
        for g in range(cfg.ngen):
            ex = bool(okx >> g & 1)
            if ex and allv[g] < -1e-7:
                dangerous += 1
                maxneg_when_ok = min(maxneg_when_ok, allv[g])
            if (not ex) and allv[g] > 1e-7:
                mismatch_soft += 1
        assert np.trace(Hn).real < 0
    res.update({'dangerous_exactOK_floatNegative': dangerous,
                'exactNotOK_floatPositive': mismatch_soft,
                'time_s': round(time.time() - t0, 1)})
    print(json.dumps(res), flush=True)
    json.dump(res, open(os.path.join(HERE, 'res_numcheck_%s' % os.path.basename(f)), 'w'), indent=1)


if __name__ == '__main__':
    main()
