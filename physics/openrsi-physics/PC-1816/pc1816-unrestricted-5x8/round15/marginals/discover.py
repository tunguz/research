#!/usr/bin/env python3
"""Find word cuts at exposed points of a full eight-dimensional marginal polytope."""
import argparse
from itertools import product, combinations
import json
from pathlib import Path

import clarabel
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
# This file has the same basename as the round-fourteen discovery program.
from importlib.util import spec_from_file_location, module_from_spec
spec = spec_from_file_location("word_geometry", HERE.parents[1] / "round14/words/discover.py")
geom = module_from_spec(spec)
spec.loader.exec_module(geom)

T = [9/25, 11/50, 8/25, 1/32]
WORDS = np.array(list(product(range(3), repeat=6)), dtype=int)
SLOTS = WORDS + 3*np.arange(6)
PAIRS = tuple(combinations(range(3), 2))
CENTRE = np.r_[1/3, 1/3, np.zeros(6)]
OBJECTIVES = np.r_[np.eye(8), [[-1, -1, 0, 0, 0, 0, 0, 0]]]


def packed(h):
    return np.r_[np.diag(h).real, [x for i,j in PAIRS for x in (h[i,j].real,h[i,j].imag)]]


def affine(h):
    return np.c_[h[:, :2] - h[:, 2:3], 2*h[:, 3:]], h[:, 2]


def full_state(x):
    return np.r_[x[:2], 1-sum(x[:2]), 2*x[2:]]


def solver_bank(planes):
    # The real four-vector (a+b,a-b,2Re z,2Im z) is Lorentz positive
    # exactly when the compression [[a,z],[z*,b]] is positive semidefinite.
    basis = np.array([geom.herm(h) for h in np.eye(9)])
    q = planes[None].conj() @ basis[:,None] @ planes.transpose(0,2,1)[None]
    a,b = q[:,:,0,0].real,q[:,:,1,1].real
    maps = np.stack([a+b,a-b,2*q[:,:,0,1].real,2*q[:,:,0,1].imag], axis=0).transpose(2,0,1)
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    settings.tol_gap_abs = settings.tol_gap_rel = settings.tol_feas = 2.e-8
    fixed = sparse.csc_matrix((9,9))
    cones = [clarabel.SecondOrderConeT(4) for _ in range(6)] + [clarabel.SecondOrderConeT(10)]
    rhs = np.zeros(34)
    rhs[24] = 1
    cap = np.vstack([np.zeros(9), np.eye(9)])
    return [clarabel.DefaultSolver(fixed, full_state(CENTRE),
             sparse.csc_matrix(-np.vstack([maps[s].reshape(-1,9),cap])), rhs,cones,settings)
            for s in SLOTS]


def rounded_cut(planes,h):
    # Maximize the weakest compression over all choices of one slot per basis.
    h = h / np.linalg.norm(h)
    m = planes.conj() @ geom.herm(h) @ planes.transpose(0,2,1)
    e = np.linalg.eigvalsh(m)[:,0].reshape(6,3)
    w = e.argmax(axis=1)
    h[:3] += -e.max(axis=1).min() + 1.e-6
    return w.tolist(), np.rint(h*10**8).astype(int).tolist()


def bounds(cuts):
    a,b = affine(np.array([c[1] for c in cuts],float)/1e8)
    extrema = []
    for c in OBJECTIVES:
        for sign in (1,-1):
            lp = linprog(sign*c,A_ub=-a,b_ub=b,bounds=[(0,1)]*2+[(-.5,.5)]*6)
            assert lp.success
            extrema.append(lp.x)
    return np.array(extrema)


def save(cuts, path):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(dict(cuts=cuts),separators=(',',':'))+'\n')
    tmp.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='destination for the cut pool')
    parser.add_argument('--rounds', type=int, default=6)
    args = parser.parse_args()
    _,planes,_ = geom.setup(T,1)
    solvers = solver_bank(planes)
    cuts = []
    # Simultaneous rotations of all six settings preserve the all-word marginal region.
    z = np.exp(2j*np.pi*np.arange(3)/5)
    seen = {tuple(h) for w,h in cuts}
    for k in range(args.rounds):
        tests = bounds(cuts) if cuts else [CENTRE + d*0.2 for c in OBJECTIVES for d in (c,-c)]
        before = len(cuts)
        for x in tests:
            g = full_state(x)
            hits = []
            for i,sol in enumerate(solvers):
                sol.update(q=g)
                result = sol.solve()
                if result.obj_val < -0.00001:
                    hits.append((result.obj_val,i,np.array(result.x)))
            # Distinct words often supply comparable independent supporting planes.
            for _,_,h in sorted(hits,key=lambda s:s[0])[:6]:
                m = geom.herm(h)
                for l in range(5):
                    phase = z**l
                    w,hh = rounded_cut(planes,packed(phase[:,None]*m*phase.conj()[None,:]))
                    if tuple(hh) not in seen:
                        seen.add(tuple(hh))
                        cuts.append([w,hh])
        save(cuts,args.output)
        xx = bounds(cuts)
        vals = [(c@xx[2*j],c@xx[2*j+1]) for j,c in enumerate(OBJECTIVES)]
        print(k,len(cuts),'ranges',np.round(vals,5).tolist(),flush=True)
        if before == len(cuts):
            break


if __name__ == '__main__':
    main()
