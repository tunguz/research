#!/usr/bin/env python3
"""Propose integer Hermitian separators for all fixed-Cabello private-word cones."""
import argparse
from itertools import combinations
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from check_dual import Geometry
from check_private_bound import all_intersections, private_mask


def unit_vector(ray):
    vec = np.array([a + 1j*np.sqrt(3)*b for a,b in ray])
    return vec / np.linalg.norm(vec)


def features(x):
    # f(x) . h = x* H(h) x in the nine real coordinates used by the exact checker.
    terms = list(abs(x)**2)
    for i,j in combinations(range(3),2):
        z = x[i].conj()*x[j]
        terms.extend((2*z.real, -2*np.sqrt(3)*z.imag))
    return np.array(terms)


def as_matrix(h):
    H = np.diag(np.array(h[:3],dtype=complex))
    for k,(i,j) in enumerate(combinations(range(3),2)):
        H[i,j] = h[3+2*k] + 1j*np.sqrt(3)*h[4+2*k]
        H[j,i] = H[i,j].conjugate()
    return H


def split_bits(masks):
    word = (1<<64)-1
    return (np.array([s & word for s in masks],dtype=np.uint64),
            np.array([s >> 64 for s in masks],dtype=np.uint64))


class Targets:
    def __init__(self, closures, masks):
        # Two uint64s per target record its eligible generator cone indices.
        words = sorted(closures,key=lambda s:(s.bit_count(),s))
        low,high = split_bits(words)
        self.low = np.zeros(len(words),dtype=np.uint64)
        self.high = self.low.copy()
        for j,mask in enumerate(masks):
            m,n = split_bits([mask])
            present = (low & m[0] == low) & (high & n[0] == high)
            bit = np.uint64(1) << np.uint64(j % 64)
            if j < 64:
                self.low |= bit * present
            else:
                self.high |= bit * present
        self.generator_count = len(masks)

    def exclude(self, accepted):
        """Remove targets whose eligible generator list lies in this H's positive cones."""
        bits = sum(1 << int(i) for i in np.flatnonzero(accepted))
        g,h = split_bits([bits])
        keep = (self.low & ~g[0] != 0) | (self.high & ~h[0] != 0)
        old = len(self.low)
        self.low = self.low[keep]
        self.high = self.high[keep]
        return old-len(self.low)

    def first(self):
        eligible = int(self.low[0]) | int(self.high[0]) << 64
        return [j for j in range(self.generator_count) if eligible >> j & 1]


class Finder:
    def __init__(self,g):
        self.line = np.array([features(unit_vector(r)) for r in g.special])
        self.planes = [np.array([unit_vector(u),unit_vector(v)]).T for u,v in g.planes]

    def positive(self,h):
        H = as_matrix(h)
        planes = [np.linalg.eigvalsh(B.conj().T @ H @ B)[0] > 1e-9 for B in self.planes]
        return np.r_[self.line @ h > 1e-9, planes]

    def separate(self, active):
        # Maximize margin with bounded coefficients and zero trace. Grow a
        # linear relaxation by adding negative eigenvectors of plane compressions.
        cutoff = len(self.line)
        rays = [j for j in active if j < cutoff]
        planes = [j-cutoff for j in active if j >= cutoff]
        conditions = [self.line[j] for j in rays]
        for j in planes:
            B = self.planes[j]
            axes = ([1,0],[0,1],np.array([1,1])/np.sqrt(2),np.array([1,1j])/np.sqrt(2))
            conditions.extend(features(B @ x) for x in axes)
        for _ in range(40):
            inequalities = np.c_[-np.array(conditions),np.ones(len(conditions))]
            result = linprog([0]*9+[-1],A_ub=inequalities,b_ub=np.zeros(len(conditions)),
                             A_eq=[[1,1,1,0,0,0,0,0,0,0]],b_eq=[0],
                             bounds=[(-1,1)]*9+[(0,10)],method='highs')
            if not result.success or result.x[-1]<1e-8:
                break
            h = result.x[:9]
            H = as_matrix(h)
            cuts = []
            for j in planes:
                B = self.planes[j]
                ev,U = np.linalg.eigh(B.conj().T @ H @ B)
                if ev[0] < result.x[-1]*0.3:
                    cuts.append(features(B @ U[:,0]))
            if cuts:
                conditions.extend(cuts)
                continue
            integer = np.rint(100000*h).astype(int)
            integer[2] = -1-integer[0]-integer[1]
            if all(self.positive(integer)[active]):
                return integer
            break
        raise ValueError(f'numerical separation unresolved for generator indices {active}')


def main():
    root=Path(__file__).resolve().parents[1]
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output',type=Path,help='new JSON file for proposed duals')
    parser.add_argument('--projective',type=Path,default=root/'projective')
    args=parser.parse_args()
    if args.output.exists():
        parser.error('choose a new output filename')
    g = Geometry(args.projective,args.projective/'control-game.json')
    masks = [private_mask(m,g.private_words) for m in g.special_masks+g.plane_masks]
    closures = all_intersections(masks,len(g.private_words),9)
    finder = Finder(g)
    targets = Targets(closures,masks)
    print(f'{len(closures)} targets',flush=True)
    duals = []
    rng = np.random.default_rng(2)
    for _ in range(2500):
        h = rng.integers(-100,101,size=9)
        h[2] = -h[0]-h[1]-1
        if targets.exclude(finder.positive(h)):
            duals.append(list(map(int,h)))
    print(f'{len(targets.low)} targets remaining after deterministic random pool',flush=True)
    while len(targets.low):
        h = finder.separate(targets.first())
        if targets.exclude(finder.positive(h))<1:
            raise ArithmeticError('trial separator made no progress')
        duals.append(list(map(int,h)))
    with args.output.open('x') as f:
        json.dump(duals,f)
    print(f'Proposed {len(duals)} separators. Run check_private_bound.py --duals on the saved file.')


if __name__=='__main__':
    main()
