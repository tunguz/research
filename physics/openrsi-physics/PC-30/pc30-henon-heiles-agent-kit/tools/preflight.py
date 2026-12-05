#!/usr/bin/env python3
"""Audit rational h-set geometry and the symbolic graph before running the flow verifier."""
import argparse
from collections import deque
from fractions import Fraction as Q
import hashlib
from itertools import combinations
import json
from pathlib import Path

BENCHMARK = Q('0.04605276')


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]


def radius(box, axis):
    return abs(dot(box[1], axis)) + abs(dot(box[2], axis))


def normal(v):
    return (-v[1], v[0])


def section_bound(box, energy):
    # A box in (y,py) is contained in its axis-aligned bounding rectangle.
    # For y<1 the only interior stationary point of y²−2y³/3 is its minimum at 0.
    center, u, s = box
    dy, dp = (abs(u[k])+abs(s[k]) for k in range(2))
    a, b = center[0]-dy, center[0]+dy
    max_p = abs(center[1])+dp
    g = lambda y: y*y*(1-2*y/3)
    return b<1 and 2*energy > max_p**2 + max(g(a),g(b))


def disjoint(a, b):
    delta = (a[0][0]-b[0][0], a[0][1]-b[0][1])
    # Cheap coordinate comparisons first, followed by the separating-axis theorem.
    for axis in ((1,0),(0,1),normal(a[1]),normal(a[2]),normal(b[1]),normal(b[2])):
        if abs(dot(delta, axis)) > radius(a, axis) + radius(b, axis):
            return True
    return False


def two_first_returns(nodes, edges):
    # From a branching node count two paths with different first steps which first return
    # to it after lengths a,b. Concatenations are distinct and have entropy >= log(lambda),
    # where lambda^(-a)+lambda^(-b)=1. Reverse BFS supplies shortest return distances.
    outgoing, incoming = ({n:set() for n in nodes} for _ in range(2))
    for a,b in edges:
        outgoing[a].add(b)
        incoming[b].add(a)
    for n in sorted(nodes):
        if len(outgoing[n])<2:
            continue
        dist = {n:0}
        todo = deque([n])
        while todo:
            now = todo.popleft()
            for prev in incoming[now]-dist.keys():
                dist[prev] = dist[now]+1
                todo.append(prev)
        choices = sorted((dist[v]+1, v) for v in outgoing[n] if v in dist)
        if len(choices)>=2:
            return n, choices[0][0], choices[1][0]
    return None


def graph_bound(a, b):
    # Dyadic lower endpoint for lambda. log(x) >= 2(x-1)/(x+1) for x>=1.
    lo, hi = Q(1), Q(2)
    for _ in range(32):
        mid = (lo+hi)/2
        if mid**(-a)+mid**(-b)>=1:
            lo = mid
        else:
            hi = mid
    return 2*(lo-1)/(lo+1)


def pair(value):
    if len(value)!=2 or not all(isinstance(c,str) for c in value):
        raise ValueError('Expected two rational strings per vector')
    return tuple(map(Q,value))


def run(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    if not isinstance(data['E'],str):
        raise ValueError('Expected an exact rational energy string')
    energy = Q(data['E'])
    if not 0<energy<=Q(1,6):
        raise ValueError('Energy outside (0,1/6]')
    boxes = {}
    uncertain = []
    for h in data['hsets']:
        name = h['name']
        if name in boxes:
            raise ValueError(f'Duplicate name {name}')
        box = tuple(pair(h[k]) for k in ('center','u','s'))
        if not dot(normal(box[1]),box[2]):
            raise ValueError(f'Degenerate h-set {name}')
        boxes[name] = box
        if not section_bound(box, energy):
            uncertain.append(name)
    edges = [tuple(e) for e in data['coverings']]
    if len(edges)!=len(set(edges)) or any(len(e)!=2 or not set(e)<=boxes.keys() for e in edges):
        raise ValueError('Duplicate or malformed covering')
    if not 1<=len(boxes)<=200 or not 1<=len(edges)<=2000:
        raise ValueError('Counts exceed the benchmark certificate format')
    for a,b in combinations(boxes,2):
        if not disjoint(boxes[a], boxes[b]):
            raise ValueError(f'Closed h-sets overlap or touch: {a}, {b}')
    witness = two_first_returns(boxes,edges)
    if not witness:
        raise ValueError('Graph contains no recurrent branching')
    n,a,b = witness
    bound = graph_bound(a,b)
    return dict(scope='Exact static geometry and symbolic graph; flow coverings require the official integrator.',
                sha256=hashlib.sha256(raw).hexdigest(),energy=str(energy),strictly_below_target=(energy<BENCHMARK),
                hsets=len(boxes),coverings=len(edges),pairwise_disjoint=True,
                section_box_inconclusive=uncertain,
                graph_witness=dict(branch=n,first_return_lengths=[a,b],
                                   entropy_lower_bound_if_coverings_hold=str(bound),
                                   entropy_lower_decimal_truncated=(bound.numerator*10**9//bound.denominator)/10**9))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    print(json.dumps(run(parser.parse_args().certificate),indent=2))
