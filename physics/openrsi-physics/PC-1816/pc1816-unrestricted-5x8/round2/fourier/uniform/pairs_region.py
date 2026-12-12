#!/usr/bin/env python3
"""Pairwise joint excludability over the polytope W' (numerical).
Usage: pairs_region.py PAIRS.json CUTS.json OUT.json"""
import json, sys, time
import numpy as np
from geom import Geometry
from oracle import RegionOracle, hmat
if __name__ == '__main__':
    g = Geometry()
    pairs = json.load(open(sys.argv[1]))
    d = json.load(open(sys.argv[2]))
    Hs = [hmat(c['H']) for c in d['cuts']]
    ro = RegionOracle(g, Hs)
    out = []
    t = time.time()
    for a, b in pairs:
        m, G = ro.margin(g.elig[a] & g.elig[b])
        out.append([a, b, m])
    json.dump(out, open(sys.argv[3], 'w'))
    print('done %d pairs %.1fs, incompatible over W\': %d' % (len(out), time.time() - t, sum(1 for x in out if x[2] < -1e-7)))
