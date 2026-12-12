#!/usr/bin/env python3
"""Shared helpers for track B2 (exact-only CEGAR, 4x11 steered-basis model).

Imports the archived tools read-only:
  nonmax/graph_sat.py, symbreak.py, cegar.py (minimize, images, compress, canon),
  nonmax/real3.py (numerical realizer; SMAX raised to 7 in every worker),
  nonmax/realize.py (complete, check_game),
  attack/exact/certify/exact_engine.py (track B1 exact engine: certify, certify_combinatorial),
  attack/exact/certify/check_certificates.py (track B1 standalone exact checker),
  attack/state/cores/region_real.py (region-restricted realizer, if present).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))      # pc1816-unrestricted-5x8
NONMAX = os.path.join(ROOT, 'nonmax')
CERTIFY = os.path.join(ROOT, 'attack', 'exact', 'certify')
REGION = os.path.join(ROOT, 'attack', 'state', 'cores')
FOLLOWUP = os.path.join(ROOT, 'followup')
for p in (REGION, CERTIFY, NONMAX, HERE):
    if p not in sys.path:
        sys.path.insert(0, p)

SMAX_NUM = 7.0


def init_worker(smax=SMAX_NUM):
    """Pool initializer: make sure paths exist and raise real3.SMAX in the worker."""
    for p in (REGION, CERTIFY, NONMAX, HERE):
        if p not in sys.path:
            sys.path.insert(0, p)
    import real3
    real3.SMAX = float(smax)


def set_parent_smax(smax=SMAX_NUM):
    import real3
    real3.SMAX = float(smax)


def canon_edges(edges):
    out = []
    for u, v in edges:
        u, v = tuple(u), tuple(v)
        out.append((u, v) if u < v else (v, u))
    return sorted(set(out))


def edges_json(edges):
    return [[list(u), list(v)] for u, v in edges]


def edges_from_json(lst):
    return canon_edges([(tuple(u), tuple(v)) for u, v in lst])


def nparts(edges):
    return len({w[0] for e in edges for w in e})
