#!/usr/bin/env python3
"""Exact realizations with fully coincident rays.

If every Alice setting is the standard basis (outcome i of setting x mapped to basis vector c(x,i),
c(x,.) a permutation) and K is diagonal PD (e.g. K = I), then (S) holds exactly and an edge u~v holds
iff c(u) != c(v).  So a 'permutation colouring' of a core is an exact realization in which rays
coincide across settings.
  * For a core certified WITHOUT the distinct-ray assumption such a colouring must not exist
    (it would contradict the certificate)  -> soundness cross-check.
  * For a core whose certificate uses the distinct-ray assumption, a colouring proves the assumption
    is genuinely necessary for that core.
usage: coloring_test.py CORES_JSON P CERT_DIR TAG
"""
import itertools
import json
import os
import sys

cores = json.load(open(sys.argv[1]))['cores']
P = int(sys.argv[2])
cert_dir, tag = sys.argv[3], sys.argv[4]
perms = list(itertools.permutations(range(3)))
res = {}
for k, core in enumerate(cores):
    found = None
    for assign in itertools.product(perms, repeat=P):
        if all(assign[u[0]][u[1]] != assign[v[0]][v[1]] for u, v in core):
            found = assign
            break
    fn = os.path.join(cert_dir, f'{tag}_core{k:03d}.json')
    cert = json.load(open(fn)) if os.path.exists(fn) else None
    status = 'none' if cert is None else ('distinct' if cert['assumptions'].get('distinct_rays') else 'free')
    res[k] = (status, found)
free_col = [k for k, (s, f) in res.items() if s == 'free' and f is not None]
dist_col = [k for k, (s, f) in res.items() if s == 'distinct' and f is not None]
dist_nocol = [k for k, (s, f) in res.items() if s == 'distinct' and f is None]
uncert_col = [k for k, (s, f) in res.items() if s == 'none' and f is not None]
print(json.dumps({'cores': len(cores),
                  'assumption_free_certified_with_colouring (must be empty)': free_col,
                  'distinct_ray_certified_with_colouring (assumption necessary)': dist_col,
                  'distinct_ray_certified_without_colouring': dist_nocol,
                  'uncertified_with_colouring': uncert_col,
                  'colourings_for_distinct': {k: res[k][1] for k in dist_col}}, indent=1))
