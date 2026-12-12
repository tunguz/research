#!/usr/bin/env python3
"""Load followup/check_metric_power_cores.py and expose its fact tables.

The source is read from disk and only its three return statements inside
find_obstruction are rewritten so that the fact dictionaries are returned
along with the verdict.  The deduction code itself is executed unchanged.
"""
from pathlib import Path

SRC = Path(__file__).resolve().parents[4] / 'followup' / 'check_metric_power_cores.py'


def load():
    src = SRC.read_text()
    reps = [
        ('return {"rule": "positivity", "a": a, "b": b, "m": m, "k": k}',
         'return ({"rule": "positivity", "a": a, "b": b, "m": m, "k": k}, orthogonal, parallel)'),
        ('return {"rule": "distinct_rays", "a": a, "b": b}',
         'return ({"rule": "distinct_rays", "a": a, "b": b}, orthogonal, parallel)'),
        ('            return None\n', '            return (None, orthogonal, parallel)\n'),
    ]
    for old, new in reps:
        assert src.count(old) == 1, old
        src = src.replace(old, new)
    ns = {'__name__': 'astra_patched_module'}
    exec(compile(src, str(SRC), 'exec'), ns)
    return ns['find_obstruction']


def astra_facts(find_obstruction, P, edges, L=4, distinct=True):
    conflict, orth, par = find_obstruction(P, edges, L, distinct)
    facts = set()
    for (a, b), ms in orth.items():
        for m in ms:
            facts.add(('O', tuple(a), tuple(b), m))
    for (a, b), ks in par.items():
        for k in ks:
            facts.add(('P', tuple(a), tuple(b), k))
    return conflict, facts
