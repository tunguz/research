#!/usr/bin/env python3
"""Negative controls for my_cert_check.py: every mutant must be rejected."""
import copy, json, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from my_cert_check import check
base = os.path.join(HERE, '..', '..', '..', 'exact', 'cegar4x11')
st = json.load(open(os.path.join(base, 'state_fresh.json')))
rng = random.Random(3)
stats = {'drop_core_edge': [0, 0], 'shift_power': [0, 0], 'swap_vertex': [0, 0], 'flag_distinct': [0, 0]}
for k, info in enumerate(st['core_info']):
    cert = json.load(open(os.path.join(base, 'certificates', info['cert_file'])))
    core = st['cores'][k]
    # 1. drop an edge from the saved core (edge facts must then fail or core mismatch)
    for e in range(len(core)):
        c2 = core[:e] + core[e + 1:]
        stats['drop_core_edge'][0] += 1
        try:
            check(cert, c2)
        except AssertionError:
            stats['drop_core_edge'][1] += 1
    # 2. shift the power of a derived fact
    der = [i for i, f in enumerate(cert['facts']) if f['rule'] not in ('setting', 'edge')]
    for i in der:
        m = copy.deepcopy(cert)
        f = m['facts'][i]
        key = 'm' if f['type'] == 'REL' else 'k'
        f[key] += rng.choice([-1, 1])
        stats['shift_power'][0] += 1
        try:
            check(m, core)
        except AssertionError:
            stats['shift_power'][1] += 1
    # 3. replace a vertex of a derived fact
    for i in der:
        m = copy.deepcopy(cert)
        f = m['facts'][i]
        old = f['a']
        f['a'] = [rng.randrange(4), rng.randrange(3)]
        if f['a'] == old:
            continue
        stats['swap_vertex'][0] += 1
        try:
            check(m, core)
        except AssertionError:
            stats['swap_vertex'][1] += 1
    m = copy.deepcopy(cert); m['assumptions']['distinct_rays'] = True
    stats['flag_distinct'][0] += 1
    try:
        check(m, core)
    except AssertionError:
        stats['flag_distinct'][1] += 1
print(json.dumps({k: {'mutants': v[0], 'rejected': v[1]} for k, v in stats.items()}))
