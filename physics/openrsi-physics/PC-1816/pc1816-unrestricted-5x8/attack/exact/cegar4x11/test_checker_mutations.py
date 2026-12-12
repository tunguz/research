#!/usr/bin/env python3
"""Negative controls for both certificate checkers (B1's check_certificates.py and B2's
check_comb_independent.py): random single mutations of the 25 B2 certificates must be rejected.

Mutations (one per trial): shift an exponent (m or k) of a derived fact by +-1; replace a vertex
of a derived fact by another vertex; turn an edge fact into a non-edge pair; repoint the
contradiction to another fact.  A mutation that happens to give a still-valid derivation would be
accepted by a correct checker, so accepted mutants are listed for inspection (none expected for
exponent shifts).

usage: test_checker_mutations.py STATE_JSON CERT_DIR [--trials 400]
"""
import copy
import json
import os
import random
import sys

import b2util as U
import check_certificates as CK
import check_comb_independent as CI


def main():
    st = json.load(open(sys.argv[1]))
    cdir = sys.argv[2]
    trials = int(sys.argv[sys.argv.index('--trials') + 1]) if '--trials' in sys.argv else 400
    rng = random.Random(2026)
    certs = [json.load(open(os.path.join(cdir, i['cert_file']))) for i in st['core_info']]
    cores = st['cores']
    P = st['P']
    verts = [(x, i) for x in range(P) for i in range(3)]
    stats = {}
    accepted = []
    for t in range(trials):
        k = rng.randrange(len(certs))
        c = copy.deepcopy(certs[k])
        derived = [f for f in c['facts'] if f['rule'] not in ('setting', 'edge')]
        edgef = [f for f in c['facts'] if f['rule'] == 'edge']
        kind = rng.choice(['exponent', 'vertex', 'edge', 'contradiction'])
        if kind == 'exponent' and derived:
            f = rng.choice(derived)
            key = 'm' if f['type'] == 'REL' else 'k'
            f[key] += rng.choice([-1, 1])
        elif kind == 'vertex' and derived:
            f = rng.choice(derived)
            key = rng.choice(['a', 'b'])
            f[key] = list(rng.choice([v for v in verts if tuple(v) != tuple(f[key])]))
        elif kind == 'edge' and edgef:
            f = rng.choice(edgef)
            E = {frozenset((tuple(u), tuple(v))) for u, v in c['edges']}
            non = [(u, v) for u in verts for v in verts if u[0] != v[0] and frozenset((u, v)) not in E]
            u, v = rng.choice(non)
            f['a'], f['b'] = list(u), list(v)
        else:
            kind = 'contradiction'
            ids = [f['id'] for f in c['facts']]
            cc = c['contradiction']
            if cc['rule'] == 'self_orthogonal':
                cc['fact'] = rng.choice([i for i in ids if i != cc['fact']])
            else:
                cc['rel'] = rng.choice([i for i in ids if i != cc['rel']])
        r1 = r2 = 'rejected'
        try:
            CK.check_certificate(c, {st['tag']: cores})
            r1 = 'accepted'
        except Exception:
            pass
        try:
            CI.check(c, {frozenset((tuple(u), tuple(v))) for u, v in cores[k]}, P)
            r2 = 'accepted'
        except Exception:
            pass
        stats.setdefault(kind, {'trials': 0, 'B1_rejected': 0, 'B2_rejected': 0})
        stats[kind]['trials'] += 1
        stats[kind]['B1_rejected'] += r1 == 'rejected'
        stats[kind]['B2_rejected'] += r2 == 'rejected'
        if r1 == 'accepted' or r2 == 'accepted':
            accepted.append({'trial': t, 'core': k, 'kind': kind, 'B1': r1, 'B2': r2})
    print(json.dumps({'stats': stats, 'accepted_mutants': accepted}, indent=1))


if __name__ == '__main__':
    main()
