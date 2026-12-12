#!/usr/bin/env python3
"""Mutation test of indep_check.check_cert: random single corruptions of real certificates must be
rejected (unless the corruption is semantically harmless, which is reported separately).
usage: mutate_check.py OUT.json [n_mutants]"""
import copy
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as IC  # noqa: E402

CERTDIR = IC.CO + '/lib/P5_certs_v2'


def main():
    out = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    rng = random.Random(20261207)
    files = sorted(f for f in os.listdir(CERTDIR) if f.endswith('.json'))
    certs = [json.load(open(os.path.join(CERTDIR, f))) for f in files]
    stats = {}
    accepted_examples = []
    for t in range(n):
        c0 = rng.choice(certs)
        c = copy.deepcopy(c0)
        kind = rng.choice(['drop_edge', 'drop_N', 'exp_rel', 'exp_prop', 'perp_vertex', 'contra_ref',
                           'transfer_vertex', 'drop_fact'])
        facts = c['facts']
        try:
            if kind == 'drop_edge':
                # drop a premise edge that some 'edge' fact uses
                used = [f for f in facts if f['rule'] == 'edge']
                f = rng.choice(used)
                c['edges'] = [e for e in c['edges'] if sorted(map(tuple, e)) != sorted([tuple(f['a']), tuple(f['b'])])]
            elif kind == 'drop_N':
                if not c['noncoincidences']:
                    continue
                c['noncoincidences'].pop(rng.randrange(len(c['noncoincidences'])))
            elif kind == 'exp_rel':
                cand = [f for f in facts if f['type'] == 'REL' and f['rule'] == 'transfer']
                if not cand:
                    continue
                f = rng.choice(cand)
                f['m'] += rng.choice([-1, 1])
            elif kind == 'exp_prop':
                cand = [f for f in facts if f['type'] == 'PROP' and f['rule'] == 'perp']
                f = rng.choice(cand)
                f['k'] += rng.choice([-1, 1])
            elif kind == 'perp_vertex':
                cand = [f for f in facts if f['type'] == 'PROP' and f['rule'] == 'perp']
                f = rng.choice(cand)
                f['b'] = [rng.randrange(5), rng.randrange(3)]
            elif kind == 'transfer_vertex':
                cand = [f for f in facts if f['rule'] == 'transfer']
                if not cand:
                    continue
                f = rng.choice(cand)
                f['b'] = [rng.randrange(5), rng.randrange(3)]
            elif kind == 'contra_ref':
                cc = c['contradiction']
                ids = [f['id'] for f in facts]
                key = 'fact' if 'fact' in cc else rng.choice(['prop', 'rel'])
                cc[key] = rng.choice(ids)
            elif kind == 'drop_fact':
                i = rng.randrange(len(facts))
                facts.pop(i)
        except IndexError:
            continue
        if c == c0:
            continue
        try:
            IC.check_cert(c)
            res = 'accepted'
        except (IC.Fail, KeyError, TypeError, ValueError, IndexError):
            res = 'rejected'
        stats.setdefault(kind, {'accepted': 0, 'rejected': 0})[res] += 1
        if res == 'accepted' and len(accepted_examples) < 30:
            accepted_examples.append({'kind': kind, 'source': c0['source']})
    json.dump({'stats': stats, 'accepted_examples': accepted_examples}, open(out, 'w'), indent=1)
    print(json.dumps(stats, indent=1))


if __name__ == '__main__':
    main()
