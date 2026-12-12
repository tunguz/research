#!/usr/bin/env python3
"""Tabulate HOW each checker rejects the c3_mutations.py mutants (same generator and seed): a proper
rejection (B1: Fail, B2: Bad, C3: Reject) versus an incidental exception (KeyError, IndexError, ...)."""
import collections, json, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import c3_mutations as M
st = json.load(open(sys.argv[1])); cdir = sys.argv[2]; trials = int(sys.argv[3]); seed = int(sys.argv[4])
P = st['P']; certs = [json.load(open(os.path.join(cdir, i['cert_file']))) for i in st['core_info']]
rng = random.Random(seed); tab = {nm: collections.Counter() for nm in ('B1', 'B2', 'C3')}
for t in range(trials):
    kind = M.KINDS[t % len(M.KINDS)]; k = rng.randrange(len(certs)); c = M.mutate(rng, certs[k], P, kind)
    if c is None or c == certs[k]:
        continue
    v = M.verdicts(c, k, st, P)
    for nm in tab:
        tab[nm][v[nm]] += 1
print(json.dumps({nm: dict(cn) for nm, cn in tab.items()}, indent=1))
