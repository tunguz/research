#!/usr/bin/env python3
"""Replay c3_mutations.py's generator (same seed) and print, for every mutant accepted by C3 in the classes
where C3 and the track checkers disagree or where C3 accepts, the exact changed fact(s), so that the
semantic validity of each accepted mutant can be judged by hand."""
import json, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import c3_mutations as M

def diff(orig, mut):
    out = []
    of = {f['id']: f for f in orig['facts']}
    for f in mut['facts']:
        g = of.get(f['id'])
        if g != f:
            out.append(('fact', f['id'], g, f))
    if orig['contradiction'] != mut['contradiction']:
        out.append(('contradiction', orig['contradiction'], mut['contradiction']))
    return out

st = json.load(open(sys.argv[1])); cdir = sys.argv[2]
trials = int(sys.argv[3]); seed = int(sys.argv[4]); want = set(sys.argv[5].split(','))
P = st['P']
certs = [json.load(open(os.path.join(cdir, i['cert_file']))) for i in st['core_info']]
rng = random.Random(seed)
for t in range(trials):
    kind = M.KINDS[t % len(M.KINDS)]
    k = rng.randrange(len(certs))
    c = M.mutate(rng, certs[k], P, kind)
    if c is None or c == certs[k] or kind not in want:
        continue
    v = M.verdicts(c, k, st, P)
    if v['C3'] == 'accept' or v['B1'] == 'accept' or v['B2'] == 'accept':
        print(t, kind, 'core', k, v)
        for d in diff(certs[k], c):
            print('   ', d)
