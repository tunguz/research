#!/usr/bin/env python3
"""Negative controls for rupcheck: corrupted copies of a track CNF (the track proof must then FAIL)."""
import gzip, json, random, sys
pre, outdir = sys.argv[1], sys.argv[2]
tup = lambda x: tuple(tup(y) for y in x) if isinstance(x, list) else x
name = {int(k): tup(v) for k, v in json.load(gzip.open(pre + '.varmap.json.gz', 'rt')).items()}
hdr, cls = None, []
with gzip.open(pre + '.cnf.gz', 'rt') as f:
    for line in f:
        if line[0] == 'c':
            continue
        if line[0] == 'p':
            hdr = line.split(); continue
        cls.append(line)
def kinds(line):
    return {name.get(abs(int(t)), ('?',))[0] for t in line.split()[:-1]}
ctl = {
  'no_HI_vars': [c for c in cls if not (kinds(c) & {'H', 'I'})],                 # drop hdef, perp, ind
  'no_pole_like_E_or_P_units': None,
  'drop_1pct_random': [c for i, c in enumerate(cls) if random.Random(i).random() > 0.01],
  'no_set_units': [c for c in cls if not (len(c.split()) == 2 and kinds(c) == {'R'})],
}
del ctl['no_pole_like_E_or_P_units']
for k, v in ctl.items():
    with open(f'{outdir}/{k}.cnf', 'w') as f:
        f.write(f'p cnf {hdr[2]} {len(v)}\n'); f.writelines(v)
    print(k, len(cls), '->', len(v))
