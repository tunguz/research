#!/usr/bin/env python3
"""Regenerate cache selection from a complete source tree at the CFSG pin.

Run only when checking or changing the selection. The index records half-open
ranges of line numbers (starting at 0) in the pinned, SHA-256 checked JSONL.
Lean itself verifies that the selection covers its import dependencies.
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import re
import runpy
import textwrap

here = Path(__file__).resolve().parent
config = runpy.run_path(str(here / 'restore-upstream.py'))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('cfsg', type=Path)
args = parser.parse_args()
manifest = config['WORK'] / 'modules.jsonl'
if hashlib.sha256(manifest.read_bytes()).hexdigest() != config['DIGEST']:
    raise SystemExit('Unexpected cache manifest')
roots = config['ROOTS']
todo = [(r, False) for r in roots]
meta = set()
selected = set()
tau = set()
imports = re.compile(rb'^[ \t]*(public[ \t]+)?(meta[ \t]+)?import[ \t]+(?:all[ \t]+)?'
                     rb'((?:CFSG|Certificates|TauCeti)\.[^\s;/]+)', re.M)
while todo:
    name, ir = todo.pop()
    visited = meta if ir else selected
    if name in visited:
        continue
    visited.add(name)
    for public, is_meta, dep in imports.findall((args.cfsg / (name + '.lean')).read_bytes()):
        # Both roots are compiled. Their direct imports and any further
        # public imports are needed. Lean also follows every import under
        # a meta import for interpreter data, regardless of visibility.
        if not ir and not public and name not in roots:
            continue
        if dep.startswith(b'TauCeti.'):
            tau.add(dep.decode())
        else:
            path = dep.decode().replace('.', '/').replace('«', '').replace('»', '')
            if not ir:
                todo.append((path, False))
            if ir or is_meta:
                todo.append((path, True))

print(len(selected), 'data modules and', len(meta - selected), 'additional IR imports', flush=True)
selected |= meta

indices = [i for i, line in enumerate(manifest.read_bytes().splitlines())
           if json.loads(line)[1] in selected]
if len(indices) != len(selected):
    raise SystemExit('Source tree and cache disagree')
ranges = []
for _, group in itertools.groupby(enumerate(indices), key=lambda p: p[1] - p[0]):
    seq = list(group)
    ranges.append(f'{seq[0][1]}-{seq[-1][1]+1}')
config['INDEX'].write_text(textwrap.fill(' '.join(ranges), 100, break_on_hyphens=False) + '\n')
(here / 'upstream-tau.txt').write_text(''.join(f'+{m}:olean\n' for m in sorted(tau)))
print(len(indices), 'cached modules and', len(tau), 'direct TauCeti imports')
