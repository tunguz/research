#!/usr/bin/env python3
"""Independent helpers for the C5 verification (own code; reads the track's proof files as data only)."""
import gzip
import json
import os

OUT = os.path.dirname(os.path.abspath(__file__))
TMP = os.path.join(OUT, 'tmp')
TRACK = os.path.abspath(os.path.join(OUT, '..', '..', '..', 'steered', 'exact5x8'))
PROOF = os.path.join(TRACK, 'proof')
PY = '/private/tmp/claude-501/s/047177606681/scratchpad/venv/bin/python'
os.makedirs(TMP, exist_ok=True)


def read_cnf(path):
    out = []
    cur = []
    op = gzip.open if path.endswith('.gz') else open
    with op(path, 'rt') as f:
        for line in f:
            if not line.strip() or line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    out.append(cur)
                    cur = []
                else:
                    cur.append(x)
    assert not cur
    return out


def write_cnf(path, clauses, nv=None):
    if nv is None:
        nv = max((abs(l) for c in clauses for l in c), default=0)
    with gzip.open(path, 'wt') as f:
        f.write(f'p cnf {nv} {len(clauses)}\n')
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')


def tup(x):
    return tuple(tup(y) for y in x) if isinstance(x, list) else x


def load_varmap(name):
    vm = json.load(gzip.open(name + '.varmap.json.gz', 'rt'))
    vm = {int(k): tup(v) for k, v in vm.items()}
    inv = {v: k for k, v in vm.items()}
    return vm, inv


def load(name):
    cl = read_cnf(name + '.cnf.gz')
    secs = json.load(open(name + '.sections.json'))
    vm, inv = load_varmap(name)
    return cl, secs, vm, inv


def sec_ranges(secs):
    pos = 0
    out = {}
    for s, n in secs:
        out[s] = (pos, pos + n)
        pos += n
    return out


def header_nv(path):
    op = gzip.open if path.endswith('.gz') else open
    with op(path, 'rt') as f:
        for line in f:
            if line.startswith('p '):
                return int(line.split()[2])
    return None


def fact_to_obj(f):
    """semantic fact ('R',a,b,m) etc -> varmap object tuple (cross-setting R(.,.,0) is the edge variable 'e')."""
    k = f[0]
    if k == 'R':
        a, b, m = f[1], f[2], f[3]
        if a > b:
            a, b = b, a
        if m == 0 and a[0] != b[0]:
            return ('e', a, b)
        return ('R', a, b, m)
    if k == 'P':
        a, b, kk = f[1], f[2], f[3]
        if a > b:
            a, b, kk = b, a, -kk
        return ('P', a, b, kk)
    if k == 'I':
        b, c = sorted((f[1], f[2]))
        return ('I', b, c)
    return tuple(f)


def obj_to_fact(o):
    if o[0] == 'e':
        return ('R', o[1], o[2], 0)
    return o
