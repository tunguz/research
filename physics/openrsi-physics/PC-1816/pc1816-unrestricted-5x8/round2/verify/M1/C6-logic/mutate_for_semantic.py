#!/usr/bin/env python3
"""Positive control for semantic_closure_test.py: write a copy of a proved CNF in which the exponent of
the conclusion of every pole clause (P(d,X_k,1-p) -> P(d,X_k,p-1)) and of every trans clause
(R(a,c,q-k) -> R(a,c,q+k)) is negated when the mutated variable exists.  The semantic test must then
report violations in those schemas.  usage: mutate_for_semantic.py SRC_NAME DST_NAME"""
import gzip
import json
import shutil
import sys


def vt(x):
    return tuple(vt(y) for y in x) if isinstance(x, list) else x


def main():
    src, dst = sys.argv[1], sys.argv[2]
    secs = json.load(open(src + '.sections.json'))
    vm = {int(k): vt(v) for k, v in json.load(gzip.open(src + '.varmap.json.gz', 'rt')).items()}
    inv = {o: i for i, o in vm.items()}
    cls, header = [], None
    with gzip.open(src + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] == 'p':
                header = line
                continue
            if line[0] == 'c':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    cls.append(cur)
                    cur = []
                else:
                    cur.append(x)
    pos, nm = 0, {'pole': 0, 'trans': 0}
    for s, n in secs:
        if s in ('closure:pole', 'closure:trans'):
            for c in cls[pos:pos + n]:
                lp = [l for l in c if l > 0][0]
                o = vm[lp]
                if o[0] == 'P' and o[3] != 0:
                    o2 = ('P', o[1], o[2], -o[3])
                elif o[0] == 'R' and o[3] != 0:
                    o2 = ('R', o[1], o[2], -o[3])
                else:
                    continue
                if o2 in inv:
                    c[c.index(lp)] = inv[o2]
                    nm[s[8:]] += 1
        pos += n
    with gzip.open(dst + '.cnf.gz', 'wt') as f:
        f.write(header)
        for c in cls:
            f.write(' '.join(map(str, c)) + ' 0\n')
    shutil.copy(src + '.sections.json', dst + '.sections.json')
    shutil.copy(src + '.varmap.json.gz', dst + '.varmap.json.gz')
    print(json.dumps({'mutated': nm}))


if __name__ == '__main__':
    main()
