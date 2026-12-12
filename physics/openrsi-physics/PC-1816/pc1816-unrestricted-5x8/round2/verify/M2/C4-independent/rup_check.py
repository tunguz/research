#!/usr/bin/env python3
"""Minimal independent RUP checker (own code) for a text DRAT proof.

Every added lemma must be a reverse-unit-propagation consequence of the input formula plus all
earlier lemmas.  Deletions are ignored (sound for RUP-only checking: a larger clause database can
only make each RUP check easier, and each lemma remains a logical consequence of the input).
Two-watched-literal propagation; the assignment is rebuilt from scratch for every lemma.
Usage: rup_check.py formula.cnf.gz proof.drat.gz
"""
import gzip
import sys
import time


def read_ints(path):
    op = gzip.open if path.endswith('.gz') else open
    with op(path, 'rt') as fh:
        for line in fh:
            line = line.strip()
            if not line or line[0] in 'cp':
                continue
            yield line


def main():
    cnf, proof = sys.argv[1], sys.argv[2]
    t0 = time.time()
    header = None
    op = gzip.open if cnf.endswith('.gz') else open
    with op(cnf, 'rt') as fh:
        for line in fh:
            if line.startswith('p cnf'):
                header = tuple(map(int, line.split()[2:4]))
                break
    nv = header[0]
    clauses = []
    watches = {}
    units = []
    stats = {'input': 0, 'taut': 0, 'empty_input': 0}

    def add(c):
        c = list(dict.fromkeys(c))
        s = set(c)
        if any(-l in s for l in c):
            stats['taut'] += 1
            return
        if not c:
            stats['empty_input'] += 1
            return
        if len(c) == 1:
            units.append(c[0])
            return
        idx = len(clauses)
        clauses.append(c)
        watches.setdefault(c[0], []).append(idx)
        watches.setdefault(c[1], []).append(idx)

    cur = []
    for line in read_ints(cnf):
        for tok in line.split():
            v = int(tok)
            if v == 0:
                add(cur)
                stats['input'] += 1
                cur = []
            else:
                nv = max(nv, abs(v))
                cur.append(v)
    val = [0] * (nv + 2)

    def lv(l):
        x = val[abs(l)]
        return x if l > 0 else -x

    def propagate(start):
        """assign literals in start (true), unit-propagate; return True on conflict. Resets val."""
        trail = []
        conflict = False
        for l in start:
            x = lv(l)
            if x == -1:
                conflict = True
                break
            if x == 0:
                val[abs(l)] = 1 if l > 0 else -1
                trail.append(l)
        i = 0
        while not conflict and i < len(trail):
            p = trail[i]
            i += 1
            fl = -p
            wl = watches.get(fl)
            if not wl:
                continue
            j = 0
            keep = []
            while j < len(wl):
                ci = wl[j]
                j += 1
                c = clauses[ci]
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                if lv(c[0]) == 1:
                    keep.append(ci)
                    continue
                moved = False
                for k in range(2, len(c)):
                    if lv(c[k]) != -1:
                        c[1], c[k] = c[k], c[1]
                        watches.setdefault(c[1], []).append(ci)
                        moved = True
                        break
                if moved:
                    continue
                keep.append(ci)
                if lv(c[0]) == -1:
                    conflict = True
                    keep.extend(wl[j:])
                    break
                val[abs(c[0])] = 1 if c[0] > 0 else -1
                trail.append(c[0])
            watches[fl] = keep
        for l in trail:
            val[abs(l)] = 0
        return conflict

    n_lem = n_del = 0
    first_conflict = None
    if propagate(units):
        first_conflict = 0
    cur = []
    for line in read_ints(proof):
        if line.startswith('d'):
            n_del += 1
            continue
        lits = [int(t) for t in line.split()]
        assert lits[-1] == 0
        lits = lits[:-1]
        n_lem += 1
        if first_conflict is not None:
            continue
        for l in lits:
            nv_ = abs(l)
            if nv_ >= len(val):
                val.extend([0] * (nv_ + 2 - len(val)))
        if not propagate(units + [-l for l in lits]):
            print(f'FAIL: lemma {n_lem} is not RUP: {lits[:20]}')
            print('s NOT VERIFIED')
            sys.exit(1)
        add(lits)
        if not lits:
            first_conflict = n_lem
        elif propagate(units):
            first_conflict = n_lem
    print(f'formula header {header}, input clauses {stats["input"]} (tautologies {stats["taut"]}), '
          f'lemmas {n_lem}, deletions ignored {n_del}, top-level conflict after lemma {first_conflict}, '
          f'{time.time()-t0:.1f}s')
    if first_conflict is None:
        print('s NOT VERIFIED (no conflict reached)')
        sys.exit(1)
    print('s VERIFIED')


if __name__ == '__main__':
    main()
