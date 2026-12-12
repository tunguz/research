#!/usr/bin/env python3
"""Verifier C4-logic: small independent forward RUP checker (deletions ignored, which is sound:
every lemma is checked against a superset of clauses all implied by the input formula).
Standard library only.  usage: rup_check.py CNF[.gz] PROOF[.gz]
Reports VERIFIED only if a top-level conflict (or an RUP-checked empty lemma) is reached."""
import gzip
import json
import sys


def opener(p):
    return gzip.open(p, 'rt') if p.endswith('.gz') else open(p)


def read_cnf(p):
    cls, hdr = [], None
    with opener(p) as f:
        for line in f:
            s = line.split()
            if not s or s[0] == 'c':
                continue
            if s[0] == 'p':
                hdr = (int(s[2]), int(s[3]))
                continue
            lits = list(map(int, s))
            assert lits[-1] == 0
            cls.append(lits[:-1])
    return hdr, cls


def read_proof(p):
    adds, dels = [], 0
    with opener(p) as f:
        for line in f:
            s = line.split()
            if not s or s[0] == 'c':
                continue
            if s[0] == 'd':
                dels += 1
                continue
            lits = list(map(int, s))
            assert lits[-1] == 0, line
            adds.append(lits[:-1])
    return adds, dels


class Checker:
    def __init__(self, nv):
        self.val = {}            # var -> +1/-1
        self.trail = []
        self.watch = {}          # lit -> list of clause ids
        self.cl = []
        self.top_conflict = False

    def v(self, l):
        x = self.val.get(abs(l))
        if x is None:
            return 0
        return x if l > 0 else -x

    def assign(self, l):
        self.val[abs(l)] = 1 if l > 0 else -1
        self.trail.append(l)

    def propagate(self, start):
        i = start
        while i < len(self.trail):
            l = self.trail[i]
            i += 1
            fl = -l
            ws = self.watch.get(fl, [])
            j = 0
            keep = []
            conflict = False
            for k, cid in enumerate(ws):
                if conflict:
                    keep.append(cid)
                    continue
                c = self.cl[cid]
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                # c[1] == fl now
                if self.v(c[0]) == 1:
                    keep.append(cid)
                    continue
                moved = False
                for t in range(2, len(c)):
                    if self.v(c[t]) != -1:
                        c[1], c[t] = c[t], c[1]
                        self.watch.setdefault(c[1], []).append(cid)
                        moved = True
                        break
                if moved:
                    continue
                keep.append(cid)
                if self.v(c[0]) == -1:
                    conflict = True
                else:
                    self.assign(c[0])
            self.watch[fl] = keep
            if conflict:
                return False
        return True

    def add(self, lits):
        """add clause at level 0 (trail must be at level 0); returns False on top-level conflict."""
        lits = list(dict.fromkeys(lits))
        if any(-l in lits for l in lits):
            return True
        if any(self.v(l) == 1 for l in lits):
            return True
        nf = [l for l in lits if self.v(l) == 0]
        if not nf:
            return False
        if len(nf) == 1:
            n0 = len(self.trail)
            self.assign(nf[0])
            return self.propagate(n0)
        cid = len(self.cl)
        self.cl.append(nf)
        self.watch.setdefault(nf[0], []).append(cid)
        self.watch.setdefault(nf[1], []).append(cid)
        return True

    def rup(self, lits):
        base = len(self.trail)
        ok = False
        for l in lits:
            x = self.v(l)
            if x == 1:
                ok = True
                break
            if x == 0:
                self.assign(-l)
        if not ok:
            ok = not self.propagate(base)
        for l in self.trail[base:]:
            del self.val[abs(l)]
        del self.trail[base:]
        return ok


def main():
    hdr, cls = read_cnf(sys.argv[1])
    adds, dels = read_proof(sys.argv[2])
    nv = max([abs(l) for c in cls for l in c] + [abs(l) for c in adds for l in c] + [1])
    ck = Checker(nv)
    res = {'cnf': sys.argv[1], 'proof': sys.argv[2], 'header': hdr, 'clauses_read': len(cls),
           'lemmas': len(adds), 'deletions_ignored': dels}
    for c in cls:
        if not ck.add(c):
            res.update(verified=True, conflict='formula alone (top level)')
            print(json.dumps(res))
            return
    fails = 0
    for k, lem in enumerate(adds):
        if not ck.rup(lem):
            fails += 1
            res.update(verified=False, first_failure=k)
            print(json.dumps(res))
            return
        if not lem:
            res.update(verified=True, conflict=f'empty lemma {k}')
            print(json.dumps(res))
            return
        if not ck.add(lem):
            res.update(verified=True, conflict=f'top-level conflict after lemma {k} (0-based), i.e. lemma {k + 1}')
            print(json.dumps(res))
            return
    res.update(verified=False, reason='no conflict reached')
    print(json.dumps(res))


if __name__ == '__main__':
    main()
