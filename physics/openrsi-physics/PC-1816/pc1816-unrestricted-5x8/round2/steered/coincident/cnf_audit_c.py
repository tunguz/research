#!/usr/bin/env python3
"""Check that a written CNF file is EXACTLY: cmodel.build(P,B,coinc=True,tri_extra=True,general_t3=True)
(with its cardinality encoding) + lex-leader clauses + the union of the full relabelling orbits of the
cores (recomputed here with an independent orbit enumeration over all setting maps and outcome
permutations), compared as multisets of clauses (track M2).
usage: cnf_audit_c.py CNF_GZ --P 4 --B 11 [--b2] [--state S --cert-dir D]
"""
import argparse, gzip, itertools, json, os, sys
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cmodel as M
import final_c


def orbit(core, P):
    out = set()
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            f = lambda w: (sig[w[0]], pis[w[0]][w[1]])
            mp = lambda S: frozenset(M.vk(f(p[0]), f(p[1])) for p in S)
            out.add((mp(core['E']), mp(core['C']), mp(core['N'])))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cnf')
    ap.add_argument('--P', type=int, default=4)
    ap.add_argument('--B', type=int, default=11)
    ap.add_argument('--b2', action='store_true')
    ap.add_argument('--state', default=None)
    ap.add_argument('--cert-dir', default=None)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    file_cls = Counter()
    with gzip.open(a.cnf, 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            lits = list(map(int, line.split()))
            assert lits[-1] == 0
            file_cls[tuple(sorted(lits[:-1]))] += 1
    clauses, pool, info = M.build(a.P, a.B, coinc=True, tri_extra=True, general_t3=True)
    lex = M.lex_clauses(a.P, pool)
    cores, src = final_c.load_cores(argparse.Namespace(b2=a.b2, state=a.state, cert_dir=a.cert_dir))
    imgs = set()
    for core in cores:
        imgs |= orbit(core, a.P)
    want = Counter(tuple(sorted(c)) for c in clauses + lex)
    for img in imgs:
        want[tuple(sorted(M.block_clause(img, pool)))] += 1
    res = {'cnf': a.cnf, 'file_clauses': sum(file_cls.values()), 'expected_clauses': sum(want.values()),
           'identical_multisets': file_cls == want, 'orbit_sets': len(imgs), 'cores': len(cores)}
    print(json.dumps(res))
    if a.out:
        json.dump(res, open(a.out, 'w'), indent=1)
    return 0 if res['identical_multisets'] else 1


if __name__ == '__main__':
    sys.exit(main())
