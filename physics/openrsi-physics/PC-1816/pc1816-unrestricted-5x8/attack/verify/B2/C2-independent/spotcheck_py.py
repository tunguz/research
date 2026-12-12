#!/usr/bin/env python3
"""C2: cross-validate the C checker (rupfwd) with a deliberately naive pure-Python unit propagation
(repeated full scans, no watches) on sampled lemmas of the main proof, and check the final top-level
conflict claim directly:
  * CNF + lemmas[1..K] (deletions ignored) has a top-level UP conflict for K = 196233,
  * and has none for K = 196232 (so the conflict appears exactly where both C checkers say);
  * sampled lemmas k are RUP w.r.t. CNF + lemmas[1..k-1].
usage: spotcheck_py.py CNF DRAT OUT_JSON NSAMPLES
"""
import json
import random
import sys
import time


def read_cnf(path):
    cls, cur = [], []
    for line in open(path):
        s = line.strip()
        if not s or s[0] in 'cp':
            continue
        for t in s.split():
            v = int(t)
            if v == 0:
                cls.append(tuple(cur))
                cur = []
            else:
                cur.append(v)
    return cls


def read_lemmas(path):
    lem = []
    for line in open(path):
        s = line.strip()
        if not s or s[0] == 'c' or s[0] == 'd':
            continue
        lits = [int(t) for t in s.split()]
        assert lits[-1] == 0
        lem.append(tuple(lits[:-1]))
    return lem


def up_conflict(clauses, assumptions):
    val = set()
    for l in assumptions:
        if -l in val:
            return True, 0
        val.add(l)
    passes = 0
    changed = True
    while changed:
        changed = False
        passes += 1
        for c in clauses:
            unit = None
            nun = 0
            sat = False
            for l in c:
                if l in val:
                    sat = True
                    break
                if -l not in val:
                    nun += 1
                    if nun > 1:
                        break
                    unit = l
            if sat or nun > 1:
                continue
            if nun == 0:
                return True, passes
            val.add(unit)
            changed = True
    return False, passes


def main():
    cnf_p, drat_p, out_p, ns = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    t0 = time.time()
    cnf = read_cnf(cnf_p)
    lem = read_lemmas(drat_p)
    res = {'cnf_clauses': len(cnf), 'lemmas': len(lem), 'checks': []}
    K = 196233
    for k, expect in ((K, True), (K - 1, False)):
        t1 = time.time()
        conf, passes = up_conflict(cnf + lem[:k], [])
        res['checks'].append({'what': f'top-level UP conflict with lemmas 1..{k}', 'conflict': conf,
                              'expected': expect, 'ok': conf == expect, 'passes': passes,
                              'seconds': round(time.time() - t1, 1)})
        print(res['checks'][-1], flush=True)
        json.dump(res, open(out_p, 'w'), indent=1)
    rng = random.Random(2026)
    picks = [1, 2, K] + sorted(rng.sample(range(3, K), ns))
    for k in picks:
        t1 = time.time()
        L = lem[k - 1]
        db = cnf + lem[:k - 1]
        conf, passes = up_conflict(db, [-l for l in L])
        res['checks'].append({'what': f'lemma {k} RUP', 'size': len(L), 'conflict': conf, 'expected': True,
                              'ok': conf, 'passes': passes, 'seconds': round(time.time() - t1, 1)})
        print(res['checks'][-1], flush=True)
        json.dump(res, open(out_p, 'w'), indent=1)
    res['all_ok'] = all(c['ok'] for c in res['checks'])
    res['seconds'] = round(time.time() - t0, 1)
    json.dump(res, open(out_p, 'w'), indent=1)
    print('all_ok', res['all_ok'], res['seconds'])


if __name__ == '__main__':
    main()
