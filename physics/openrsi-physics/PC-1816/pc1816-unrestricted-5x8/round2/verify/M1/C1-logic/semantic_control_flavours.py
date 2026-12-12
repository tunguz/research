#!/usr/bin/env python3
"""Refined positive control: like semantic_control.py, but only non-identity K (diagonal with distinct or
repeated eigenvalues, and general integer PD K), and the exercised-clause counts are split by flavour:
perp with an independence witness I(b,c) (cross-setting b, c) vs. same-setting perp, pole with P vs. E
conclusion, C4' with a coincidence conclusion forced, and by K kind.  A clause is 'exercised' when all of
its negative literals are true (premises hold) and exactly one positive literal is true (the conclusion
is forced).  Any violated clause is reported.
usage: semantic_control_flavours.py NAME NCONF SEED [OUT.json]
"""
import gzip
import json
import random
import sys

from semantic_control import build_config, semantic, vt


def main():
    name, nconf, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    vm = {int(k): vt(v) for k, v in json.load(gzip.open(name + '.varmap.json.gz', 'rt')).items()}
    sections = json.load(open(name + '.sections.json'))
    clauses = []
    with gzip.open(name + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    cur.append(x)
    P = max(o[1][0] for o in vm.values() if isinstance(o[0], str) and o[0] == 'g1') + 1
    kindof = lambda l: vm[abs(l)][0] if isinstance(vm[abs(l)][0], str) else 'lexaux'
    tagged = []
    pos = 0
    for sname, n in sections:
        for cl in clauses[pos:pos + n]:
            if sname == 'lex':
                continue
            ks = {kindof(l) for l in cl}
            if sname == 'base' and ks <= {'c', 'd'} and all(l > 0 for l in cl):
                continue                      # coverage
            tag = sname
            if sname == 'closure:perp':
                tag += '[I-witness]' if 'I' in ks else '[same-setting]'
            if sname == 'closure:pole':
                tag += '[E]' if 'E' in ks else '[P]'
            tagged.append((tag, cl))
        pos += n
    vm_items = list(vm.items())
    ex, viol = {}, {}
    nconf_done = 0
    kinds = ['diag', 'gen']
    k = 0
    while nconf_done < nconf:
        Kk = kinds[k % 2]
        k += 1
        cfg = build_config(rng, P, Kk)
        if cfg is None:
            continue
        K, X = cfg
        if all(K[i][j] == (K[0][0] if i == j else 0) for i in range(3) for j in range(3)):
            continue                          # skip multiples of the identity
        nconf_done += 1
        val = semantic(vm_items, K, X, P)
        for tag, cl in tagged:
            sat = [(l > 0) == val[abs(l)] for l in cl]
            if not any(sat):
                viol[tag] = viol.get(tag, 0) + 1
                continue
            negs_true = all(val[abs(l)] for l in cl if l < 0)
            npos_true = sum(1 for l, s in zip(cl, sat) if l > 0 and s)
            if negs_true and npos_true == 1:
                key = f'{tag}|K={Kk}'
                ex[key] = ex.get(key, 0) + 1
    out = {'name': name, 'P': P, 'seed': seed, 'configs': nconf_done, 'violations': viol,
           'exercised_by_flavour_and_K': dict(sorted(ex.items()))}
    print(json.dumps(out))
    print('NO CLAUSE VIOLATED' if not viol else 'CLAUSE VIOLATIONS FOUND')
    if len(sys.argv) > 4:
        json.dump(out, open(sys.argv[4], 'w'), indent=1)


if __name__ == '__main__':
    main()
