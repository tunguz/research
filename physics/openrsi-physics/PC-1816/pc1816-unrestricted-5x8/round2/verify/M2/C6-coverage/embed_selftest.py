#!/usr/bin/env python3
"""C6-coverage: self-test of the loop's lazy embedder (cegar_c2.Embed), on which both the loop's lazy
blocking and our positive control rely.
 (1) completeness: a random relabelled image of a core, padded with random extra edges and coincidences
     (avoiding the image's named non-coincidences), must be found;
 (2) validity: every returned map is checked independently (injective on vertices, setting-consistent,
     injective on settings, all E/C/N literals hold in the pattern).
usage: embed_selftest.py OUT.json [--n 400]"""
import itertools
import json
import os
import random
import sys

T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, T)
import cmodel as M  # noqa: E402
import cegar_c2 as CG  # noqa: E402


def valid_map(vm, core, Eset, Cset):
    if len(set(vm.values())) != len(vm):
        return False
    sm = {}
    for a, b in vm.items():
        if a[0] in sm and sm[a[0]] != b[0]:
            return False
        sm[a[0]] = b[0]
    if len(set(sm.values())) != len(sm):
        return False
    for p in core['E']:
        if frozenset((vm[p[0]], vm[p[1]])) not in Eset:
            return False
    for p in core['C']:
        if frozenset((vm[p[0]], vm[p[1]])) not in Cset:
            return False
    for p in core['N']:
        q = frozenset((vm[p[0]], vm[p[1]]))
        if vm[p[0]][0] == vm[p[1]][0] or q in Cset:
            return False
    return True


def main():
    n = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 400
    P = 5
    V = M.verts(P)
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    st = json.load(open(os.path.join(T, 'runs/P5B8_branchC_final.json')))
    rng = random.Random(2026)
    found = miss = invalid = 0
    neg_found_valid = neg_found_invalid = neg_none = 0
    for trial in range(n):
        k = rng.randrange(len(st['cores']))
        cj = st['cores'][k]
        core = {key: [M.vk(tuple(p[0]), tuple(p[1])) for p in cj[key]] for key in ('E', 'C', 'N')}
        sig = list(range(P))
        rng.shuffle(sig)
        pis = [rng.sample(range(3), 3) for _ in range(P)]
        f = lambda w: (sig[w[0]], pis[w[0]][w[1]])
        E = {frozenset((f(p[0]), f(p[1]))) for p in core['E']}
        C = {frozenset((f(p[0]), f(p[1]))) for p in core['C']}
        N = {frozenset((f(p[0]), f(p[1]))) for p in core['N']}
        for _ in range(rng.randrange(0, 12)):
            E.add(frozenset(rng.choice(cross)))
        for _ in range(rng.randrange(0, 3)):
            q = frozenset(rng.choice(cross))
            if q not in N:
                C.add(q)
        emb = CG.Embed(core)
        vm = emb.find(P, E, C)
        if vm is None:
            miss += 1
        elif valid_map(vm, core, E, C):
            found += 1
        else:
            invalid += 1
        # negative variant: drop one image edge (an embedding may still exist elsewhere; must be valid)
        if core['E']:
            p = rng.choice(core['E'])
            E2 = set(E) - {frozenset((f(p[0]), f(p[1])))}
            vm2 = emb.find(P, E2, C)
            if vm2 is None:
                neg_none += 1
            elif valid_map(vm2, core, E2, C):
                neg_found_valid += 1
            else:
                neg_found_invalid += 1
    res = {'trials': n, 'found_valid': found, 'missed': miss, 'invalid': invalid,
           'neg_none': neg_none, 'neg_found_valid': neg_found_valid, 'neg_found_invalid': neg_found_invalid}
    print(json.dumps(res))
    json.dump(res, open(sys.argv[1], 'w'), indent=1)


if __name__ == '__main__':
    main()
