#!/usr/bin/env python3
"""Own forward-chaining derivation (no distinct-ray assumption) on the saved P4 cores.
Derives contradictions from the edge lists alone; does not read the track's certificates.
Facts: REL(a,b,m): a^* K^m b = 0; PROP(a,b,k): a = c K^k b (c != 0).  K Hermitian PD; all vectors
nonzero; vectors of one setting K-orthogonal; edges Euclidean-orthogonal.
Rules: transfer, chain, eigen, perp (pair independence from any REL between the pair).
Contradictions: REL(a,a,m); PROP(a,b,k) together with REL(a,b,m).
usage: python own_saturation.py CORES_JSON [L]"""
import json
import sys


def saturate(edges, P, L):
    verts = [(x, i) for x in range(P) for i in range(3)]
    rel = set()
    prop = set()

    def add_rel(a, b, m):
        if abs(m) > L:
            return False
        if (a, b, m) in rel:
            return False
        rel.add((a, b, m))
        rel.add((b, a, m))
        return True

    def add_prop(a, b, k):
        if abs(k) > L:
            return False
        if (a, b, k) in prop:
            return False
        prop.add((a, b, k))
        prop.add((b, a, -k))
        return True

    for x in range(P):
        for i in range(3):
            for j in range(i + 1, 3):
                add_rel((x, i), (x, j), 1)
    for u, v in edges:
        add_rel(tuple(u), tuple(v), 0)
    changed = True
    while changed:
        changed = False
        # contradiction check
        for (a, b, m) in rel:
            if a == b:
                return ('self_orthogonal', (a, m))
        for (a, b, k) in prop:
            for (a2, b2, m) in rel:
                if a2 == a and b2 == b:
                    return ('positivity', (a, b, k, m))
        new_rel = []
        new_prop = []
        for (a, b, k) in list(prop):
            for (b2, c, q) in list(rel):
                if b2 == b:
                    new_rel.append((a, c, q - k))
            for (b2, c, l) in list(prop):
                if b2 == b:
                    new_prop.append((a, c, k + l))
            if a == b and k != 0:
                new_prop.append((a, a, 1))
        # perp
        relmap = {}
        for (a, b, m) in rel:
            relmap.setdefault((a, b), set()).add(m)
        indep_pairs = {(a, b) for (a, b, m) in rel if a != b}
        for (bb, cc) in indep_pairs:
            sig = {}
            for a in verts:
                for m in relmap.get((a, bb), ()):
                    for n in relmap.get((a, cc), ()):
                        sig.setdefault(n - m, []).append((a, m))
            for j, lst in sig.items():
                for (a, m) in lst:
                    for (d, p) in lst:
                        if a == d and m == p:
                            continue
                        new_prop.append((a, d, p - m))
        for t in new_rel:
            changed |= add_rel(*t)
        for t in new_prop:
            changed |= add_prop(*t)
    return None


def main():
    cores = json.load(open(sys.argv[1]))['cores']
    L = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    out = {}
    for idx, core in enumerate(cores):
        P = 1 + max(max(u[0], v[0]) for u, v in core)
        r = saturate(core, max(P, 4), L)
        out[idx] = None if r is None else [r[0], str(r[1])]
        print(idx, len(core), r, flush=True)
    proved = [i for i, r in out.items() if r is not None]
    print('proved (no distinct-ray assumption):', proved)
    json.dump({'L': L, 'results': out, 'proved': proved}, open(f'own_saturation_L{L}.json', 'w'), indent=1)


if __name__ == '__main__':
    main()
