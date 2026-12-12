#!/usr/bin/env python3
"""Independent computation of the monomial (anti)unitary symmetries of the
seven-basis Fourier configuration (U = P diag(1, zeta^s, zeta^t), optionally
composed with complex conjugation), and of the orbits of the exact cuts.
Action on a cut: rays a -> U a (or U conj a), H -> U H U^+ (or U conj(H) U^+).
Usage: python3 orbits.py CUTS.json RAYTABLE.json OUT.json
"""
import itertools
import json
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import verify_cuts_indep as V  # noqa: E402


def matvec(U, v):
    return tuple(V._dot_row_col(U, [[x] for x in v], i, 0) for i in range(3))


def main():
    cuts = json.load(open(sys.argv[1]))['cuts']
    table = json.load(open(sys.argv[2]))['ray_table']
    tab = [[tuple(V.from_aw(z) for z in a) for a in B] for B in table]
    key_to_ray = {}
    for x in range(7):
        for o in range(3):
            key_to_ray[V.line_key(tab[x][o])] = (x, o)
    syms = []
    for perm in itertools.permutations(range(3)):
        for s in range(6):
            for t in range(6):
                d = [V.Z1, V.qpow(V.ZETA, s), V.qpow(V.ZETA, t)]
                U = [[V.Z0] * 3 for _ in range(3)]
                for i in range(3):
                    U[perm[i]][i] = d[i]
                for cj in (False, True):
                    ok = True
                    rmap = {}
                    for x in range(7):
                        for o in range(3):
                            a = tab[x][o]
                            img = matvec(U, V.vconj(a) if cj else a)
                            k = V.line_key(img)
                            if k not in key_to_ray:
                                ok = False
                                break
                            rmap[(x, o)] = key_to_ray[k]
                        if not ok:
                            break
                    if not ok:
                        continue
                    # must map bases to bases
                    bmap = {}
                    for x in range(7):
                        imgs = {rmap[(x, o)][0] for o in range(3)}
                        assert len(imgs) == 1
                        bmap[x] = imgs.pop()
                    syms.append((U, cj, rmap, bmap))
    Uh = lambda U: V.conj_transpose(U)  # noqa: E731

    def act(sym, w, H):
        U, cj, rmap, bmap = sym
        w2 = [None] * 7
        for x, o in enumerate(w):
            y, p = rmap[(x, o)]
            w2[y] = p
        Hc = [[V.qc(z) for z in row] for row in H] if cj else H
        H2 = V.mmul(V.mmul(U, Hc), Uh(U))
        return tuple(w2), H2

    def hkey(w, H):
        return (tuple(w), tuple(tuple((str(z[0]), str(z[1])) for z in row) for row in H))

    items = []
    keys = {}
    for i, c in enumerate(cuts):
        w = tuple(int(x) for x in c['word'])
        H = [[V.from_aw(c['H'][r][s]) for s in range(3)] for r in range(3)]
        items.append((w, H))
        keys[hkey(w, H)] = i
    # union-find orbits; also check closure
    parent = list(range(len(items)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    not_closed = 0
    for i, (w, H) in enumerate(items):
        for sym in syms:
            w2, H2 = act(sym, w, H)
            j = keys.get(hkey(w2, H2))
            if j is None:
                not_closed += 1
                continue
            ri, rj = find(i), find(j)
            if ri != rj:
                parent[ri] = rj
    orbits = {}
    for i in range(len(items)):
        orbits.setdefault(find(i), []).append(i)
    sizes = sorted(len(v) for v in orbits.values())
    struct_orbit = [len(v) for v in orbits.values() if 546 in v]
    orbit_lists = sorted((sorted(v) for v in orbits.values()), key=len)
    out = {'small_orbits_members': [v for v in orbit_lists if len(v) <= 24],
           'n_symmetries': len(syms), 'n_antiunitary': sum(1 for s in syms if s[1]),
           'images_not_in_file': not_closed, 'n_orbits': len(orbits), 'orbit_sizes': sizes,
           'orbit_size_of_cut_546_(displayed_structured_cut)': struct_orbit}
    json.dump(out, open(sys.argv[3], 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
