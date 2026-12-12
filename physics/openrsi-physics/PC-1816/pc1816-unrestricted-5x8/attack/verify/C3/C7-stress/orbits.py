"""Independent orbit count: 6-subsets of the 12 bases diag(1,zeta^a,zeta^b)F
under monomial unitaries P diag(1,zeta^a,zeta^b) (+ complex conjugation),
which fix the standard basis.  Union-find over all C(12,6) subsets."""
import itertools, json
import numpy as np
z = np.exp(1j * np.pi / 3); w = z * z
F = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w]]) / np.sqrt(3)
bases = []
def key(B):
    ks = []
    for v in B.T:
        v = v * np.conj(v[0]) / abs(v[0])
        ks.append(tuple(np.round(np.concatenate([v.real, v.imag]), 6)))
    return tuple(sorted(ks))
seen = {}
for a in range(6):
    for b in range(6):
        B = np.diag([1, z ** a, z ** b]) @ F
        k = key(B)
        if k not in seen:
            seen[k] = len(bases); bases.append(B)
print('distinct F-type bases', len(bases))
perms = []
for P in itertools.permutations(range(3)):
    Pm = np.eye(3)[list(P)]
    for a in range(6):
        for b in range(6):
            U = Pm @ np.diag([1, z ** a, z ** b])
            for cj in (False, True):
                img = []
                for B in bases:
                    B2 = U @ (np.conj(B) if cj else B)
                    img.append(seen.get(key(B2)))
                if None in img: continue
                perms.append(tuple(img))
perms = sorted(set(perms))
print('group elements acting on the 12 bases', len(perms))
subs = list(itertools.combinations(range(12), 6))
idx = {s: i for i, s in enumerate(subs)}
parent = list(range(len(subs)))
def find(x):
    while parent[x] != x:
        parent[x] = parent[parent[x]]; x = parent[x]
    return x
for s in subs:
    for p in perms:
        t = tuple(sorted(p[i] for i in s))
        a, b = find(idx[s]), find(idx[t])
        if a != b: parent[a] = b
orb = {}
for s in subs: orb.setdefault(find(idx[s]), []).append(s)
print('orbits of 6-subsets:', len(orb), 'sizes', sorted(len(v) for v in orb.values()))
json.dump({'n_bases': len(bases), 'group_size': len(perms), 'n_orbits_6subsets': len(orb)}, open('orbits_result.json', 'w'))
