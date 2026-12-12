"""Independent orbit count of the Fourier phase-copy family (skeptic C6-stress).
Bases: B(e) = diag(z^e) F, e in Z_N^3, identified when they have the same set of rays
(computed numerically from the rays themselves, not from a normal form).
Group: diagonal translations, coordinate permutations, complex conjugation (all map the
standard basis to itself and phase copies to phase copies).  Orbits of k-subsets are
counted by brute force and matched with F3's table names."""
import itertools, json, sys
import numpy as np
F3 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'

def basis_key(M):
    keys = []
    for j in range(3):
        v = M[:, j]
        k = int(np.argmax(np.abs(v) > 1e-9)); v = v * np.conj(v[k]) / abs(v[k])
        keys.append(tuple(np.round(np.concatenate([v.real, v.imag]), 6)))
    return tuple(sorted(keys))

def run(N, sizes):
    z = np.exp(2j * np.pi / N); w = np.exp(2j * np.pi / 3)
    F = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w]]) / np.sqrt(3)
    reps = {}
    for e in itertools.product(range(N), repeat=3):
        k = basis_key(np.diag([z ** x for x in e]) @ F)
        reps.setdefault(k, e)
    keys = sorted(reps)
    idx = {k: i for i, k in enumerate(keys)}
    n = len(keys)
    # group action on basis indices
    gens = []
    for perm in itertools.permutations(range(3)):
        for cj in (1, -1):
            for t in itertools.product(range(N), repeat=3):
                img = []
                for k in keys:
                    e = reps[k]
                    e2 = tuple((cj * e[perm[i]] + t[i]) % N for i in range(3))
                    img.append(idx[basis_key(np.diag([z ** x for x in e2]) @ F)])
                gens.append(tuple(img))
    gens = sorted(set(gens))
    out = {}
    for s in sizes:
        seen = set(); orbits = []
        for sub in itertools.combinations(range(n), s):
            if sub in seen: continue
            orb = {tuple(sorted(g[i] for i in sub)) for g in gens}
            seen |= orb
            orbits.append(orb)
        out[s] = orbits
    return keys, reps, idx, gens, out

def name_to_set(name, N, idx):
    z = np.exp(2j * np.pi / N); w = np.exp(2j * np.pi / 3)
    F = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w]]) / np.sqrt(3)
    codes = name.split(':')[1].split('|')
    S = []
    for c in codes:
        e = tuple(int(ch) for ch in c)   # 3-digit codes
        S.append(idx[basis_key(np.diag([z ** x for x in e]) @ F)])
    return tuple(sorted(S))

table = json.load(open(F3 + '/results.json'))['table']
names = [r['orbit'] for r in table] + ['mubF6_s6:000|001|002|003|004|005']
res = {}
for N, sizes in ((6, [2, 3, 4, 5, 6]), (12, [3])):
    keys, reps, idx, gens, out = run(N, sizes)
    print('N', N, 'distinct bases', len(keys), 'group images', len(gens))
    fam = [nm for nm in names if nm.startswith('mubF%d_' % N)]
    for s in sizes:
        orbs = out[s]
        fs = [nm for nm in fam if nm.startswith('mubF%d_s%d:' % (N, s))]
        hit = [0] * len(orbs)
        bad = []
        for nm in fs:
            try:
                S = name_to_set(nm, N, idx)
            except Exception as ex:
                bad.append((nm, repr(ex))); continue
            found = [i for i, o in enumerate(orbs) if S in o]
            if len(found) != 1: bad.append((nm, found))
            else: hit[found[0]] += 1
        print('  size', s, 'orbits', len(orbs), 'F3 names', len(fs), 'orbits covered', sum(1 for h in hit if h > 0), 'orbits covered twice', sum(1 for h in hit if h > 1), 'unmatched', bad[:3])
        res['N%d_s%d' % (N, s)] = {'orbits': len(orbs), 'names': len(fs), 'covered': sum(1 for h in hit if h > 0), 'dups': sum(1 for h in hit if h > 1), 'unmatched': len(bad)}
json.dump(res, open('orbits.json', 'w'), indent=1)
