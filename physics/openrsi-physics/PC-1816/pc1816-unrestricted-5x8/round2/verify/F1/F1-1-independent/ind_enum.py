#!/usr/bin/env python3
"""Independent enumeration (verifier F1-1): all closed subsets T of the weighted
words (intersections of generator hit sets restricted to the 216 weighted words)
with weight > 1, the inclusion-minimal ones, and their orbit representatives.
Outputs enum.json (summary) and minimal_heavy.json (representatives with E(T))."""
import json, os, sys, time
from collections import deque
import numpy as np
from ind_setup import Config, REPS, DEN

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')

t0 = time.time()
C = Config()
print('lines', C.nl, 'gens', C.ng, flush=True)
G = C.symmetry_group(36)
print('group order (36th-root monomials + conj):', len(G), flush=True)

# weighted words = orbits of the representatives
wt = np.zeros(C.NW, dtype=np.int64)
orbits = []
for w, val in REPS:
    i = C.widx[w]
    orb = sorted(set(int(s['word_perm'][i]) for s in G))
    orbits.append(orb)
    assert np.all(wt[orb] == 0), 'orbits overlap'
    wt[orb] = val
sizes = [len(o) for o in orbits]
print('orbit sizes', sizes, 'total weight', wt.sum(), '/', DEN, flush=True)

# compare with the track's weight vector (input only)
mu_tr = np.load(os.path.join(TRACK, 'gf_mu_sym.npy'))
mu_diff = float(np.max(np.abs(mu_tr - wt / DEN)))
print('max |mu_track - mu_mine| =', mu_diff, flush=True)

# compare generators with the track's certificate data (input only)
cd = json.load(open(os.path.join(TRACK, 'uniform_bound_certificate_data.json')))
tr_masks = []
for g in cd['generators']:
    v = np.array([complex(*z) for z in g['vector']]) if g['type'] == 'line' else None
    tr_masks.append((g['type'], v, g.get('incident_rays_(setting,outcome)'), g['hit_words']))
n_tr_lines = sum(1 for t in tr_masks if t[0] == 'line')
match_lines = 0
for (typ, v, inc, hw) in tr_masks:
    if typ != 'line':
        continue
    t = [h for h in range(C.nl) if abs(abs(np.vdot(C.lines[h], v)) - 1) < 1e-7]
    if len(t) == 1 and int(C.hit[t[0]].sum()) == hw:
        match_lines += 1
print('track lines', n_tr_lines, 'matched (vector and hit count):', match_lines, flush=True)

# restrict to weighted words, ordered by orbit
Wt = [i for o in orbits for i in o]
pos = {i: k for k, i in enumerate(Wt)}
wvec = np.array([wt[i] for i in Wt])
NWt = len(Wt)


def tobits(boolarr):
    x = 0
    for k in np.nonzero(boolarr)[0]:
        x |= 1 << int(k)
    return x


H = [tobits(C.hit[g][Wt]) for g in range(C.ng)]
# orbit sub-masks for fast weights
offs = np.cumsum([0] + sizes)
OM = [((1 << int(offs[k + 1])) - 1) ^ ((1 << int(offs[k])) - 1) for k in range(4)]
OV = [REPS[k][1] for k in range(4)]


def weight(T):
    return sum(v * (T & m).bit_count() for v, m in zip(OV, OM))


FULL = (1 << NWt) - 1
assert weight(FULL) == 7 * DEN


def elig(T):
    return [g for g in range(C.ng) if (H[g] & T) == T]


# BFS over heavy closed sets
start = FULL
for g in range(C.ng):
    pass
seen = {FULL}
dq = deque([FULL])
minimal = []
nheavy = 0
while dq:
    T = dq.popleft()
    nheavy += 1
    is_min = True
    for g in range(C.ng):
        T2 = T & H[g]
        if T2 == T:
            continue
        if weight(T2) > DEN:
            is_min = False
            if T2 not in seen:
                seen.add(T2)
                dq.append(T2)
    if is_min:
        minimal.append(T)
print('heavy closed sets', nheavy, 'minimal heavy', len(minimal), 'time %.1f' % (time.time() - t0), flush=True)

# symmetry: permutations on weighted words and generators
wperm = []
for s in G:
    wp = s['word_perm']
    wperm.append(np.array([pos[int(wp[i])] for i in Wt]))


def permute(T, p):
    out = 0
    x = T
    while x:
        low = x & -x
        out |= 1 << int(p[low.bit_length() - 1])
        x ^= low
    return out


reps = {}
for T in minimal:
    can = min(permute(T, p) for p in wperm)
    reps.setdefault(can, 0)
    reps[can] += 1
print('orbit representatives of minimal heavy sets:', len(reps), flush=True)

out = []
for can, cnt in reps.items():
    E = elig(can)
    out.append({'T_bits': hex(can), 'weight_num': weight(can), 'size': can.bit_count(),
                'orbit_count_in_minimal_list': cnt, 'E': E})
out.sort(key=lambda r: -r['weight_num'])
json.dump({'NWt': NWt, 'Wt_word_indices': Wt, 'weights_num': wvec.tolist(), 'den': DEN,
           'reps': out}, open(os.path.join(HERE, 'minimal_heavy.json'), 'w'))
summary = {'n_lines': C.nl, 'n_generators': C.ng, 'group_order': len(G), 'orbit_sizes': sizes,
           'total_weight_num': int(wt.sum()), 'den': DEN, 'max_abs_diff_vs_track_mu': mu_diff,
           'track_lines': n_tr_lines, 'track_lines_matched': match_lines,
           'n_heavy_closed_sets': nheavy, 'n_minimal_heavy': len(minimal),
           'n_minimal_heavy_orbit_reps': len(reps),
           'max_weight_minimal_num': max(r['weight_num'] for r in out),
           'min_weight_minimal_num': min(r['weight_num'] for r in out),
           'time_s': time.time() - t0}
json.dump(summary, open(os.path.join(HERE, 'enum.json'), 'w'), indent=1)
print(json.dumps(summary, indent=1))
