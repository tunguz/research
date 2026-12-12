#!/usr/bin/env python3
"""Step 1: configuration cross-check against the archived spec, unbiasedness
structure (every symmetry fixes the standard basis, hence is monomial), group
order with phases in 6th, 12th and 36th roots, fixed-point space of the group
on Hermitian matrices, word orbits."""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from vcommon import *

res = {}
# --- cross-check configuration against archived spec (input data only)
spec_file = os.path.join(HERE, '..', '..', '..', '..', 'attack', 'povm', 'families', 'data', 'cfg_queue1.json')
cfgs = {c['name']: c for c in json.load(open(spec_file))}
al = cfgs['mubF6_s6:000|001|002|003|004|005']['alice']
spec_rays = [np.array([complex(*z) for z in v]) for B in al for v in B]
def same_set(A, B):
    return all(any(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for b in B) for a in A) and \
        all(any(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for a in A) for b in B)
res['spec_nvectors'] = len(spec_rays)
res['spec_rays_equal_my_rays_as_sets'] = same_set(spec_rays, RAYS)
res['spec_conj_rays_equal_my_rays'] = same_set([np.conj(v) for v in spec_rays], RAYS)
# basis-level match
spec_bases = [[np.array([complex(*z) for z in v]) for v in B] for B in al]
match = []
for B in spec_bases:
    match.append([j for j, MB in enumerate(BASES) if same_set(B, MB) or same_set([np.conj(v) for v in B], MB)])
res['spec_basis_match'] = match
# --- orthonormality of my bases
res['bases_orthonormal'] = all(np.allclose(np.array(B) @ np.array(B).conj().T, np.eye(3)) for B in BASES)
# --- overlap structure: which pairs of bases are mutually unbiased
mub = np.zeros((7, 7), int)
ov = {}
for i in range(7):
    for j in range(7):
        if i == j:
            continue
        vals = sorted(set(round(abs(np.vdot(a, b)) ** 2, 9) for a in BASES[i] for b in BASES[j]))
        ov[f'{i},{j}'] = vals
        mub[i, j] = int(all(abs(v - 1 / 3) < 1e-9 for v in vals))
res['mub_matrix'] = mub.tolist()
res['bases_unbiased_to_all_others'] = [i for i in range(7) if mub[i].sum() == 6]
res['overlap_values_B1_B2'] = ov['1,2']
# --- group enumeration with several phase sets
for nroot in (6, 12, 36):
    t0 = time.time()
    syms = enumerate_symmetries(nroot)
    res[f'group_order_roots{nroot}'] = len(syms)
    print('roots', nroot, 'order', len(syms), '%.1fs' % (time.time() - t0), flush=True)
syms = enumerate_symmetries(6)
perms_used = sorted(set(s['perm'] for s in syms))
res['coordinate_permutations_in_group'] = [list(p) for p in perms_used]
res['n_with_conj'] = sum(1 for s in syms if s['conj'])
# --- fixed space of the group acting on Hermitian 3x3 (real 9-dim): average of projectors
basis = [hmat(e) for e in np.eye(9)]
Avg = np.zeros((9, 9))
for s in syms:
    Avg += np.array([hvec(act_G(s, B)) for B in basis]).T
Avg /= len(syms)
ev, evec = np.linalg.eigh((Avg + Avg.T) / 2)
fixed = evec[:, ev > 0.5]
res['fixed_space_dim'] = int(fixed.shape[1])
res['fixed_space_basis'] = [np.round(np.real(np.diag(hmat(fixed[:, k]))), 6).tolist() + [float(np.abs(hmat(fixed[:, k]) - np.diag(np.diag(hmat(fixed[:, k])))).max())] for k in range(fixed.shape[1])]
# check diag(a,a,b) fixed
Gt = np.diag([0.2, 0.2, 0.6]).astype(complex)
res['diag_aab_fixed'] = all(np.allclose(act_G(s, Gt), Gt) for s in syms)
# --- word orbits under full group
perms = [word_perm(s) for s in syms]
reps, sizes = orbit_reps(perms)
res['n_word_orbits_full_group'] = len(reps)
res['orbit_sizes_hist'] = {str(k): sizes.count(k) for k in sorted(set(sizes))}
np.save(os.path.join(HERE, 'word_perms.npy'), np.array(perms))
json.dump(res, open(os.path.join(HERE, 'step1_group.json'), 'w'), indent=1)
print(json.dumps(res, indent=1))
