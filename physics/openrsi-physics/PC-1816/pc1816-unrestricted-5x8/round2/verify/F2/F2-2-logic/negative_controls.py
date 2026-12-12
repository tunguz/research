#!/usr/bin/env python3
"""Negative controls for the cut checkers (track's verify_cuts.py and the
independent indep_check_cuts.py).  Writes corrupted copies of the cut file into
this folder and runs both checkers on them:
  nc1: subtract I from every cut (H - I): most cuts should fail on some plane;
  nc2: subtract 1 from H33 of the structured cut for word (0,1,1,1,1,1,1): that cut must fail;
  nc3: delete the structured cut with H01 = -1 for pattern (-1,0,1): verify_cuts lemma flag must become false;
  nc4: replace the structured cut's word (0,1,1,1,1,1,1) by (0,2,1,1,1,1,1): is the cut still valid for that word?
  nc5: conjugate phases: H01 -> conj(H01) only in the cut for word (0,1,1,1,1,1,1) (keep word): should fail
       unless that matrix is valid for this word too.
"""
import copy
import json
import subprocess
import sys

HERE = __file__.rsplit('/', 1)[0]
U = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/uniform'
PY = sys.executable
cuts = json.load(open(U + '/cert/exact_cuts_c1.json'))
TAB = U + '/cert/ball_r008.json'


def run(name, data):
    p = HERE + '/nc_' + name + '.json'
    json.dump(data, open(p, 'w'))
    r1 = subprocess.run([PY, '-B', U + '/verify_cuts.py', p, TAB], capture_output=True, text=True)
    r2 = subprocess.run([PY, '-B', HERE + '/indep_check_cuts.py', p, TAB, HERE + '/nc_' + name + '_indep.json'],
                        capture_output=True, text=True)
    ind = json.load(open(HERE + '/nc_' + name + '_indep.json')) if r2.returncode == 0 else None
    out = {'control': name,
           'verify_cuts_rc': r1.returncode,
           'verify_cuts_out': (r1.stdout.strip() or r1.stderr.strip().splitlines()[-1])[:300],
           'indep_rc': r2.returncode,
           'indep_failures': None if ind is None else ind['n_failures'],
           'indep_cuts_ok': None if ind is None else ind['cuts_psd_on_all_seven_planes']}
    print(json.dumps(out))
    return out


def find(word, d=None, h01=None):
    for i, c in enumerate(cuts['cuts']):
        if c['word'] == word and (d is None or [c['H'][k][k][0] for k in range(3)] == d) and \
                (h01 is None or c['H'][0][1] == h01):
            return i
    raise KeyError(word)


res = []
nc1 = copy.deepcopy(cuts)
for c in nc1['cuts']:
    for k in range(3):
        c['H'][k][k][0] -= 1
res.append(run('minus_identity', nc1))

nc2 = copy.deepcopy(cuts)
i0 = find([0, 1, 1, 1, 1, 1, 1], [-1, 0, 1])
nc2['cuts'][i0]['H'][2][2][0] -= 1
res.append(run('structured_h33_minus1', nc2))

nc3 = copy.deepcopy(cuts)
i3 = find([0, 0, 0, 0, 0, 0, 0], [-1, 0, 1], [-1, 0])
del nc3['cuts'][i3]
res.append(run('drop_structured_minus1', nc3))

nc4 = copy.deepcopy(cuts)
nc4['cuts'][i0]['word'] = [0, 2, 1, 1, 1, 1, 1]
res.append(run('structured_wrong_word', nc4))

nc5 = copy.deepcopy(cuts)
h = nc5['cuts'][i0]['H']
a, b = h[0][1]
h[0][1] = [a - b, -b]           # conj in Z[w]
a, b = h[1][0]
h[1][0] = [a - b, -b]
res.append(run('structured_conj_phase', nc5))
json.dump(res, open(HERE + '/negative_controls.json', 'w'), indent=1)
