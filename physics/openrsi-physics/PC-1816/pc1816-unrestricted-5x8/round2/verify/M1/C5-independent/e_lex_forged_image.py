#!/usr/bin/env python3
"""C5 check E: a stronger lazy-clause control for lex_premise_m1.py.  The track's forged-lazy control (and C's)
fails only on the count check len(lazy_images) == len(lazy).  Here the state copy (written in our folder) lists a
fake 4-setting 'core' and one lazy_images entry with an explicit relabelling, so the count matches and the IMAGE
check itself is exercised:
 (a) lazy clause = the true image (own computation)            -> expect PREMISES HOLD (positive control)
 (b) lazy clause = the image with one edge replaced              -> expect FAIL
 (c) lazy clause = the image, but the recorded relabel is another one -> expect FAIL
Writes e_lex_forged_image.json."""
import json
import os
import shutil
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c5util as U

SRC = os.path.join(U.PROOF, 'P4B11_M1')
STATE = os.path.join(U.TRACK, 'runs', 'p4b11', 'state.json')
LEX = os.path.join(U.TRACK, 'lex_premise_m1.py')


def main():
    cl, secs, vm, inv = U.load(SRC)
    nv = U.header_nv(SRC + '.cnf.gz')
    core = [((0, 0), (1, 0)), ((1, 1), (2, 0)), ((2, 1), (3, 0)), ((3, 1), (0, 1))]
    sig = {0: 1, 1: 2, 2: 3, 3: 0}
    pis = {0: [1, 0, 2], 1: [0, 2, 1], 2: [2, 1, 0], 3: [0, 1, 2]}
    img = sorted(tuple(sorted(((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])))) for u, v in core)
    good = [-inv[('e',) + e] for e in img]
    e0 = img[0]
    alt = ('e', e0[0], (e0[1][0], (e0[1][1] + 1) % 3))
    bad = [-inv[alt]] + good[1:]
    st = json.load(open(STATE))
    st['cores'] = [[[list(u), list(v)] for u, v in core]]
    rel_true = {'settings': {str(k): v for k, v in sig.items()}, 'outcomes': {str(k): v for k, v in pis.items()}}
    rel_other = {'settings': {str(k): k for k in range(4)}, 'outcomes': {str(k): [0, 1, 2] for k in range(4)}}
    res = {}
    for tag, clause, rel in [('a_true_image', good, rel_true), ('b_one_edge_changed', bad, rel_true),
                             ('c_wrong_recorded_relabel', good, rel_other)]:
        st2 = dict(st)
        st2['lazy_images'] = [{'core': 0, 'relabel': rel}]
        sp = os.path.join(U.TMP, f'E_state_{tag}.json')
        json.dump(st2, open(sp, 'w'))
        name = os.path.join(U.TMP, 'E_' + tag)
        U.write_cnf(name + '.cnf.gz', [list(c) for c in cl] + [clause], nv)
        json.dump([[s, n + 1 if s == 'lazy' else n] for s, n in secs], open(name + '.sections.json', 'w'))
        shutil.copy(SRC + '.varmap.json.gz', name + '.varmap.json.gz')
        shutil.copy(SRC + '.json', name + '.json')
        t0 = time.time()
        r = subprocess.run([U.PY, LEX, name, sp], capture_output=True, text=True)
        lines = r.stdout.strip().splitlines() or ['']
        res[tag] = {'last_line': lines[-1], 'lazy_line': [l for l in lines if l.startswith('3. lazy')][:1],
                    'full_line': [l for l in lines if l.startswith('3b.')][:1],
                    'stderr_tail': r.stderr.strip().splitlines()[-3:], 'seconds': round(time.time() - t0, 1)}
        print(tag, res[tag], flush=True)
        os.remove(name + '.cnf.gz')
    res['expected'] = {'a_true_image': 'HOLD', 'b_one_edge_changed': 'FAIL', 'c_wrong_recorded_relabel': 'FAIL'}
    res['as_expected'] = (res['a_true_image']['last_line'].endswith('HOLD') and
                          res['b_one_edge_changed']['last_line'].endswith('FAIL') and
                          res['c_wrong_recorded_relabel']['last_line'].endswith('FAIL'))
    json.dump(res, open(os.path.join(U.OUT, 'e_lex_forged_image.json'), 'w'), indent=1)
    print('done', res['as_expected'])


if __name__ == '__main__':
    main()
