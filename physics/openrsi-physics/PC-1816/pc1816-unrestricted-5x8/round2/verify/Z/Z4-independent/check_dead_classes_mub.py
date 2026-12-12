#!/usr/bin/env python3
"""Supporting checks for claim Z4 (independent code; reuses only this folder's
check_pairsI_exact.py arithmetic).

 A. Completeness of "every new class alive at I": exact re-check of every dead-word
    certificate certs/dead_*.json (one word not excludable at G = I/3), with the
    configuration rebuilt exactly from round one's cfg_eis.json floats (repeated bases
    dropped by exact ray-set equality).  A dead word means no game at I with any number
    of Bob settings.  Bookkeeping: every new class either has a valid dead certificate or
    one of the pairsI certificates.
 B. Class membership (numerical): every member of every class is mapped onto the class
    representative's ray configuration by a monomial unitary (coordinate permutation and
    diagonal phases), possibly composed with complex conjugation.  The lower bound at
    G = I/3 is invariant under any unitary or antiunitary change of Alice's vectors, so the
    bounds of the 15 pairsI classes hold for all their members.
 C. The 4-MUB class eis3_0:Z6c_02_o3: exact check that its 4 bases are pairwise mutually
    unbiased (|u^H v|^2 = |u|^2 |v|^2 / 3 in exact Z[omega] arithmetic).
"""
import glob
import itertools
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_pairsI_exact as E  # noqa: E402  (this folder's own exact arithmetic)

ROOT = E.ROOT
CERTDIR = E.CERTDIR
CLASSES = os.path.join(ROOT, 'round2', 'phasecopy', 'data', 'z6c_classes.json')


def same_ray(a, b):
    return E.parallel(a, b)


def distinct_exact_bases(bases):
    out = []
    for B in bases:
        if not any(all(any(same_ray(u, v) for v in C) for u in B) for C in out):
            out.append(B)
    return out


def check_dead(path, cfgs):
    d = json.load(open(path))
    cfg = cfgs[d['rep']]
    bases, ferr = E.build_exact_config(cfg)
    bases = distinct_exact_bases(bases)
    assert len(bases) == d['m'], (path, len(bases), d['m'])
    w = d['word']
    assert len(w) == len(bases)
    H = E.parse_H(d['H'])
    tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
    res = {}
    for convention in ('rays=u (track)', 'steered rays=conj(u) with conj(H)'):
        if convention.startswith('rays=u'):
            rays = [bases[x][w[x]] for x in range(len(w))]
            HH = H
        else:
            rays = [E.vconj(bases[x][w[x]]) for x in range(len(w))]
            HH = [[E.conj(H[i][j]) for j in range(3)] for i in range(3)]
        ok = tr < 0
        for a in rays:
            okp, _ = E.psd_on_plane(HH, a)
            ok = ok and okp
        res[convention] = ok
    return d['class'], d['rep'], res, ferr


def np_config(cfg):
    out = []
    for B in cfg['alice']:
        out.append([np.array([complex(re, im) for re, im in v]) for v in B])
    return out


def ray_eq(u, v, tol=1e-8):
    return abs(abs(np.vdot(u, v)) - np.linalg.norm(u) * np.linalg.norm(v)) < tol


def config_eq(A, B):
    def dist(C):
        out = []
        for b in C:
            if not any(all(any(ray_eq(u, v) for v in c) for u in b) for c in out):
                out.append(b)
        return out
    A, B = dist(A), dist(B)
    if len(A) != len(B):
        return False
    for b in A:
        if not any(all(any(ray_eq(u, v) for v in c) for u in b) for c in B):
            return False
    return True


def find_monomial_map(M, R):
    """Search perm x conj x diagonal phases mapping member M onto rep R (numerical)."""
    Rvecs = [v / np.linalg.norm(v) for b in R for v in b]
    for perm in itertools.permutations(range(3)):
        P = np.eye(3)[list(perm)]
        for cj in (False, True):
            Mt = [[(P @ (np.conj(v) if cj else v)) for v in b] for b in M]
            Mvecs = [v / np.linalg.norm(v) for b in Mt for v in b]
            # candidate phases for coordinates 1 and 2 relative to 0
            cands = {1: set(), 2: set()}
            for k in (1, 2):
                for u in Mvecs:
                    if abs(u[0]) < 1e-9 or abs(u[k]) < 1e-9:
                        continue
                    for r in Rvecs:
                        if np.allclose(np.abs(r), np.abs(u), atol=1e-9):
                            ph = (r[k] / r[0]) / (u[k] / u[0])
                            cands[k].add((round(ph.real, 9), round(ph.imag, 9)))
                if not cands[k]:
                    cands[k].add((1.0, 0.0))
            for p1 in cands[1]:
                for p2 in cands[2]:
                    D = np.diag([1, complex(*p1), complex(*p2)])
                    Mm = [[D @ v for v in b] for b in Mt]
                    if config_eq(Mm, R):
                        return {'perm': list(perm), 'conj': cj,
                                'phases_deg': [0.0, float(np.degrees(np.angle(complex(*p1)))),
                                               float(np.degrees(np.angle(complex(*p2))))]}
    return None


def main():
    cfgs = {c['name']: c for c in json.load(open(E.CFG))}
    out = {}
    # A. dead certificates
    dead = {}
    for f in sorted(glob.glob(os.path.join(CERTDIR, 'dead_*.json'))):
        cls, rep, res, ferr = check_dead(f, cfgs)
        dead[cls] = {'file': os.path.basename(f), 'rep': rep, 'ok_by_convention': res, 'float_err': ferr}
    n_dead_ok = sum(1 for v in dead.values() if v['ok_by_convention']['rays=u (track)']
                    and v['ok_by_convention']['steered rays=conj(u) with conj(H)'])
    print('dead certs:', len(dead), 'ok (both conventions):', n_dead_ok, flush=True)
    out['dead'] = {'n_files': len(dead), 'n_ok_both_conventions': n_dead_ok,
                   'failed': [v for v in dead.values()
                              if not all(v['ok_by_convention'].values())]}

    # bookkeeping with the class list and results.json 'new' flags
    classes = json.load(open(CLASSES))
    res = json.load(open(os.path.join(ROOT, 'round2', 'phasecopy', 'results.json')))
    newflag = {c['class']: c['new'] for c in res['classes']}
    pairs_classes = {}
    for f in sorted(glob.glob(os.path.join(CERTDIR, 'pairsI_*.json'))):
        d = json.load(open(f))
        rep = [c for c in classes if c['rep'].startswith(d['name'] + '_o')]
        assert len(rep) == 1
        pairs_classes[rep[0]['class']] = (os.path.basename(f), d['lower_bound_settings'])
    uncovered_new = [c['class'] for c in classes if newflag[c['class']]
                     and c['class'] not in dead and c['class'] not in pairs_classes]
    print('new classes:', sum(newflag.values()), 'new with valid dead cert:',
          sum(1 for c in dead if newflag[c] and all(dead[c]['ok_by_convention'].values())),
          'new with pairsI:', sum(1 for c in pairs_classes if newflag[c]),
          'uncovered new:', uncovered_new, flush=True)
    print('pairsI classes:', {c: pairs_classes[c] for c in sorted(pairs_classes)},
          'new flags:', {c: newflag[c] for c in sorted(pairs_classes)}, flush=True)
    out['bookkeeping'] = {
        'n_classes': len(classes), 'n_new': sum(newflag.values()),
        'new_with_valid_dead_cert': sum(1 for c in dead if newflag[c] and all(dead[c]['ok_by_convention'].values())),
        'new_with_pairsI': sorted(c for c in pairs_classes if newflag[c]),
        'old_with_pairsI': sorted(c for c in pairs_classes if not newflag[c]),
        'uncovered_new': uncovered_new,
        'pairsI_classes': {str(c): pairs_classes[c] for c in sorted(pairs_classes)},
        'n_configs_in_classes': sum(c['n_members'] for c in classes),
        'distinct_member_names': len({m for c in classes for m in c['members']}),
    }

    # B. class membership (all classes; pairsI classes reported separately)
    memb = {}
    bad = []
    for c in classes:
        R = np_config(cfgs[c['rep']])
        for mname in c['members']:
            mp = find_monomial_map(np_config(cfgs[mname]), R)
            memb[mname] = mp
            if mp is None:
                bad.append((c['class'], mname))
    n_cfg = len(memb)
    print('membership: configs checked', n_cfg, 'without monomial(+conj) map to rep:', bad, flush=True)
    out['membership'] = {'n_members_checked': n_cfg, 'no_map_found': bad,
                         'pairsI_class_members': {str(c['class']): {m: memb[m] for m in c['members']}
                                                  for c in classes if c['class'] in pairs_classes}}

    # C. MUB exactness
    bases, _ = E.build_exact_config(cfgs['eis3_0:Z6c_02_o3'])
    mub_ok = len(bases) == 4
    for x1 in range(4):
        for x2 in range(x1 + 1, 4):
            for u in bases[x1]:
                for v in bases[x2]:
                    nu = E.herm_ip(u, u)[0]
                    nv = E.herm_ip(v, v)[0]
                    ip = E.herm_ip(u, v)
                    if 3 * E.norm(ip) != nu * nv:
                        mub_ok = False
    print('4-MUB exact:', mub_ok, flush=True)
    out['mub_eis3_0:Z6c_02_o3_exact_mutually_unbiased'] = mub_ok
    json.dump(out, open(os.path.join(HERE, 'results_support.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
