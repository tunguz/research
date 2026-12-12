#!/usr/bin/env python3
"""Supplementary checks for claim Z6 (reads the track's data as data only):
  1. apply every monomial map recorded in z6c_classes.json (convention of the
     track: v -> diag(e^{i phi}) P conj^c(v), P = eye[perm]) to the class
     representative / evaluated configuration and compare with the target as sets
     of bases (float, tol 1e-7) -- checks the recorded evidence itself;
  2. every old class has an EXACT monomial equivalence to an evaluated round-one
     configuration (from roundone_equiv.json) and that configuration's record in
     the result file is an actual evaluation (has a verdict/bound field, no error);
  3. the census's three 'new' three-basis configurations are exactly the members
     of the class equivalent to mubF6_s2:000|003; the order-3 classes all have a
     Z3c equivalent.
Writes track_maps.json."""
import collections
import glob
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
FAM = os.path.join(ROOT, 'attack', 'povm', 'families')
TRACK = os.path.join(ROOT, 'round2', 'phasecopy', 'data', 'z6c_classes.json')


def fc(spec):
    return [[np.array([complex(*z) for z in v]) for v in B] for B in spec]


def same_set(A, B, tol=1e-7):
    def P(v):
        v = v / np.linalg.norm(v)
        return np.outer(v, v.conj())
    A = [[P(v) for v in X] for X in A]
    B = [[P(v) for v in X] for X in B]
    def dist(X, Y):
        return all(min(np.abs(p - q).max() for q in Y) < tol for p in X)
    dA, dB = [], []
    for X in A:
        if not any(dist(X, Y) for Y in dA):
            dA.append(X)
    for X in B:
        if not any(dist(X, Y) for Y in dB):
            dB.append(X)
    if len(dA) != len(dB):
        return False
    used = set()
    for X in dA:
        j = next((j for j, Y in enumerate(dB) if j not in used and dist(X, Y)), None)
        if j is None:
            return False
        used.add(j)
    return True


def apply(mp, al):
    if mp == 'identity':
        return al
    Pm = np.eye(3)[mp['perm']]
    D = np.diag(np.exp(1j * np.array(mp['phases'], dtype=float)))
    return [[D @ (Pm @ (np.conj(v) if mp['conj'] else v)) for v in X] for X in al]


def main():
    track = json.load(open(TRACK))
    cfgs = {}
    for f in sorted(glob.glob(os.path.join(FAM, 'data', 'cfg_*.json'))):
        for c in json.load(open(f)):
            cfgs.setdefault(c['name'], c['alice'])
    bad_member, bad_eval, n_member, n_eval = [], [], 0, 0
    for c in track:
        rep = fc(cfgs[c['rep']])
        for nm, mp in c['maps'].items():
            n_member += 1
            if not same_set(apply(mp, rep), fc(cfgs[nm])):
                bad_member.append((c['class'], nm))
        for e in c['evaluated_monomial_equiv']:
            n_eval += 1
            if not same_set(apply(e['map'], fc(cfgs[e['name']])), rep):
                bad_eval.append((c['class'], e['name']))
    print('recorded member maps checked:', n_member, 'failing:', bad_member)
    print('recorded evaluated-monomial maps checked:', n_eval, 'failing:', bad_eval)

    eq = json.load(open(os.path.join(HERE, 'roundone_equiv.json')))
    no_exact = []
    rec_kinds = collections.Counter()
    for r in eq['old_detail']:
        ok = False
        for ch in r['checks']:
            if ch['kind'] == 'monomial' and all(v.get('monomial_exact') for v in ch['versions']) and ch['evaluated_confirmed']:
                ok = True
                # inspect one record
                for fn, has in ch['records'].items():
                    if not has:
                        continue
                    p = os.path.join(FAM, 'data', fn)
                    recs = []
                    if fn.endswith('.jsonl'):
                        for line in open(p):
                            try:
                                x = json.loads(line)
                            except Exception:
                                continue
                            if x.get('name') == ch['name']:
                                recs.append(x)
                    else:
                        x = json.load(open(p))
                        if isinstance(x, dict) and x.get('name') == ch['name']:
                            recs.append(x)
                    for x in recs:
                        kind = ('err' if x.get('err') else
                                'verdict' if 'verdict' in x else
                                'lb' if ('lb' in x or 'lp' in x or 'farley' in x or 'best_lb' in x) else 'other')
                        rec_kinds[kind] += 1
        if not ok:
            no_exact.append(r['class'])
    print('old classes without an exact monomial equivalence to an evaluated configuration:', no_exact)
    print('record kinds of those evaluated configurations:', dict(rec_kinds))

    census = json.load(open(os.path.join(ROOT, 'attack', 'verify', 'C3', 'C1-coverage', 'data', 'z6c_census.json')))
    c3new = sorted(r['name'] for r in census if r['m'] == 3 and not r['identical_to'])
    cls2 = [c for c in track if any(e['name'] == 'mubF6_s2:000|003' for e in c['evaluated_monomial_equiv'])]
    print('census 3-basis "new":', c3new, '; class equivalent to mubF6_s2:000|003:', [sorted(c['members']) for c in cls2])
    o3 = [c for c in track if all(m.endswith('_o3') for m in c['members'])]
    o3_noz3 = [c['class'] for c in o3 if not any(':Z3c_' in e['name'] for e in c['evaluated_monomial_equiv'])]
    mixed = [c['class'] for c in track if len({m[-2:] for m in c['members']}) > 1]
    print('classes made only of order-3 configurations:', len(o3), 'members', sum(c['n_members'] for c in o3),
          '; without a Z3c monomial equivalent:', o3_noz3, '; classes mixing orders:', mixed)
    json.dump({'member_maps_checked': n_member, 'member_maps_failing': bad_member,
               'evaluated_maps_checked': n_eval, 'evaluated_maps_failing': bad_eval,
               'old_classes_without_exact_monomial_equiv': no_exact, 'record_kinds': dict(rec_kinds),
               'census_three_basis_new': c3new, 'class_of_mubF6_s2_000_003': [sorted(c['members']) for c in cls2],
               'order3_classes': len(o3), 'order3_members': sum(c['n_members'] for c in o3),
               'order3_without_Z3c': o3_noz3, 'classes_mixing_orders': mixed},
              open(os.path.join(HERE, 'track_maps.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
