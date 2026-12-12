#!/usr/bin/env python3
"""Step 1 of track Z: deduplicate the 400 Z6c configurations of
attack/povm/families/data/cfg_eis.json (300 order-6 + 100 order-3; the queue
files cfg_queue1/2.json hold identical copies of 300/36 of them).

  * rebuild every configuration from its seed and generator and check it
    against the stored floats;
  * distinct bases (m);
  * classes up to monomial unitaries P diag(e^{i phi}) and complex
    conjugation (explicit maps found and re-checked);
  * coarser classes up to arbitrary unitaries/antiunitaries;
  * equivalences with every configuration that round one actually evaluated
    (has a record in a results file of attack/povm/families/data).
Writes data/z6c_classes.json.  No SDPs; floating-point ray matching (tol 1e-7).
"""
import glob
import json
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM  # noqa: E402


def main():
    t0 = time.time()
    seeds = CM.load_seeds()
    cfg_eis = json.load(open(os.path.join(CM.FAM, 'data', 'cfg_eis.json')))
    z6 = [c for c in cfg_eis if ':Z6c_' in c['name']]
    rows = []
    for c in z6:
        nm = c['name']
        sname, var = nm.split(':')
        si = int(sname.split('_')[1])
        ab = var.split('_')[1]
        a, b = int(ab[0]), int(ab[1])
        order = int(var.split('_o')[1])
        al_file = CM.to_alice(c['alice'])
        al_mine = CM.z6c_config(CM.seed_matrix(seeds[si]), a, b)
        assert CM.bases_match(CM.distinct_bases(al_file), CM.distinct_bases(al_mine)), nm
        al = CM.distinct_bases(al_mine)
        rows.append({'name': nm, 'seed': si, 'k': seeds[si]['k'], 'gen': [a, b], 'order': order,
                     'm': len(al), 'al': al})
    print('configs', len(rows), 'rebuilt and matched; %.1fs' % (time.time() - t0), flush=True)

    # ---- monomial classes
    groups = {}
    for i, r in enumerate(rows):
        groups.setdefault(CM.mono_invariant(r['al']), []).append(i)
    cls_of = [None] * len(rows)
    classes = []
    for key, idx in groups.items():
        reps = []
        for i in idx:
            hit = None
            for ci in reps:
                mp = CM.find_monomial(rows[classes[ci]['rep']]['al'], rows[i]['al'])
                if mp is not None:
                    hit = (ci, mp)
                    break
            if hit is None:
                classes.append({'rep': i, 'members': [rows[i]['name']], 'maps': {rows[i]['name']: 'identity'}})
                reps.append(len(classes) - 1)
                cls_of[i] = len(classes) - 1
            else:
                ci, mp = hit
                classes[ci]['members'].append(rows[i]['name'])
                classes[ci]['maps'][rows[i]['name']] = mp
                cls_of[i] = ci
    print('monomial classes', len(classes), '%.1fs' % (time.time() - t0), flush=True)

    # ---- unitary (+antiunitary) classes of the monomial classes
    ugroups = {}
    for ci, c in enumerate(classes):
        ugroups.setdefault(CM.invariant(rows[c['rep']]['al']), []).append(ci)
    ucls = [None] * len(classes)
    ureps = []
    for key, cis in ugroups.items():
        local = []
        for ci in cis:
            hit = None
            for uj in local:
                mp = CM.find_unitary(rows[classes[ureps[uj]]['rep']]['al'], rows[classes[ci]['rep']]['al'])
                if mp is not None:
                    hit = (uj, mp)
                    break
            if hit is None:
                ureps.append(ci)
                local.append(len(ureps) - 1)
                ucls[ci] = len(ureps) - 1
                classes[ci]['unitary_equiv_to_class'] = None
            else:
                uj, mp = hit
                ucls[ci] = uj
                classes[ci]['unitary_equiv_to_class'] = ureps[uj]
                classes[ci]['unitary_map'] = mp
    print('unitary classes', len(ureps), '%.1fs' % (time.time() - t0), flush=True)

    # ---- evaluated configurations of round one
    cfgs = {}
    for f in glob.glob(os.path.join(CM.FAM, 'data', 'cfg_*.json')):
        for c in json.load(open(f)):
            cfgs.setdefault(c['name'], c)
    evaluated = {}
    for f in glob.glob(os.path.join(CM.FAM, 'data', '*.jsonl')):
        for line in open(f):
            try:
                r = json.loads(line)
            except Exception:
                continue
            if 'name' in r:
                evaluated.setdefault(r['name'], []).append(os.path.basename(f))
    for f in glob.glob(os.path.join(CM.FAM, 'data', 'cgsym_*.json')) + glob.glob(os.path.join(CM.FAM, 'data', 'farley_*.json')):
        try:
            r = json.load(open(f))
        except Exception:
            continue
        if isinstance(r, dict) and 'name' in r:
            evaluated.setdefault(r['name'], []).append(os.path.basename(f))
    ev_names = [n for n in evaluated if n in cfgs and ':Z6c_' not in n]
    print('evaluated configs with a stored configuration', len(ev_names), flush=True)
    ev_inv = {}
    ev_al = {}
    for n in ev_names:
        al = CM.distinct_bases(CM.to_alice(cfgs[n]['alice']))
        ev_al[n] = al
        ev_inv.setdefault(CM.invariant(al), []).append(n)
    for ci, c in enumerate(classes):
        r = rows[c['rep']]
        cands = ev_inv.get(CM.invariant(r['al']), [])
        mono, uni = [], []
        for n in cands:
            has_std = any(CM.bases_match([B], [[np.eye(3, dtype=complex)[k] for k in range(3)]]) for B in ev_al[n])
            mp = CM.find_monomial(ev_al[n], r['al']) if has_std else None
            if mp is not None:
                mono.append({'name': n, 'files': sorted(set(evaluated[n])), 'map': mp})
                continue
            up = CM.find_unitary(r['al'], ev_al[n])
            if up is not None:
                uni.append({'name': n, 'files': sorted(set(evaluated[n])), 'map': up})
        c['evaluated_monomial_equiv'] = mono
        c['evaluated_unitary_equiv'] = uni
    out = []
    for ci, c in enumerate(classes):
        r = rows[c['rep']]
        out.append({'class': ci, 'rep': r['name'], 'seed': r['seed'], 'k': r['k'], 'gen': r['gen'], 'order': r['order'],
                    'm': r['m'], 'n_members': len(c['members']), 'members': c['members'], 'maps': c['maps'],
                    'unitary_equiv_to_class': c.get('unitary_equiv_to_class'), 'unitary_map': c.get('unitary_map'),
                    'evaluated_monomial_equiv': c['evaluated_monomial_equiv'],
                    'evaluated_unitary_equiv': c['evaluated_unitary_equiv']})
    outp = os.path.join(CM.HERE, 'data', 'z6c_classes.json')
    json.dump(out, open(outp, 'w'), indent=1, default=str)
    # summary
    import collections
    cnt = collections.Counter()
    for o in out:
        new = not o['evaluated_monomial_equiv'] and not o['evaluated_unitary_equiv']
        cnt[(o['m'], 'new' if new else 'equiv-to-evaluated', 'unitary-rep' if o['unitary_equiv_to_class'] is None else 'unitary-dup')] += 1
    for k, v in sorted(cnt.items()):
        print(v, k)
    print('wrote', outp, '%.1fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
