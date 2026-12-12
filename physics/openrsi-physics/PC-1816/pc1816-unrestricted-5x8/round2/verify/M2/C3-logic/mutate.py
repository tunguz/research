#!/usr/bin/env python3
"""Verifier C3-logic: targeted mutations of the library certificates; both check_coinc.check (track)
and indep_check.verify (this folder) must reject every mutant that breaks a derivation step."""
import copy
import json
import os
import random
import sys

sys.dont_write_bytecode = True
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2/steered/coincident')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TRACK)
sys.path.insert(0, HERE)
import check_coinc as CK  # noqa: E402
import indep_check as IC  # noqa: E402


def track_ok(c):
    try:
        CK.check(c)
        return True
    except Exception:  # noqa: BLE001
        return False


def mine_ok(c):
    try:
        IC.verify(c)
        return True
    except Exception:  # noqa: BLE001
        return False


def mutants(c, rng):
    out = []
    facts = c['facts']
    perps = [i for i, f in enumerate(facts) if f['rule'] == 'perp']
    rels = [i for i, f in enumerate(facts) if f['type'] == 'REL' and f['rule'] == 'transfer']
    if perps:
        i = rng.choice(perps)
        m = copy.deepcopy(c); m['facts'][i]['k'] += 1; out.append(('perp_k+1', m))
        m = copy.deepcopy(c); m['facts'][i]['j'] += 1; out.append(('perp_j+1', m))
        m = copy.deepcopy(c); p = m['facts'][i]['premises']; p[0], p[2] = p[2], p[0]; out.append(('perp_swap_premises', m))
        if m['facts'][i]['indep']['kind'] == 'rel':
            m = copy.deepcopy(c); m['facts'][i]['indep'] = {'kind': 'noncoinc'}
            bb, cc = m['facts'][i]['pair']
            if [bb, cc] not in m['noncoincidences'] and [cc, bb] not in m['noncoincidences']:
                out.append(('indep_rel_to_noncoinc_unlisted', m))
    if rels:
        i = rng.choice(rels)
        m = copy.deepcopy(c); m['facts'][i]['m'] += 1; out.append(('transfer_m+1', m))
    if c['noncoincidences']:
        m = copy.deepcopy(c); m['noncoincidences'].pop(rng.randrange(len(m['noncoincidences']))); out.append(('drop_N', m))
    m = copy.deepcopy(c); m['edges'].pop(rng.randrange(len(m['edges']))); out.append(('drop_edge', m))
    m = copy.deepcopy(c); m['assumptions']['distinct_rays'] = True; out.append(('distinct_rays_flag', m))
    sets = [i for i, f in enumerate(facts) if f['rule'] == 'setting']
    i = rng.choice(sets)
    m = copy.deepcopy(c); m['facts'][i]['m'] = 0; out.append(('setting_m0', m))
    cr = c['contradiction']
    if cr['rule'] == 'positivity':
        other = [f['id'] for f in facts if f['type'] == 'PROP' and f['id'] != cr['prop']
                 and {tuple(f['a']), tuple(f['b'])} != {tuple(facts_by(c, cr['rel'])['a']), tuple(facts_by(c, cr['rel'])['b'])}]
        if other:
            m = copy.deepcopy(c); m['contradiction']['prop'] = rng.choice(other); out.append(('contra_other_prop', m))
    return out


def facts_by(c, fid):
    for f in c['facts']:
        if f['id'] == fid:
            return f
    raise KeyError(fid)


def main():
    rng = random.Random(7)
    d = os.path.join(TRACK, 'lib/P5_certs_v2')
    files = sorted(os.listdir(d))
    rng.shuffle(files)
    res = {}
    accepted_by_any = []
    for fn in files[:200]:
        c = json.load(open(os.path.join(d, fn)))
        assert track_ok(c) and mine_ok(c)
        for kind, m in mutants(c, rng):
            t, me = track_ok(m), mine_ok(m)
            r = res.setdefault(kind, {'tried': 0, 'track_rejected': 0, 'mine_rejected': 0})
            r['tried'] += 1
            r['track_rejected'] += (not t)
            r['mine_rejected'] += (not me)
            if t or me:
                accepted_by_any.append([fn, kind, t, me])
    out = {'by_kind': res, 'accepted_by_some_checker': accepted_by_any[:50], 'n_accepted': len(accepted_by_any)}
    json.dump(out, open(os.path.join(HERE, 'mutate.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1)[:3000])


if __name__ == '__main__':
    main()
