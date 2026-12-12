#!/usr/bin/env python3
"""C5-logic r2: (1) compare the from-scratch re-runs in r2/runs/ with track B2's archived replicates
(cores, candidates, groups, certificates, decompressed CNF and DRAT text); (2) negative controls for
r2_cnf_audit's orbit comparison (it must flag a dropped core and an injected non-orbit clause).
Writes r2_compare_and_controls.json.
"""
import gzip
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
B2 = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'exact', 'cegar4x11'))
sys.path.insert(0, HERE)
sys.path.insert(0, B2)
import b2util as U  # noqa: E402
import r2_cnf_audit as A  # noqa: E402

NAMES = ('rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3')


def gzhash(p):
    h = hashlib.sha256()
    with gzip.open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def compare(name):
    a_dir = os.path.join(B2, 'runs', name)
    b_dir = os.path.join(HERE, 'runs', name)
    if not os.path.exists(os.path.join(b_dir, 'state.json')):
        return {'run': name, 'missing_rerun': True}
    sa = json.load(open(os.path.join(a_dir, 'state.json')))
    sb = json.load(open(os.path.join(b_dir, 'state.json')))
    rec = {'run': name, 'result': [sa['result'], sb['result']], 'n_cores': [len(sa['cores']), len(sb['cores'])],
           'cores_equal': sa['cores'] == sb['cores'],
           'candidates_equal': [e['candidate'] for e in sa['log']] == [e['candidate'] for e in sb['log']],
           'groups_equal': [e['groups'] for e in sa['log']] == [e['groups'] for e in sb['log']],
           'how_equal': [c['how'] for c in sa['core_info']] == [c['how'] for c in sb['core_info']]}
    ca = sorted(os.listdir(os.path.join(a_dir, 'certificates')))
    cb = sorted(os.listdir(os.path.join(b_dir, 'certificates')))
    rec['certificates_equal'] = ca == cb and all(
        json.load(open(os.path.join(a_dir, 'certificates', f))) == json.load(open(os.path.join(b_dir, 'certificates', f)))
        for f in ca)
    for kind in ('cnf', 'drat'):
        pa = os.path.join(a_dir, 'proof', f'P4B11_{name}.{kind}.gz')
        pb = os.path.join(b_dir, 'proof', f'P4B11_{name}.{kind}.gz')
        rec[f'{kind}_text_equal'] = os.path.exists(pb) and gzhash(pa) == gzhash(pb)
    return rec


def controls():
    """Run the orbit comparison of r2_cnf_audit on doctored inputs (in memory)."""
    import itertools
    name = 'rep_cadical195_s1'
    d = os.path.join(B2, 'runs', name)
    st = json.load(open(os.path.join(d, 'state.json')))
    P = st['P']
    import graph_sat as GS
    import symbreak
    cnf, pool, V, cross = GS.build(P, st['B'], None, True, False)
    edge_id = {(min(u, v), max(u, v)): pool.obj2id[('e', min(u, v), max(u, v))] for u, v in cross}
    inv = {vid: e for e, vid in edge_id.items()}
    nb = len(cnf.clauses)
    nl = len(symbreak.clauses(P, lambda u, v: edge_id[(min(u, v), max(u, v))], pool))
    clauses = []
    with gzip.open(os.path.join(d, 'proof', f'P4B11_{name}.cnf.gz'), 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            clauses.append([int(x) for x in line.split()][:-1])
    rest = {frozenset(inv[-l] for l in c) for c in clauses[nb + nl:]}
    cores = [U.edges_from_json(C) for C in st['cores']]
    out = {}
    # (a) drop the last core: its orbit-only clauses must show up as "not in the orbit union"
    union_wo = set()
    for C in cores[:-1]:
        union_wo |= A.my_orbit(C, P)
    out['drop_last_core_rest_minus_orbits'] = len(rest - union_wo)
    # (b) inject a clause blocking a single cross edge (no certified core has < 5 edges)
    fake = frozenset([cross[0] if cross[0][0] < cross[0][1] else (cross[0][1], cross[0][0])])
    union = union_wo | A.my_orbit(cores[-1], P)
    out['inject_fake_rest_minus_orbits'] = len((rest | {fake}) - union)
    out['undoctored_rest_minus_orbits'] = len(rest - union)
    out['controls_pass'] = (out['drop_last_core_rest_minus_orbits'] > 0 and out['inject_fake_rest_minus_orbits'] == 1
                            and out['undoctored_rest_minus_orbits'] == 0)
    return out


def main():
    res = {'compare': [compare(n) for n in NAMES], 'cnf_audit_controls': controls()}
    for r in res['compare']:
        print(json.dumps(r), flush=True)
    print(json.dumps(res['cnf_audit_controls']), flush=True)
    with open(os.path.join(HERE, 'r2_compare_and_controls.json'), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
