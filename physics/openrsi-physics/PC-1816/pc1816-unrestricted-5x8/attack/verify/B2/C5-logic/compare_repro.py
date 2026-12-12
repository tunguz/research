#!/usr/bin/env python3
"""C5 verifier: compare the re-run replicates (this folder) with track B2's originals:
cores / candidates / groups in state.json, certificate JSON (minus volatile fields), and the
decompressed CNF and DRAT proof (SHA-256).  usage: compare_repro.py OUT_JSON"""
import gzip, hashlib, json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
B2 = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'exact', 'cegar4x11'))
res = {}
for name in ['rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3']:
    a = os.path.join(B2, 'runs', name); b = os.path.join(HERE, 'runs', name)
    if not os.path.exists(os.path.join(b, 'drup_check.log')):
        res[name] = 'not finished'; continue
    sa, sb = json.load(open(os.path.join(a, 'state.json'))), json.load(open(os.path.join(b, 'state.json')))
    r = {'cores_equal': sa['cores'] == sb['cores'],
         'candidates_equal': [e['candidate'] for e in sa['log']] == [e['candidate'] for e in sb['log']],
         'groups_equal': [e['groups'] for e in sa['log']] == [e['groups'] for e in sb['log']],
         'n_cores': (len(sa['cores']), len(sb['cores'])), 'result': (sa['result'], sb['result'])}
    ce = True
    for ci in sa['core_info']:
        ca = json.load(open(os.path.join(a, 'certificates', ci['cert_file'])))
        cb = json.load(open(os.path.join(b, 'certificates', ci['cert_file'])))
        ce &= ca == cb
    r['certificates_equal'] = ce
    for kind in ('cnf', 'drat'):
        h = []
        for d in (a, b):
            with gzip.open(os.path.join(d, 'proof', f'P4B11_{name}.{kind}.gz'), 'rb') as f:
                h.append(hashlib.sha256(f.read()).hexdigest())
        r[f'{kind}_sha256'] = h
        r[f'{kind}_equal'] = h[0] == h[1]
    r['drup_logs'] = [open(os.path.join(d, 'drup_check.log')).read().strip().splitlines()[-1] for d in (a, b)]
    res[name] = r
    print(name, json.dumps({k: v for k, v in r.items() if not k.endswith('sha256')}), flush=True)
json.dump(res, open(sys.argv[1], 'w'), indent=1)
