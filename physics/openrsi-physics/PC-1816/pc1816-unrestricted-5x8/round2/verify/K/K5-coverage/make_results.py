#!/usr/bin/env python3
"""Collect the K5 audit results into results.json (partial results allowed)."""
import json, os, re
HERE = os.path.dirname(os.path.abspath(__file__))
R = lambda *p: os.path.join(HERE, *p)
def load(p):
    try:
        return json.load(open(p))
    except Exception as e:
        return None
def parse_log(p):
    recs = []
    if not os.path.exists(p):
        return recs
    for line in open(p):
        m = re.match(r'^(\w+) (\{.*\})$', line.strip())
        if m:
            try:
                d = json.loads(m.group(2)); d['label'] = m.group(1); recs.append(d)
            except Exception:
                pass
        elif ' BEST exact ' in line:
            recs.append(dict(best_line=line.strip()))
    return recs
out = dict(claim='K5', lens='coverage/completeness audit of the vertex_search negative search')
out['repro_conj_only'] = open(R('logs', 'repro_conj_only.log')).read().splitlines()
out['repro_spectrum_0'] = {k: v for k, v in (load(R('repro', 'results', 'repro_spectrum_0.json')) or {}).items() if k != 'runs'}
rs = (load(R('repro', 'results', 'repro_spectrum_0.json')) or {}).get('runs', [])
out['repro_spectrum_0_runs'] = [{k: v for k, v in r.items() if k != 'x'} for r in rs]
out['selftest'] = load(R('results', 'selftest.json'))
tr = load(R('results', 'two_row_exact.json')) or {}
out['two_row_exhaustive'] = {k: {kk: vv for kk, vv in v.items() if kk not in ('validation', 'per_a_profile_every_100')}
                             for k, v in tr.items()}
for name in ('A', 'C'):
    d = load(R('results', 'indep_%s.json' % name))
    if d:
        out['indep_' + name] = [{k: v for k, v in sp.items() if k != 'runs'} | {
            'runs': [{k: v for k, v in r.items() if k not in ('x', 'frame_p_h_t')} for r in sp['runs']]} for sp in d['spectra']]
    out['indep_%s_log_records' % name] = parse_log(R('logs', 'indep_%s.log' % name))
out['indep_B_killed_partial_log'] = parse_log(R('logs', 'indep_B_partial_killed.log'))
json.dump(out, open(R('results.json'), 'w'), indent=1, default=float)
print('written', R('results.json'))
