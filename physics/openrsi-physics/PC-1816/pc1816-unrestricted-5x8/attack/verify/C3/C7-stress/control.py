"""Positive/negative controls for the Farkas-certificate machinery:
pairs of words excluded by the SAME explicit setting must admit NO certificate
(margin t <= 0), and the oracle must call them feasible."""
import json, random
import geom as g, feas
d = json.load(open('uniq_groups.json'))
random.seed(1)
res = []
for k, ex in enumerate(d['excl']):
    for _ in range(3):
        u, v = random.sample(ex, 2)
        t, Y, Ls, Ps = feas.certificate([u, v])
        f = feas.feasible([u, v])
        res.append({'setting': k, 'pair': [g.WORDS[u], g.WORDS[v]], 'cert_margin': t, 'oracle_feasible': f})
        print(k, g.WORDS[u], g.WORDS[v], 'margin %.3g' % t, 'feasible', f, flush=True)
print('controls ok:', all(r['cert_margin'] <= 1e-7 and r['oracle_feasible'] for r in res))
json.dump(res, open('control_result.json', 'w'), indent=1)
