"""Max |T cap O| over POVM-excludable T at G = I, for every word orbit O
(36-element symmetry group), by complete best-first pricing with mu = 1_O.
Numerical (Clarabel SOCP certificates, robustified).  Gives the bounds |O|/max."""
import sys, time, json, numpy as np, core
eng = core.Engine()
out = []
t0 = time.time()
for oi, o in enumerate(eng.orbits):
    mu = np.zeros(eng.nb); mu[o] = 1
    r = eng.price(mu, 0.5, time_limit=600)
    rec = {'orbit': oi, 'size': len(o), 'rep': list(eng.C.words[o[0]]), 'max': r['max'], 'U': r['U'], 'complete': r['complete'],
           'nodes': r['nodes'], 'bound': len(o) / r['U']}
    out.append(rec)
    print(json.dumps(rec), '%.0fs' % (time.time() - t0), flush=True)
json.dump(out, open('orbit_scan.json', 'w'), indent=1)
