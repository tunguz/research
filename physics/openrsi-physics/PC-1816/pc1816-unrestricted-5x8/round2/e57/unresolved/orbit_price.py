import sys, time, json, numpy as np, core
eng = core.Engine()
orbs = [int(t) for t in sys.argv[1].split(',')]
mu = np.zeros(eng.nb)
for o in orbs:
    mu[eng.orbits[o]] = 1
tl = float(sys.argv[2]) if len(sys.argv) > 2 else 600
t = time.time()
r = eng.price(mu, 0.5, verbose=20000, time_limit=tl)
print('orbits', orbs, 'size', int(mu.sum()), 'max |T cap S| =', r['max'], 'U', r['U'], 'complete', r['complete'], 'nodes', r['nodes'],
      'sdps', eng.nsdp, 'certs', len(eng.certs), '%.1fs' % (time.time() - t), 'bound', mu.sum() / r['U'], flush=True)
if r['found']:
    k, T, E, st = r['found'][0]
    print('best E', core.bits(E), 'T size', T.bit_count())
