import time, numpy as np
import core
t = time.time()
eng = core.Engine()
print('init %.1fs' % (time.time() - t), 'ng', eng.ng, 'nl', eng.nl, 'sym', len(eng.gperms), 'orbits', len(eng.orbits))
# test oracle on single words: each word excludable?
cnt = 0
t = time.time()
for w in range(0, eng.nb, 37):
    st, info = eng.feasible(eng.elig[w])
    cnt += (st is True)
print('words sampled feasible', cnt, 'of', len(range(0, eng.nb, 37)), 'sdps', eng.nsdp, '%.2fs' % (time.time() - t))
mu = np.ones(eng.nb)
t = time.time()
r = eng.price(mu, 1.0, verbose=500)
print('uniform max', r['max'], 'nodes', r['nodes'], 'complete', r['complete'], 'sdps', eng.nsdp, 'tsdp %.1f' % eng.tsdp, 'certs', len(eng.certs), 'time %.1f' % (time.time() - t), 'undecided', r['undecided'])
key, T, E, st = r['found'][0]
print('best set size', T.bit_count(), 'E gens', core.bits(E))
