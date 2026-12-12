"""Numerical: at G = diag(g) (trace normalised to 3), is every one of the 2187
words excludable by some Bob POVM (independent oracle feas.py)?"""
import json, sys, time
import numpy as np
import geom as g
import feas
out = {}
for gd in [(0.3, 0.3, 0.4), (3/11, 4/11, 4/11), (0.4, 0.3, 0.3), (1/3, 1/3, 1/3)]:
    G = np.diag(gd).astype(complex); G = 3 * G / np.trace(G).real
    t = time.time()
    bad = [w for w in range(len(g.WORDS)) if not feas.feasible([w], G)]
    out[str(gd)] = {'unexcludable': len(bad), 'examples': [g.WORDS[w] for w in bad[:5]], 'time': round(time.time() - t, 1)}
    print(gd, 'unexcludable words:', len(bad), '%.0fs' % (time.time() - t), flush=True)
json.dump(out, open('wcheck_result.json', 'w'), indent=1)
