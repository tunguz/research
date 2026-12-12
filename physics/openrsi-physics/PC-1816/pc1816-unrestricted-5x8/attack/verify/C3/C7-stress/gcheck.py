"""Re-check (independent oracle, per word) that the G found by wpair_all for
pair 0 is in W (all 2187 words excludable) and that the pair is jointly
excludable there.  NUMERICAL."""
import json
import numpy as np
import geom as g, feas
r = json.loads(open('wpair_all.jsonl').readline())
G = np.array([[complex(*z) for z in row] for row in r['G']])
G = (G + G.conj().T) / 2
print('eig/3', np.linalg.eigvalsh(G) / 3)
bad = [w for w in range(len(g.WORDS)) if not feas.feasible([w], G)]
u, v = [g.WINDEX[tuple(w)] for w in r['pair']]
pf = feas.feasible([u, v], G)
t, Y, Ls, Ps = feas.certificate([u, v], G)
out = {'pair': r['pair'], 'eig_over3': (np.linalg.eigvalsh(G) / 3).tolist(), 'unexcludable_words_at_G': len(bad),
       'pair_jointly_excludable_at_G': pf, 'farkas_margin_at_G': t}
print(out)
json.dump(out, open('gcheck_result.json', 'w'), indent=1)
