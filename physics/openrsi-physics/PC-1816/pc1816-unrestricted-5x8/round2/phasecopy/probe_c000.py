#!/usr/bin/env python3
"""Class 0 (Fourier 7-basis = eis3_0:Z6c_01_o6 ~ mubF6_s6:000|...|005): exact
anticlique bounds on segments from I/3 towards the W sample points
(G_t = (1-t) I/3 + t P, P = 0.97-shrunk support optimiser), to map where the
pairwise bound reaches 7.  Writes certs/pointsG_c000_probe.json (kind pointsG)."""
import itertools, json, os, sys, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as CM, cert_gen as CG, clique_lb as CL, qw
from evaluator import Config
t0 = time.time()
EC = CG.ExactClass(0, (0, 1)); C = Config(EC.al); nb = len(C.words)
wx = json.load(open(os.path.join(CM.HERE, 'data', 'wext_c000.json')))
pts = [np.array([[complex(*z) for z in row] for row in Q]) for Q in wx['points']]
I3 = np.eye(3, dtype=complex) / 3
dirs = [0.97 * Q + 0.03 * pts[0] for Q in pts[1:]]
ts = [float(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [0.1, 0.25, 0.4]
step = int(sys.argv[2]) if len(sys.argv) > 2 else 2
out = {'kind': 'pointsG', 'name': 'eis3_0:Z6c_01', 'tag': 'c000_probe', **CG.class_header(EC), 'points': []}
rng = np.random.default_rng(0)
for di in range(0, len(dirs), step):
    for t in ts:
        P = (1 - t) * I3 + t * dirs[di]
        Gx = CG.exact_point(P)
        Gf = np.array([[qw.to_c(x) for x in row] for row in Gx])
        orc = CL.PairOracle(C, 3 * Gf, 2e-3)
        ngen = np.array([bin(e).count('1') for e in orc.elig])
        pc = {}
        for attempt in range(6):
            best = []
            for k in range(40):
                key = ngen + rng.uniform(0, 1 + 3 * (k / 40) * ngen.std(), nb)
                ch = CL.greedy(orc, np.argsort(key), 8, rng)
                if len(ch) > len(best): best = ch
                if len(best) >= 8: break
            pairs = []; ok = True
            for u, w in itertools.combinations(sorted(best), 2):
                if (u, w) not in pc:
                    pc[(u, w)] = CG.certify(EC, [], pair_words=(C.words[u], C.words[w]), Gx=Gx)[0]
                if pc[(u, w)] is None:
                    ok = False; orc.cache[(u, w)] = True; break
                pairs.append(pc[(u, w)])
            if ok: break
        rec = {'label': 'dir%d t=%.2f' % (di, t), 't': t, 'G': CG.enc_herm(Gx), 'eig': np.linalg.eigvalsh(Gf).tolist(),
               'anticlique_numerical': len(best)}
        if ok and len(best) >= 2:
            rec.update({'anticlique': sorted(best), 'words': [list(map(int, C.words[w])) for w in sorted(best)],
                        'pairs': pairs, 'lower_bound_settings': len(best)})
        else:
            rec['lower_bound_settings'] = None
        out['points'].append(rec)
        print(rec['label'], np.round(rec['eig'], 4), 'anticlique', len(best), 'certified', ok, '%.0fs' % (time.time() - t0), flush=True)
        json.dump(out, open(os.path.join(CM.HERE, 'certs', 'pointsG_c000_probe.json'), 'w'))
