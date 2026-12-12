#!/usr/bin/env python3
"""Verifier C3: examine realizations of provisional block K found by my realizer: residuals, eigenvalue ratio,
distinctness of rays across settings (|<phi_u,phi_v>| = 1 means coincident rays), and which extra pairs are
G-orthogonal.  Several starts / box sizes; keeps the realization with the largest minimal ray distance."""
import json, os, sys, itertools
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import num_recheck as N
k = int(sys.argv[1]) if len(sys.argv) > 1 else 68
st = json.load(open(os.path.join(N.TRACK, 'state_5x8_final.json')))
core = [tuple(map(tuple, e)) for e in st['provisional'][k]['blocked']]
ce, P = N.compress(core)
parts = sorted({w[0] for e in core for w in e})
found = []
for rmax in (676.0, 400.0, 100.0):
    c = np.log(rmax) / 2
    pb = N.Prob(ce, P, c)
    for seed in range(300001, 300001 + 60):
        try:
            ort, edg, ratio, z = pb.solve(seed)
        except Exception:
            continue
        if ort < 1e-12 and edg < 1e-12:
            V, s = pb.unpack(z)
            g = np.exp(s)
            # ray overlaps across settings (standard inner product: the rays are the Alice vectors phi)
            ov = []
            for a, b in itertools.combinations(range(3 * P), 2):
                if a // 3 == b // 3:
                    continue
                o = abs(np.vdot(V[a], V[b])) / (np.linalg.norm(V[a]) * np.linalg.norm(V[b]))
                ov.append((o, a, b))
            maxov = max(ov)
            # all G-orthogonal cross pairs (edges + extras)
            Gorth = []
            for a, b in itertools.combinations(range(3 * P), 2):
                if a // 3 == b // 3:
                    continue
                v = abs(np.vdot(V[a], g * V[b])) / np.sqrt(np.vdot(V[a], g * V[a]).real * np.vdot(V[b], g * V[b]).real)
                if v < 1e-9:
                    Gorth.append(((a // 3, a % 3), (b // 3, b % 3)))
            found.append({'rmax': rmax, 'seed': seed, 'ort': ort, 'edge': edg, 'ratio': ratio,
                          'max_cross_overlap': maxov[0], 'pair': [maxov[1], maxov[2]],
                          'n_G_orth_pairs': len(Gorth), 'n_core_edges': len(ce),
                          'extra_orth': [p for p in Gorth if p not in set(tuple(sorted(e)) for e in ce)]})
    print(rmax, 'realizations', sum(1 for f in found if f['rmax'] == rmax), flush=True)
best = sorted(found, key=lambda f: f['max_cross_overlap'])
summary = {'prov': k, 'parts_original': parts, 'n_realizations': len(found),
           'min_over_realizations_of_max_cross_overlap': best[0]['max_cross_overlap'] if best else None,
           'best': best[0] if best else None, 'ratios': sorted(f['ratio'] for f in found)[:5] + sorted(f['ratio'] for f in found)[-5:]}
print(json.dumps(summary, indent=1, default=str))
json.dump({'summary': summary, 'all': found}, open(os.path.join(N.OUT, f'probe_prov{k}_detail.json'), 'w'), indent=1, default=str)
