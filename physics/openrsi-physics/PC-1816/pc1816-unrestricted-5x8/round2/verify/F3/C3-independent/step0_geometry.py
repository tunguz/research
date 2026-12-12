#!/usr/bin/env python3
"""Step 0: build geometry independently, compare with the track's config (input
only), report line count, incidence gap, and per-word excludability at G = I."""
import json, sys, time, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c3lib as L

if __name__ == '__main__':
    t0 = time.time()
    g = L.Geometry()
    cfgs = {c['name']: c for c in json.load(open(os.path.join(L.FAM, 'data', 'cfg_mubF6.json')))}
    al = [[np.array([complex(*z) for z in v]) for v in B] for B in cfgs['mubF6_s5:000|001|002|004|010']['alice']]
    match = all(abs(abs(np.vdot(al[x][o], g.bases[x][o])) - 1) < 1e-12 for x in range(6) for o in range(3))
    phase_equal = max(abs(al[x][o] - g.bases[x][o]).max() for x in range(6) for o in range(3))
    hist = {}
    for inc in g.incid:
        hist[len(inc)] = hist.get(len(inc), 0) + 1
    out = {'rays_match_track_config_up_to_phase': bool(match), 'max_entry_diff': float(phase_equal),
           'coincident_ray_pairs': g.coincident_pairs, 'n_lines': g.nl, 'n_planes': len(g.planes),
           'incidence_hist': {str(k): v for k, v in sorted(hist.items())},
           'min_nonzero_overlap': g.gap, 'max_zero_overlap': g.zero_max}
    # per-word excludability at G = I (needed for any finite cover)
    nonex = []
    dmin = 1e9
    for i in range(g.nw):
        E = g.gen_of_word[i]
        d, th = g.separator(E)
        if d is not None and d > 1e-6:
            ok, marg, info = g.verify_separator(E, th)
            if ok:
                nonex.append(i)
        dmin = min(dmin, d if d is not None else 1e9)
    # since all words of one orbit share structure, report max distance (should be ~0)
    out['words_certified_nonexcludable'] = nonex
    out['time'] = round(time.time() - t0, 1)
    print(json.dumps(out, indent=1))
    json.dump(out, open('step0_geometry.json', 'w'), indent=1)
